module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import Papers.arxiv_2304_12864.ModelReduction

/-!
# Quadratic–Volterra Lyapunov Function and Dissipation for the Endemic Equilibrium

Construction, nonnegativity, coercivity bounds, and Lie derivative dissipation identity of the
quadratic–Volterra Lyapunov function $V(S, I)$ around the endemic equilibrium $x^* = (S^*, I^*)$
for the normalized planar SIR epidemic model with non-monotone incidence
$\frac{\beta S I}{1 + \alpha I^2}$ and compartment-specific mortality rates $\mu_2, \mu_3$ from
Section 6.2 of Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall, *Stability analysis of SIR and
SIRS models with non monotone incidence function and various mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`).

## Main declarations

* **Volterra scalar divergence**: `sirVolterraTerm`, `sirVolterraTerm_def`,
  `sirVolterraTerm_self`, `sirVolterraTerm_nonneg`, `sirVolterraTerm_eq_zero_iff`,
  `hasDerivAt_sirVolterraTerm`, `sirVolterraTerm_ge_sq_div`.
* **Quadratic–Volterra endemic Lyapunov function**: `sirEndemicLyapunov`,
  `sirEndemicLyapunov_def`, `sirEndemicLyapunov_eq_volterra`,
  `sirEndemicLyapunov_sirEndemicEquilibrium`, `sirEndemicLyapunov_nonneg`,
  `sirEndemicLyapunov_eq_zero_iff`.
* **Lie derivative and negative-definite dissipation**: `sirEndemicLyapunovDeriv`,
  `sirEndemicLyapunovDeriv_def`, `sirEndemicLyapunovDeriv_sirEndemicEquilibrium`,
  `hasDerivWithinAt_sirEndemicLyapunov_comp`, `sirEndemicLyapunovDeriv_le_quad`,
  `sirEndemicLyapunovDeriv_nonpos`, `sirEndemicLyapunovDeriv_eq_zero_iff`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 6, Subsection 6.2: quadratic–Volterra Lyapunov function $V(S, I)$, rational
  cancellation along `\eqref{dd}` to the negative-definite dissipation formula $V'(S, I)$, and
  zero-dissipation characterization $V' = 0 \iff (S, I) = (S^*, I^*)$.

## Formalization Notes

* **Intermediate algebraic sign (Section 6.2)**: an intermediate algebraic display in the
  derivation of $V'(S, I)$ writes $(\mu_3 (S^* - S) - (\mu_3 + \gamma)(I^* - I))$ in place of
  $(\mu_3 (S^* - S) + (\mu_3 + \gamma)(I^* - I))$, which is immediately corrected upon expansion on
  the next line so that the final dissipation identity `sirEndemicLyapunovDeriv` holds verbatim.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Metric ODE Set Topology

/-! ### Volterra Scalar Divergence -/

/-- Volterra scalar divergence $I - I^* - I^* \log(I / I^*)$ measuring deviation of the infected
fraction $I > 0$ from its endemic level $I^* > 0$. -/
noncomputable def sirVolterraTerm (Istar I : ℝ) : ℝ :=
  I - Istar - Istar * Real.log (I / Istar)

theorem sirVolterraTerm_def (Istar I : ℝ) :
    sirVolterraTerm Istar I = I - Istar - Istar * Real.log (I / Istar) := by rfl

@[simp, grind =] theorem sirVolterraTerm_self {Istar : ℝ} (hIstar : Istar ≠ 0) :
    sirVolterraTerm Istar Istar = 0 := by
  rw [sirVolterraTerm_def, div_self hIstar, Real.log_one]
  ring

private lemma sirVolterraTerm_eq_mul (Istar I : ℝ) (hIstar : Istar ≠ 0) :
    sirVolterraTerm Istar I = Istar * (I / Istar - 1 - Real.log (I / Istar)) := by
  rw [sirVolterraTerm_def]
  field_simp [hIstar]

/-- For $I^* > 0$ and $I > 0$, the Volterra divergence $I - I^* - I^* \log(I / I^*)$ is
nonnegative. -/
theorem sirVolterraTerm_nonneg {Istar I : ℝ} (hIstar : 0 < Istar) (hI : 0 < I) :
    0 ≤ sirVolterraTerm Istar I := by
  rw [sirVolterraTerm_eq_mul Istar I hIstar.ne']
  exact mul_nonneg hIstar.le (by linarith [Real.log_le_sub_one_of_pos (div_pos hI hIstar)])

/-- For $I^* > 0$ and $I > 0$, the Volterra divergence vanishes if and only if $I = I^*$. -/
theorem sirVolterraTerm_eq_zero_iff {Istar I : ℝ} (hIstar : 0 < Istar) (hI : 0 < I) :
    sirVolterraTerm Istar I = 0 ↔ I = Istar := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · by_contra hne
    have hdiv_ne : I / Istar ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hIstar.ne').mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hI hIstar) hdiv_ne
    rw [sirVolterraTerm_eq_mul Istar I hIstar.ne'] at h0
    linarith [mul_pos hIstar (show 0 < I / Istar - 1 - Real.log (I / Istar) by linarith)]
  · rintro rfl
    exact sirVolterraTerm_self hIstar.ne'

/-- For $I^* > 0$ and $I > 0$, `sirVolterraTerm Istar` has derivative $1 - I^* / I$ at $I$. -/
theorem hasDerivAt_sirVolterraTerm {Istar I : ℝ} (hIstar : 0 < Istar) (hI : 0 < I) :
    HasDerivAt (sirVolterraTerm Istar) (1 - Istar / I) I := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Istar) (1 / Istar) I := by
    simpa using (hasDerivAt_id' I).div_const Istar
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / Istar)) ((I / Istar)⁻¹ * (1 / Istar)) I := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log (div_ne_zero hI.ne' hIstar.ne')).comp I hdiv
  have hd : HasDerivAt (fun x : ℝ ↦ x - Istar - Istar * Real.log (x / Istar))
      (1 - Istar / I) I :=
    (((hasDerivAt_id' I).sub_const Istar).sub (hlog.const_mul Istar)).congr_deriv
      (by field_simp [hI.ne', hIstar.ne'])
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (sirVolterraTerm_def Istar x).symm)

/-- Local quadratic lower bound for the Volterra divergence on $(0, 4 I^*]$:
$\frac{(I - I^*)^2}{9 I^*} \le I - I^* - I^* \log(I / I^*)$. -/
theorem sirVolterraTerm_ge_sq_div {Istar I : ℝ} (hIstar : 0 < Istar) (hI : 0 < I)
    (hI_ub : I ≤ 4 * Istar) :
    (I - Istar) ^ 2 / (9 * Istar) ≤ sirVolterraTerm Istar I := by
  set u : ℝ := I / Istar
  have hu : 0 < u := div_pos hI hIstar
  have hu4 : u ≤ 4 := (div_le_iff₀ hIstar).mpr hI_ub
  have hlog_sq : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [Real.log_sqrt hu.le]; ring
  have hlog_le : Real.log u ≤ 2 * (Real.sqrt u - 1) := by
    rw [hlog_sq]; linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)]
  have hsqrt_le : Real.sqrt u ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hdiff : u - 1 = (Real.sqrt u - 1) * (Real.sqrt u + 1) := by linear_combination -hsq_u
  have hdiff_sq : (u - 1) ^ 2 = (Real.sqrt u - 1) ^ 2 * (Real.sqrt u + 1) ^ 2 := by
    rw [hdiff, mul_pow]
  have hpad : (Real.sqrt u + 1) ^ 2 ≤ 9 := by nlinarith
  have hu_lb : (u - 1) ^ 2 / 9 ≤ u - 1 - Real.log u := by
    have h1 : (Real.sqrt u - 1) ^ 2 ≤ u - 1 - Real.log u := by
      have : u - 1 - 2 * (Real.sqrt u - 1) = (Real.sqrt u - 1) ^ 2 := by linear_combination -hsq_u
      linarith
    have h2 : (u - 1) ^ 2 ≤ 9 * (Real.sqrt u - 1) ^ 2 := by
      rw [hdiff_sq]; exact (mul_le_mul_of_nonneg_left hpad (sq_nonneg _)).trans_eq (mul_comm _ 9)
    linarith
  rw [sirVolterraTerm_eq_mul Istar I hIstar.ne']
  have hmul := mul_le_mul_of_nonneg_left hu_lb hIstar.le
  have heq : (I - Istar) ^ 2 / (9 * Istar) = Istar * ((u - 1) ^ 2 / 9) := by
    dsimp [u]; field_simp [hIstar.ne']
  exact heq.le.trans hmul

/-! ### Quadratic–Volterra Endemic Lyapunov Function -/

/-- Quadratic–Volterra Lyapunov function
$$V(S, I) = \frac{1}{2}(S - S^* + I - I^*)^2
  + \frac{2\mu_3 + \gamma}{\beta}(1 + \alpha (I^*)^2)
    \left(I - I^* - I^* \log\left(\frac{I}{I^*}\right)\right)$$
for the endemic equilibrium $(S^*, I^*)$ of `sirPlanarField`. -/
noncomputable def sirEndemicLyapunov (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 +
    (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
      (p.2 - sirEndemicI μ₂ μ₃ γ β α -
        sirEndemicI μ₂ μ₃ γ β α * Real.log (p.2 / sirEndemicI μ₂ μ₃ γ β α))

theorem sirEndemicLyapunov_def (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirEndemicLyapunov μ₂ μ₃ γ β α p =
      (1 / 2) * (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 +
        (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
          (p.2 - sirEndemicI μ₂ μ₃ γ β α -
            sirEndemicI μ₂ μ₃ γ β α * Real.log (p.2 / sirEndemicI μ₂ μ₃ γ β α)) := by rfl

/-- Expression of `sirEndemicLyapunov` in terms of the Volterra divergence `sirVolterraTerm`. -/
theorem sirEndemicLyapunov_eq_volterra (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirEndemicLyapunov μ₂ μ₃ γ β α p =
      (1 / 2) * (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 +
        (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
          sirVolterraTerm (sirEndemicI μ₂ μ₃ γ β α) p.2 := by rfl

private lemma beta_pos_of_one_lt_R₀ {μ₂ γ β : ℝ} (hμγ : 0 < μ₂ + γ)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) : 0 < β := by
  rw [sirBasicReproductionNumber_def] at hR₀
  linarith [(one_lt_div hμγ).mp hR₀]

@[simp, grind =] theorem sirEndemicLyapunov_sirEndemicEquilibrium {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicLyapunov μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) = 0 := by
  have hIstar : sirEndemicI μ₂ μ₃ γ β α ≠ 0 := (sirEndemicI_pos hμ₃ hα hR₀).ne'
  rw [sirEndemicLyapunov_eq_volterra, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd,
    sirVolterraTerm_self hIstar]
  ring

/-- Nonnegativity of `sirEndemicLyapunov` on the half-plane
$\{p \in \mathbb{R}^2 \mid p_2 > 0\}$ when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$,
$\alpha > 0$, and $R_0 > 1$. -/
theorem sirEndemicLyapunov_nonneg {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp2 : 0 < p.2) :
    0 ≤ sirEndemicLyapunov μ₂ μ₃ γ β α p := by
  have hβ : 0 < β := beta_pos_of_one_lt_R₀ hμγ hR₀
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hc : 0 < (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) :=
    mul_pos (div_pos (by linarith) hβ) (by positivity)
  rw [sirEndemicLyapunov_eq_volterra]
  exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg hc.le (sirVolterraTerm_nonneg hIstar hp2))

/-- On $\{p \in \mathbb{R}^2 \mid p_2 > 0\}$, `sirEndemicLyapunov` vanishes if and only if
$p = (S^*, I^*)$, assuming $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and
$R_0 > 1$. -/
theorem sirEndemicLyapunov_eq_zero_iff {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp2 : 0 < p.2) :
    sirEndemicLyapunov μ₂ μ₃ γ β α p = 0 ↔ p = sirEndemicEquilibrium μ₂ μ₃ γ β α := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sirEndemicLyapunov_sirEndemicEquilibrium hμ₃ hα hR₀⟩
  have hβ : 0 < β := beta_pos_of_one_lt_R₀ hμγ hR₀
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hc : 0 < (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) :=
    mul_pos (div_pos (by linarith) hβ) (by positivity)
  have hv_nn : 0 ≤ sirVolterraTerm (sirEndemicI μ₂ μ₃ γ β α) p.2 :=
    sirVolterraTerm_nonneg hIstar hp2
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 -
      sirEndemicI μ₂ μ₃ γ β α) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  rw [sirEndemicLyapunov_eq_volterra] at h0
  have hv0 : sirVolterraTerm (sirEndemicI μ₂ μ₃ γ β α) p.2 = 0 := by
    have hcv0 : (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
        sirVolterraTerm (sirEndemicI μ₂ μ₃ γ β α) p.2 = 0 :=
      le_antisymm (by linarith) (mul_nonneg hc.le hv_nn)
    exact (mul_eq_zero.mp hcv0).resolve_left hc.ne'
  have hp2_eq : p.2 = sirEndemicI μ₂ μ₃ γ β α := (sirVolterraTerm_eq_zero_iff hIstar hp2).mp hv0
  have hsum_sq : (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 = 0 := by
    rw [hv0, mul_zero, add_zero] at h0
    nlinarith
  have hsum_eq : p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α = 0 :=
    sq_eq_zero_iff.mp hsum_sq
  rw [sirEndemicEquilibrium_def]
  exact Prod.ext (by linarith) hp2_eq

/-! ### Lie Derivative and Negative-Definite Dissipation -/

/-- Explicit Lie derivative expression
$$V'(S, I) = -\mu_3 (S - S^*)^2 - (\mu_3 + \gamma)(I - I^*)^2
  - \frac{(2\mu_3 + \gamma)\alpha S (I^* + I)}{1 + \alpha I^2}(I - I^*)^2$$
of `sirEndemicLyapunov` along `sirPlanarField`. -/
noncomputable def sirEndemicLyapunovDeriv (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) : ℝ :=
  -μ₃ * (p.1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 -
    (μ₃ + γ) * (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 -
    (2 * μ₃ + γ) * α * p.1 * (sirEndemicI μ₂ μ₃ γ β α + p.2) / (1 + α * p.2 ^ 2) *
      (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2

theorem sirEndemicLyapunovDeriv_def (μ₂ μ₃ γ β α : ℝ) (p : ℝ × ℝ) :
    sirEndemicLyapunovDeriv μ₂ μ₃ γ β α p =
      -μ₃ * (p.1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 -
        (μ₃ + γ) * (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 -
        (2 * μ₃ + γ) * α * p.1 * (sirEndemicI μ₂ μ₃ γ β α + p.2) / (1 + α * p.2 ^ 2) *
          (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 := by rfl

@[simp, grind =] theorem sirEndemicLyapunovDeriv_sirEndemicEquilibrium (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicLyapunovDeriv μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) = 0 := by
  rw [sirEndemicLyapunovDeriv_def, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd]
  ring

private lemma sirEndemicLyapunov_deriv_algebra {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp2 : 0 < p.2) :
    (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) *
        ((sirPlanarField μ₂ μ₃ γ β α p).1 + (sirPlanarField μ₂ μ₃ γ β α p).2) +
      (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
        ((1 - sirEndemicI μ₂ μ₃ γ β α / p.2) * (sirPlanarField μ₂ μ₃ γ β α p).2) =
      sirEndemicLyapunovDeriv μ₂ μ₃ γ β α p := by
  have hβ : 0 < β := beta_pos_of_one_lt_R₀ hμγ hR₀
  have hlin := sirEndemic_linear_eq hμ₃ hα hR₀
  have hcontact := sirEndemic_contact_eq (μ₃ := μ₃) hμγ hβ hα
  set Sstar := sirEndemicS μ₂ μ₃ γ β α
  set Istar := sirEndemicI μ₂ μ₃ γ β α
  have hden_p : 1 + α * p.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg p.2))).ne'
  have hden_s : 1 + α * Istar ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg Istar))).ne'
  have hsum : (sirPlanarField μ₂ μ₃ γ β α p).1 + (sirPlanarField μ₂ μ₃ γ β α p).2 =
      -μ₃ * (p.1 - Sstar) - (μ₃ + γ) * (p.2 - Istar) := by
    rw [sirPlanarField_add_eq]; linarith
  have hμγ_eq : μ₂ + γ = β * Sstar / (1 + α * Istar ^ 2) := hcontact.symm
  have hsnd : (1 - Istar / p.2) * (sirPlanarField μ₂ μ₃ γ β α p).2 =
      β * (p.1 / (1 + α * p.2 ^ 2) - Sstar / (1 + α * Istar ^ 2)) * (p.2 - Istar) := by
    rw [sirPlanarField_snd, hμγ_eq]
    field_simp [hp2.ne', hden_p, hden_s]
  rw [hsum, hsnd, sirEndemicLyapunovDeriv_def]
  field_simp [hβ.ne', hden_p, hden_s]
  ring

/-- Chain-rule derivative of `sirEndemicLyapunov` along any curve `x : ℝ → ℝ × ℝ` tangent to
`sirPlanarField` within `s` at `t` with `(x t).2 > 0`, assuming $\mu_2 + \gamma > 0$,
$\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem hasDerivWithinAt_sirEndemicLyapunov_comp {μ₂ μ₃ γ β α : ℝ}
    {x : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β)
    (hx : HasDerivWithinAt x (sirPlanarField μ₂ μ₃ γ β α (x t)) s t) (hI : 0 < (x t).2) :
    HasDerivWithinAt (fun τ ↦ sirEndemicLyapunov μ₂ μ₃ γ β α (x τ))
      (sirEndemicLyapunovDeriv μ₂ μ₃ γ β α (x t)) s t := by
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hS_d : HasDerivWithinAt (fun τ ↦ (x τ).1) (sirPlanarField μ₂ μ₃ γ β α (x t)).1 s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hx
  have hI_d : HasDerivWithinAt (fun τ ↦ (x τ).2) (sirPlanarField μ₂ μ₃ γ β α (x t)).2 s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hx
  let u : ℝ → ℝ := fun τ ↦
    (x τ).1 - sirEndemicS μ₂ μ₃ γ β α + (x τ).2 - sirEndemicI μ₂ μ₃ γ β α
  have hu_d : HasDerivWithinAt u
      ((sirPlanarField μ₂ μ₃ γ β α (x t)).1 + (sirPlanarField μ₂ μ₃ γ β α (x t)).2) s t := by
    simpa [u] using ((hS_d.sub_const (sirEndemicS μ₂ μ₃ γ β α)).add hI_d).sub_const
      (sirEndemicI μ₂ μ₃ γ β α)
  have hquad_d : HasDerivWithinAt (fun τ ↦ (1 / 2 : ℝ) * u τ ^ 2)
      (u t * ((sirPlanarField μ₂ μ₃ γ β α (x t)).1 + (sirPlanarField μ₂ μ₃ γ β α (x t)).2))
      s t := by
    have hsq : HasDerivWithinAt (fun τ ↦ u τ ^ 2)
        (2 * u t * ((sirPlanarField μ₂ μ₃ γ β α (x t)).1 + (sirPlanarField μ₂ μ₃ γ β α (x t)).2))
        s t := by
      simpa only [sq] using (hu_d.fun_mul hu_d).congr_deriv (by ring)
    exact (hsq.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hvolt_d : HasDerivWithinAt (fun τ ↦ sirVolterraTerm (sirEndemicI μ₂ μ₃ γ β α) (x τ).2)
      ((1 - sirEndemicI μ₂ μ₃ γ β α / (x t).2) * (sirPlanarField μ₂ μ₃ γ β α (x t)).2) s t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_sirVolterraTerm hIstar hI).comp_hasDerivWithinAt t hI_d
  have hsum := hquad_d.add
    (hvolt_d.const_mul ((2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2)))
  exact (hsum.congr (fun τ _ ↦ (sirEndemicLyapunov_eq_volterra μ₂ μ₃ γ β α (x τ)).symm)
    (sirEndemicLyapunov_eq_volterra μ₂ μ₃ γ β α (x t)).symm).congr_deriv
    (sirEndemicLyapunov_deriv_algebra hμγ hμ₃ hα hR₀ hI)

/-- Quadratic upper bound on `sirEndemicLyapunovDeriv` in the nonnegative quadrant
$p_1 \ge 0$, $p_2 \ge 0$ when $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$:
$$V'(p) \le -\mu_3 (p_1 - S^*)^2 - (\mu_3 + \gamma)(p_2 - I^*)^2.$$ -/
theorem sirEndemicLyapunovDeriv_le_quad {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    sirEndemicLyapunovDeriv μ₂ μ₃ γ β α p ≤
      -μ₃ * (p.1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 -
        (μ₃ + γ) * (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 := by
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hextra : 0 ≤ (2 * μ₃ + γ) * α * p.1 * (sirEndemicI μ₂ μ₃ γ β α + p.2) /
      (1 + α * p.2 ^ 2) * (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hα.le) hp1)
      (by linarith)) (by positivity)) (sq_nonneg _)
  rw [sirEndemicLyapunovDeriv_def]
  linarith

/-- Nonpositivity $V'(p) \le 0$ of `sirEndemicLyapunovDeriv` for $p_1 \ge 0$, $p_2 \ge 0$ when
$\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem sirEndemicLyapunovDeriv_nonpos {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    sirEndemicLyapunovDeriv μ₂ μ₃ γ β α p ≤ 0 := by
  have hq := sirEndemicLyapunovDeriv_le_quad hμ₃ hγ hα hR₀ hp1 hp2
  nlinarith [sq_nonneg (p.1 - sirEndemicS μ₂ μ₃ γ β α),
    sq_nonneg (p.2 - sirEndemicI μ₂ μ₃ γ β α)]

/-- Zero-dissipation characterization in the nonnegative quadrant $p_1 \ge 0$, $p_2 \ge 0$: when
$\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, `sirEndemicLyapunovDeriv` vanishes at
$p$ if and only if $p = (S^*, I^*)$. -/
theorem sirEndemicLyapunovDeriv_eq_zero_iff {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    sirEndemicLyapunovDeriv μ₂ μ₃ γ β α p = 0 ↔ p = sirEndemicEquilibrium μ₂ μ₃ γ β α := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ sirEndemicLyapunovDeriv_sirEndemicEquilibrium μ₂ μ₃ γ β α⟩
  have hq := sirEndemicLyapunovDeriv_le_quad hμ₃ hγ hα hR₀ hp1 hp2
  rw [h0] at hq
  have hs1 := sq_nonneg (p.1 - sirEndemicS μ₂ μ₃ γ β α)
  have hs2 := sq_nonneg (p.2 - sirEndemicI μ₂ μ₃ γ β α)
  have h1 : (p.1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 = 0 :=
    le_antisymm (by nlinarith) hs1
  have h2 : (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 = 0 :=
    le_antisymm (by nlinarith) hs2
  rw [sirEndemicEquilibrium_def]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))

end Papers.arxiv_2304_12864

end
