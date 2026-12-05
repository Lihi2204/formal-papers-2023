module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2311_18334.SystemModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Continuum Eigenvalue Approximations, Aperture Gain Functions, and Section V-A Properties

This module defines the auxiliary ratio $\zeta(\epsilon) = \frac{\arctan \epsilon}{\epsilon}$,
the closed-form continuum eigenvalue approximations $\lambda_i^{r_{\mathrm{pol}} \times
t_{\mathrm{pol}}}(\epsilon)$ from Lemmas III.1–III.3, and the high-SNR aperture gain functions
$\alpha^{r_{\mathrm{pol}} \times t_{\mathrm{pol}}}(\epsilon)$ (`eq:alpha_3x3`–`eq:alpha_2x2`),
and proves all analytical eigenvalue identities, orderings, positivity, monotonicity, and
interior-maximum properties stated in Section V-A (`sec:res_eigenvalues`).

## Main declarations

* `Papers.«arxiv-2311.18334».zeta`: continuous extension of $\frac{\arctan \epsilon}{\epsilon}$,
  with bounds, `strictAntiOn_zeta`, `continuous_zeta`, `tendsto_zeta_zero`, `tendsto_zeta_atTop`.
* `Papers.«arxiv-2311.18334».approxEig3x3First`–`Papers.«arxiv-2311.18334».approxEig2x2Second` and
  `approxEig3x3Vec`, `approxEig3x2Vec`, `approxEig2x2Vec`: continuum eigenvalue approximations.
* `Papers.«arxiv-2311.18334».alpha3x3`, `alpha3x2`, `alpha2x2`: high-SNR aperture gain functions.
* Section V-A properties (i)–(iii): equalities, inequalities, strict ordering
  $\lambda_1 > \lambda_2 > \lambda_3 > 0$, strict decrease of $\lambda_1, \lambda_2$ in
  $\epsilon$ and $\Delta_T$, and existence of interior global maxima of $\lambda_3^{3 \times 3}$
  and $\lambda_3^{3 \times 2}$ in $\epsilon$ and $\Delta_T$.

## Source correspondence

* `lm:tripole_tripole`, `lm:tripole_dipole`, `lm:dipole_dipole` -> `approxEig3x3First`–
  `approxEig2x2Second`
* `eq:alpha_3x3`, `eq:alpha_3x2`, `eq:alpha_2x2` -> `alpha3x3`, `alpha3x2`, `alpha2x2`
* `sec:res_eigenvalues` (i)–(iii) -> `approxEig3x3First_eq_approxEig3x2First`,
  `approxEig3x2First_eq_approxEig2x2First`, `approxEig3x2Second_eq_approxEig2x2Second`,
  `approxEig3x2Second_le_approxEig3x3Second`, `strictAntiOn_approxEig3x3First`,
  `strictAntiOn_approxEig3x3Second`, `strictAntiOn_approxEig3x2Second`,
  `exists_isMaxOn_approxEig3x3Third`, `exists_isMaxOn_approxEig3x2Third`
-/

public section

namespace Papers.arxiv_2311_18334

/-! ### Auxiliary ratio $\zeta(\epsilon) = \frac{\arctan \epsilon}{\epsilon}$ -/

/-- Auxiliary ratio $\zeta(\epsilon) = \frac{\arctan(\epsilon)}{\epsilon}$ extended continuously by
$\zeta(0) = 1$. -/
noncomputable def zeta (ε : ℝ) : ℝ :=
  if ε = 0 then 1 else Real.arctan ε / ε

lemma zeta_def (ε : ℝ) :
    zeta ε = if ε = 0 then 1 else Real.arctan ε / ε := by rfl

@[simp]
lemma zeta_zero : zeta 0 = 1 := by simp [zeta]

lemma zeta_of_ne_zero {ε : ℝ} (h : ε ≠ 0) :
    zeta ε = Real.arctan ε / ε := by
  simp [zeta, h]

/-- By the Mean Value Theorem applied to $\arctan$ on $[0, \epsilon]$, for every $\epsilon > 0$
there exists $c \in (0, \epsilon)$ with $\frac{\arctan \epsilon}{\epsilon} = \frac{1}{1 + c^2}$,
whence $\frac{1}{\epsilon^2 + 1} < \zeta(\epsilon) < 1$. -/
lemma one_div_sq_add_one_lt_zeta_and_lt_one {ε : ℝ} (hε : 0 < ε) :
    1 / (ε ^ 2 + 1) < zeta ε ∧ zeta ε < 1 := by
  have hcont : ContinuousOn Real.arctan (Set.Icc 0 ε) := Real.continuous_arctan.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 ε, HasDerivAt Real.arctan ((1 + x ^ 2)⁻¹) x :=
    fun x _ ↦ Real.hasDerivAt_arctan' x
  obtain ⟨c, ⟨hc0, hcε⟩, hslope⟩ :=
    exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) hε hcont hderiv
  rw [Real.arctan_zero, sub_zero, sub_zero, ← zeta_of_ne_zero hε.ne'] at hslope
  have hcsq : c ^ 2 < ε ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hc0, abs_of_pos hε]; exact hcε)
  have hcpos : 0 < c ^ 2 := sq_pos_of_pos hc0
  rw [← hslope]
  exact ⟨by rw [one_div]; exact inv_strictAnti₀ (by positivity) (by linarith),
    by rw [← inv_one]; exact inv_strictAnti₀ zero_lt_one (by linarith)⟩

lemma one_div_sq_add_one_lt_zeta {ε : ℝ} (hε : 0 < ε) : 1 / (ε ^ 2 + 1) < zeta ε :=
  (one_div_sq_add_one_lt_zeta_and_lt_one hε).1

lemma zeta_lt_one_of_pos {ε : ℝ} (hε : 0 < ε) : zeta ε < 1 :=
  (one_div_sq_add_one_lt_zeta_and_lt_one hε).2

/-- For $\epsilon > 0$, $\frac{1}{\epsilon^2 + 1} < \frac{\arctan(\epsilon)}{\epsilon}$. -/
theorem inv_sq_add_one_lt_arctan_div {ε : ℝ} (hε : 0 < ε) :
    1 / (ε ^ 2 + 1) < Real.arctan ε / ε := by
  rw [← zeta_of_ne_zero hε.ne']
  exact one_div_sq_add_one_lt_zeta hε

@[simp]
lemma zeta_neg (ε : ℝ) : zeta (-ε) = zeta ε := by
  by_cases hε : ε = 0
  · simp [hε]
  · rw [zeta_of_ne_zero (neg_ne_zero.mpr hε), zeta_of_ne_zero hε, Real.arctan_neg, neg_div_neg_eq]

lemma zeta_pos (ε : ℝ) : 0 < zeta ε := by
  rcases lt_trichotomy ε 0 with hlt | rfl | hgt
  · rw [← zeta_neg]
    exact (by positivity : 0 < 1 / ((-ε) ^ 2 + 1)).trans
      (one_div_sq_add_one_lt_zeta (neg_pos.mpr hlt))
  · simp
  · exact (by positivity : 0 < 1 / (ε ^ 2 + 1)).trans (one_div_sq_add_one_lt_zeta hgt)

lemma one_div_sq_add_one_le_zeta (ε : ℝ) : 1 / (ε ^ 2 + 1) ≤ zeta ε := by
  rcases lt_trichotomy ε 0 with hlt | rfl | hgt
  · simpa [zeta_neg] using (one_div_sq_add_one_lt_zeta (neg_pos.mpr hlt)).le
  · simp
  · exact (one_div_sq_add_one_lt_zeta hgt).le

lemma zeta_le_one (ε : ℝ) : zeta ε ≤ 1 := by
  rcases lt_trichotomy ε 0 with hlt | rfl | hgt
  · rw [← zeta_neg]; exact (zeta_lt_one_of_pos (neg_pos.mpr hlt)).le
  · simp
  · exact (zeta_lt_one_of_pos hgt).le

lemma sub_one_div_sq_add_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < zeta ε - 1 / (ε ^ 2 + 1) :=
  sub_pos.mpr (one_div_sq_add_one_lt_zeta hε)

lemma add_sq_sub_one_div_sq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2 := by
  have h1 : 0 < zeta ε - 1 / (ε ^ 2 + 1) := sub_one_div_sq_add_one_pos hε
  have h2 : 0 < 2 * ε ^ 2 / (ε ^ 2 + 1) ^ 2 := by positivity
  have hid :
      zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2 =
        (zeta ε - 1 / (ε ^ 2 + 1)) + 2 * ε ^ 2 / (ε ^ 2 + 1) ^ 2 := by
    have hdenom : ε ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hdenom]; ring
  rw [hid]
  exact add_pos h1 h2

/-- For $\epsilon > 0$, $\frac{\arctan(\epsilon)}{\epsilon} +
\frac{\epsilon^2 - 1}{(\epsilon^2 + 1)^2} > 0$. -/
theorem arctan_div_add_sq_sub_one_div_sq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < Real.arctan ε / ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2 := by
  rw [← zeta_of_ne_zero hε.ne']
  exact add_sq_sub_one_div_sq_pos hε

/-- The auxiliary function $\zeta(\epsilon) = \frac{\arctan \epsilon}{\epsilon}$ (with
$\zeta(0) = 1$) is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_zeta : StrictAntiOn zeta (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · rw [zeta_zero]; exact zeta_lt_one_of_pos hab
  · have hb_pos : 0 < b := ha_pos.trans hab
    have hderiv : ∀ x ∈ Set.Icc a b,
        HasDerivAt (fun t : ℝ ↦ Real.arctan t / t)
          (((1 + x ^ 2)⁻¹ * x - Real.arctan x * 1) / x ^ 2) x := by
      intro x hx
      exact (Real.hasDerivAt_arctan' x).div (hasDerivAt_id x) (ha_pos.trans_le hx.1).ne'
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.arctan t / t) (Set.Icc a b) :=
      fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨c, ⟨hca, _⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.arctan t / t)
        (fun x : ℝ ↦ ((1 + x ^ 2)⁻¹ * x - Real.arctan x * 1) / x ^ 2)
        hab hcont (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    have hc_pos : 0 < c := ha_pos.trans hca
    have hlt := one_div_sq_add_one_lt_zeta hc_pos
    rw [zeta_of_ne_zero hc_pos.ne'] at hlt
    have hnum : (1 + c ^ 2)⁻¹ * c - Real.arctan c * 1 < 0 := by
      have h1 : (1 + c ^ 2)⁻¹ * c < (Real.arctan c / c) * c := by
        rw [show (1 + c ^ 2)⁻¹ = 1 / (c ^ 2 + 1) by rw [one_div, add_comm]]
        exact mul_lt_mul_of_pos_right hlt hc_pos
      rw [div_mul_cancel₀ _ hc_pos.ne'] at h1
      linarith
    have hslope_neg : (Real.arctan b / b - Real.arctan a / a) / (b - a) < 0 := by
      rw [← hslope]
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hc_pos)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hdiff_neg : Real.arctan b / b - Real.arctan a / a < 0 := by
      have h := mul_neg_of_neg_of_pos hslope_neg hba
      rwa [div_mul_cancel₀ _ hba.ne'] at h
    rw [zeta_of_ne_zero hb_pos.ne', zeta_of_ne_zero ha_pos.ne']
    linarith

/-- The auxiliary function $\zeta(\epsilon) = \frac{\arctan \epsilon}{\epsilon}$ converges to $1$ as
$\epsilon \to 0$. -/
theorem tendsto_zeta_zero : Filter.Tendsto zeta (nhds 0) (nhds 1) := by
  have hlow : Filter.Tendsto (fun ε : ℝ ↦ 1 / (ε ^ 2 + 1)) (nhds 0) (nhds 1) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 1 / (ε ^ 2 + 1)) 0 :=
      continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const) (by norm_num)
    simpa using hcont.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    one_div_sq_add_one_le_zeta zeta_le_one

/-- The function $\zeta$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_zeta : Continuous zeta := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, zeta_zero]; exact tendsto_zeta_zero
  · refine (Real.continuous_arctan.continuousAt.div continuousAt_id hx).congr ?_
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (zeta_of_ne_zero ht).symm

/-- As $\epsilon \to \infty$, $\zeta(\epsilon) = \frac{\arctan \epsilon}{\epsilon} \to 0$. -/
theorem tendsto_zeta_atTop : Filter.Tendsto zeta Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun ε : ℝ ↦ (Real.pi / 2) * ε⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (Real.pi / 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun ε ↦ (zeta_pos ε).le) ?_ hup
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ε hε
  rw [zeta_of_ne_zero hε.ne', div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Real.arctan_lt_pi_div_two ε).le (inv_nonneg.mpr hε.le)

/-- The rational term $g(\epsilon) = \frac{3\epsilon^2 + 5}{(\epsilon^2 + 1)^2}$ is strictly
decreasing on $[0, \infty)$. -/
theorem strictAntiOn_ratTerm2x2 :
    StrictAntiOn (fun ε : ℝ ↦ (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := Set.mem_Ici.mp ha
  have hsq : a ^ 2 < b ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg ha0, abs_of_pos (ha0.trans_lt hab)]; exact hab)
  set u : ℝ := a ^ 2
  set v : ℝ := b ^ 2
  have hu : 0 ≤ u := sq_nonneg a
  have hv : 0 ≤ v := sq_nonneg b
  have huv : 0 < v - u := sub_pos.mpr hsq
  have hdiff :
      (3 * u + 5) / (u + 1) ^ 2 - (3 * v + 5) / (v + 1) ^ 2 =
        (v - u) * (3 * u * v + 5 * (u + v) + 7) / ((u + 1) ^ 2 * (v + 1) ^ 2) := by
    have hu1 : u + 1 ≠ 0 := by positivity
    have hv1 : v + 1 ≠ 0 := by positivity
    field_simp [hu1, hv1]; ring
  have hpos : 0 < (3 * u + 5) / (u + 1) ^ 2 - (3 * v + 5) / (v + 1) ^ 2 := by
    rw [hdiff]; positivity
  linarith

/-! ### Exact channel Gramian diagonal vectors -/

/-- Diagonal vector of the $(3, 3)$ tripole-tripole channel Gramian $\mathbf{W}^{3 \times 3}$ in
equation (7) (`eq:HH_ULA_tripole_tripole`). -/
noncomputable def gramian3x3Diag (M : ℕ) (η lam Δ_T D : ℝ) : Fin 3 → ℝ :=
  ![(η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D + Δ_T ^ 2 * beta1 M Δ_T D),
    (η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D),
    (η / (2 * lam)) ^ 2 * (Δ_T ^ 2 * beta1 M Δ_T D)]

lemma gramian3x3Diag_def (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x3Diag M η lam Δ_T D =
      ![(η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D + Δ_T ^ 2 * beta1 M Δ_T D),
        (η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D),
        (η / (2 * lam)) ^ 2 * (Δ_T ^ 2 * beta1 M Δ_T D)] := by rfl

@[simp, grind =] lemma gramian3x3Diag_zero (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x3Diag M η lam Δ_T D 0 =
      (η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D + Δ_T ^ 2 * beta1 M Δ_T D) := by rfl
@[simp, grind =] lemma gramian3x3Diag_one (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x3Diag M η lam Δ_T D 1 = (η / (2 * lam)) ^ 2 * (D ^ 2 * beta0 M Δ_T D) := by rfl
@[simp, grind =] lemma gramian3x3Diag_two (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x3Diag M η lam Δ_T D 2 = (η / (2 * lam)) ^ 2 * (Δ_T ^ 2 * beta1 M Δ_T D) := by rfl

/-- True diagonal vector of the $(3, 2)$ receive-tripole / transmit-dipole channel Gramian
$\mathbf{W}^{3 \times 2}$, whose third entry is $(\eta / (2\lambda))^2 D^2 \Delta_T^2 \beta_4$. -/
noncomputable def gramian3x2Diag (M : ℕ) (η lam Δ_T D : ℝ) : Fin 3 → ℝ :=
  ![(η / (2 * lam)) ^ 2 * beta2 M Δ_T D,
    (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D),
    (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2 * beta4 M Δ_T D)]

lemma gramian3x2Diag_def (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D =
      ![(η / (2 * lam)) ^ 2 * beta2 M Δ_T D,
        (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D),
        (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2 * beta4 M Δ_T D)] := by rfl

@[simp, grind =] lemma gramian3x2Diag_zero (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 0 = (η / (2 * lam)) ^ 2 * beta2 M Δ_T D := by rfl
@[simp, grind =] lemma gramian3x2Diag_one (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 1 = (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D) := by rfl
@[simp, grind =] lemma gramian3x2Diag_two (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian3x2Diag M η lam Δ_T D 2 =
      (η / (2 * lam)) ^ 2 * (D ^ 2 * Δ_T ^ 2 * beta4 M Δ_T D) := by rfl

/-- Diagonal vector of the $(2, 2)$ dipole-dipole channel Gramian $\mathbf{W}^{2 \times 2}$ in the
proof of Lemma III.3 (`lm:dipole_dipole`). -/
noncomputable def gramian2x2Diag (M : ℕ) (η lam Δ_T D : ℝ) : Fin 2 → ℝ :=
  ![(η / (2 * lam)) ^ 2 * beta2 M Δ_T D,
    (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D)]

lemma gramian2x2Diag_def (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian2x2Diag M η lam Δ_T D =
      ![(η / (2 * lam)) ^ 2 * beta2 M Δ_T D,
        (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D)] := by rfl

@[simp, grind =] lemma gramian2x2Diag_zero (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian2x2Diag M η lam Δ_T D 0 = (η / (2 * lam)) ^ 2 * beta2 M Δ_T D := by rfl
@[simp, grind =] lemma gramian2x2Diag_one (M : ℕ) (η lam Δ_T D : ℝ) :
    gramian2x2Diag M η lam Δ_T D 1 = (η / (2 * lam)) ^ 2 * (D ^ 4 * beta3 M Δ_T D) := by rfl

/-! ### Continuum eigenvalue approximations and aperture gain functions -/

/-- First approximated eigenvalue
$\lambda_1^{3 \times 3}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{2M}{D^2}
\frac{\arctan(\epsilon)}{\epsilon}$ for the $(3, 3)$ tripole-tripole polarization configuration. -/
noncomputable def approxEig3x3First (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε)

/-- Second approximated eigenvalue
$\lambda_2^{3 \times 3}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{D^2}
\left(\frac{\arctan(\epsilon)}{\epsilon} + \frac{1}{\epsilon^2 + 1}\right)$ for the $(3, 3)$
tripole-tripole polarization configuration. -/
noncomputable def approxEig3x3Second (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (Real.arctan ε / ε + 1 / (ε ^ 2 + 1))

/-- Third approximated eigenvalue
$\lambda_3^{3 \times 3}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{D^2}
\left(\frac{\arctan(\epsilon)}{\epsilon} - \frac{1}{\epsilon^2 + 1}\right)$ for the $(3, 3)$
tripole-tripole polarization configuration. -/
noncomputable def approxEig3x3Third (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (Real.arctan ε / ε - 1 / (ε ^ 2 + 1))

/-- First approximated eigenvalue
$\lambda_1^{3 \times 2}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{2M}{D^2}
\frac{\arctan(\epsilon)}{\epsilon}$ for the $(3, 2)$ receive-tripole / transmit-dipole
configuration. -/
noncomputable def approxEig3x2First (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε)

/-- Second approximated eigenvalue
$\lambda_2^{3 \times 2}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{4D^2}
\left(\frac{3\arctan(\epsilon)}{\epsilon} + \frac{3\epsilon^2 + 5}{(\epsilon^2 + 1)^2}\right)$
for the $(3, 2)$ receive-tripole / transmit-dipole configuration. -/
noncomputable def approxEig3x2Second (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
    (3 * Real.arctan ε / ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2)

/-- Third approximated eigenvalue
$\lambda_3^{3 \times 2}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{4D^2}
\left(\frac{\arctan(\epsilon)}{\epsilon} + \frac{\epsilon^2 - 1}{(\epsilon^2 + 1)^2}\right)$
for the $(3, 2)$ receive-tripole / transmit-dipole configuration. -/
noncomputable def approxEig3x2Third (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
    (Real.arctan ε / ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2)

/-- First approximated eigenvalue
$\lambda_1^{2 \times 2}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{2M}{D^2}
\frac{\arctan(\epsilon)}{\epsilon}$ for the $(2, 2)$ dipole-dipole configuration. -/
noncomputable def approxEig2x2First (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε)

/-- Second approximated eigenvalue
$\lambda_2^{2 \times 2}(\epsilon) = \left(\frac{\eta}{2\lambda}\right)^2 \frac{M}{4D^2}
\left(\frac{3\arctan(\epsilon)}{\epsilon} + \frac{3\epsilon^2 + 5}{(\epsilon^2 + 1)^2}\right)$
for the $(2, 2)$ dipole-dipole configuration. -/
noncomputable def approxEig2x2Second (η lam : ℝ) (M : ℕ) (D ε : ℝ) : ℝ :=
  (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
    (3 * Real.arctan ε / ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2)

lemma approxEig3x3First_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3First η lam M D ε =
      (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε) := by rfl

lemma approxEig3x3Second_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Second η lam M D ε =
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (Real.arctan ε / ε + 1 / (ε ^ 2 + 1)) := by rfl

lemma approxEig3x3Third_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Third η lam M D ε =
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (Real.arctan ε / ε - 1 / (ε ^ 2 + 1)) := by rfl

lemma approxEig3x2First_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2First η lam M D ε =
      (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε) := by rfl

lemma approxEig3x2Second_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Second η lam M D ε =
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
        (3 * Real.arctan ε / ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) := by rfl

lemma approxEig3x2Third_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Third η lam M D ε =
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
        (Real.arctan ε / ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2) := by rfl

lemma approxEig2x2First_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig2x2First η lam M D ε =
      (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε) := by rfl

lemma approxEig2x2Second_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig2x2Second η lam M D ε =
      (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) *
        (3 * Real.arctan ε / ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) := by rfl

/-- Vector of approximated $(3, 3)$ eigenvalues
$(\lambda_1^{3 \times 3}(\epsilon), \lambda_2^{3 \times 3}(\epsilon),
\lambda_3^{3 \times 3}(\epsilon))$. -/
noncomputable def approxEig3x3Vec (η lam : ℝ) (M : ℕ) (D ε : ℝ) : Fin 3 → ℝ :=
  ![approxEig3x3First η lam M D ε, approxEig3x3Second η lam M D ε, approxEig3x3Third η lam M D ε]

/-- Vector of approximated $(3, 2)$ eigenvalues
$(\lambda_1^{3 \times 2}(\epsilon), \lambda_2^{3 \times 2}(\epsilon),
\lambda_3^{3 \times 2}(\epsilon))$. -/
noncomputable def approxEig3x2Vec (η lam : ℝ) (M : ℕ) (D ε : ℝ) : Fin 3 → ℝ :=
  ![approxEig3x2First η lam M D ε, approxEig3x2Second η lam M D ε, approxEig3x2Third η lam M D ε]

/-- Vector of approximated $(2, 2)$ eigenvalues
$(\lambda_1^{2 \times 2}(\epsilon), \lambda_2^{2 \times 2}(\epsilon))$. -/
noncomputable def approxEig2x2Vec (η lam : ℝ) (M : ℕ) (D ε : ℝ) : Fin 2 → ℝ :=
  ![approxEig2x2First η lam M D ε, approxEig2x2Second η lam M D ε]

lemma approxEig3x3Vec_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Vec η lam M D ε =
      ![approxEig3x3First η lam M D ε, approxEig3x3Second η lam M D ε,
        approxEig3x3Third η lam M D ε] := by rfl

lemma approxEig3x2Vec_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Vec η lam M D ε =
      ![approxEig3x2First η lam M D ε, approxEig3x2Second η lam M D ε,
        approxEig3x2Third η lam M D ε] := by rfl

lemma approxEig2x2Vec_def (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig2x2Vec η lam M D ε =
      ![approxEig2x2First η lam M D ε, approxEig2x2Second η lam M D ε] := by rfl

@[simp, grind =] lemma approxEig3x3Vec_zero (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Vec η lam M D ε 0 = approxEig3x3First η lam M D ε := by rfl
@[simp, grind =] lemma approxEig3x3Vec_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Vec η lam M D ε 1 = approxEig3x3Second η lam M D ε := by rfl
@[simp, grind =] lemma approxEig3x3Vec_two (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3Vec η lam M D ε 2 = approxEig3x3Third η lam M D ε := by rfl
@[simp, grind =] lemma approxEig3x2Vec_zero (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Vec η lam M D ε 0 = approxEig3x2First η lam M D ε := by rfl
@[simp, grind =] lemma approxEig3x2Vec_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Vec η lam M D ε 1 = approxEig3x2Second η lam M D ε := by rfl
@[simp, grind =] lemma approxEig3x2Vec_two (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Vec η lam M D ε 2 = approxEig3x2Third η lam M D ε := by rfl
@[simp, grind =] lemma approxEig2x2Vec_zero (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig2x2Vec η lam M D ε 0 = approxEig2x2First η lam M D ε := by rfl
@[simp, grind =] lemma approxEig2x2Vec_one (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig2x2Vec η lam M D ε 1 = approxEig2x2Second η lam M D ε := by rfl

/-- Aperture gain function
$\alpha^{3 \times 3}(\epsilon) = \log_2\left(2\zeta\left(\zeta + \frac{1}{\epsilon^2 + 1}\right)
\left(\zeta - \frac{1}{\epsilon^2 + 1}\right)\right)$ (`eq:alpha_3x3`). -/
noncomputable def alpha3x3 (ε : ℝ) : ℝ :=
  Real.logb 2 (2 * zeta ε * (zeta ε + 1 / (ε ^ 2 + 1)) * (zeta ε - 1 / (ε ^ 2 + 1)))

/-- Aperture gain function
$\alpha^{3 \times 2}(\epsilon) = \log_2\left(8\zeta\left(3\zeta +
\frac{3\epsilon^2 + 5}{(\epsilon^2 + 1)^2}\right)\left(\zeta +
\frac{\epsilon^2 - 1}{(\epsilon^2 + 1)^2}\right)\right)$ (`eq:alpha_3x2`). -/
noncomputable def alpha3x2 (ε : ℝ) : ℝ :=
  Real.logb 2
    (8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) *
      (zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2))

/-- Aperture gain function
$\alpha^{2 \times 2}(\epsilon) = \log_2\left(8\zeta\left(3\zeta +
\frac{3\epsilon^2 + 5}{(\epsilon^2 + 1)^2}\right)\right)$ (`eq:alpha_2x2`). -/
noncomputable def alpha2x2 (ε : ℝ) : ℝ :=
  Real.logb 2 (8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2))

lemma alpha3x3_def (ε : ℝ) :
    alpha3x3 ε =
      Real.logb 2 (2 * zeta ε * (zeta ε + 1 / (ε ^ 2 + 1)) * (zeta ε - 1 / (ε ^ 2 + 1))) := by rfl

lemma alpha3x2_def (ε : ℝ) :
    alpha3x2 ε =
      Real.logb 2
        (8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2) *
          (zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2)) := by rfl

lemma alpha2x2_def (ε : ℝ) :
    alpha2x2 ε =
      Real.logb 2 (8 * zeta ε * (3 * zeta ε + (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2)) := by rfl

/-! ### Section V-A eigenvalue identities, inequalities, ordering, and positivity -/

/-- Section V-A property (i): $\lambda_1^{3 \times 3}(\epsilon) = \lambda_1^{3 \times 2}(\epsilon)$.
-/
@[simp]
theorem approxEig3x3First_eq_approxEig3x2First (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x3First η lam M D ε = approxEig3x2First η lam M D ε := by
  rw [approxEig3x3First_def, approxEig3x2First_def]

/-- Section V-A property (i): $\lambda_1^{3 \times 2}(\epsilon) = \lambda_1^{2 \times 2}(\epsilon)$.
-/
@[simp]
theorem approxEig3x2First_eq_approxEig2x2First (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2First η lam M D ε = approxEig2x2First η lam M D ε := by
  rw [approxEig3x2First_def, approxEig2x2First_def]

/-- Section V-A property (ii): $\lambda_2^{3 \times 2}(\epsilon) =
\lambda_2^{2 \times 2}(\epsilon)$. -/
@[simp]
theorem approxEig3x2Second_eq_approxEig2x2Second (η lam : ℝ) (M : ℕ) (D ε : ℝ) :
    approxEig3x2Second η lam M D ε = approxEig2x2Second η lam M D ε := by
  rw [approxEig3x2Second_def, approxEig2x2Second_def]

/-- Section V-A property (ii): for $\epsilon > 0$,
$\lambda_2^{3 \times 2}(\epsilon) \le \lambda_2^{3 \times 3}(\epsilon)$. -/
theorem approxEig3x2Second_le_approxEig3x3Second (η lam : ℝ) (M : ℕ) (D : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    approxEig3x2Second η lam M D ε ≤ approxEig3x3Second η lam M D ε := by
  have hdiff :
      approxEig3x3Second η lam M D ε - approxEig3x2Second η lam M D ε =
        approxEig3x2Third η lam M D ε := by
    rw [approxEig3x3Second_def, approxEig3x2Second_def, approxEig3x2Third_def]
    have hε0 : ε ≠ 0 := hε.ne'
    have h1 : ε ^ 2 + 1 ≠ 0 := by positivity
    by_cases hD : D = 0
    · subst hD; simp
    · field_simp [hε0, h1, hD]; ring
  have hpos : 0 ≤ approxEig3x2Third η lam M D ε := by
    rw [approxEig3x2Third_def]
    exact mul_nonneg (by positivity) (arctan_div_add_sq_sub_one_div_sq_pos hε).le
  linarith

private lemma natCast_pos_of_one_le {M : ℕ} (hM : 1 ≤ M) : (0 : ℝ) < (M : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM))

theorem approxEig3x3First_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x3First η lam M D ε := by
  rw [approxEig3x3First_def, ← zeta_of_ne_zero hε.ne']
  have := zeta_pos ε; have := natCast_pos_of_one_le hM; positivity

theorem approxEig3x3Second_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x3Second η lam M D ε := by
  rw [approxEig3x3Second_def, ← zeta_of_ne_zero hε.ne']
  have := zeta_pos ε; have := natCast_pos_of_one_le hM; positivity

theorem approxEig3x3Third_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x3Third η lam M D ε := by
  rw [approxEig3x3Third_def, ← zeta_of_ne_zero hε.ne']
  have := sub_one_div_sq_add_one_pos hε; have := natCast_pos_of_one_le hM; positivity

theorem approxEig3x2First_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x2First η lam M D ε := by
  rw [← approxEig3x3First_eq_approxEig3x2First]; exact approxEig3x3First_pos hη hlam hM hD hε

theorem approxEig3x2Second_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x2Second η lam M D ε := by
  rw [approxEig3x2Second_def, mul_div_assoc, ← zeta_of_ne_zero hε.ne']
  have := zeta_pos ε; have := natCast_pos_of_one_le hM; positivity

theorem approxEig3x2Third_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig3x2Third η lam M D ε := by
  rw [approxEig3x2Third_def, ← zeta_of_ne_zero hε.ne']
  have := add_sq_sub_one_div_sq_pos hε; have := natCast_pos_of_one_le hM; positivity

theorem approxEig2x2First_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig2x2First η lam M D ε := by
  rw [← approxEig3x2First_eq_approxEig2x2First]; exact approxEig3x2First_pos hη hlam hM hD hε

theorem approxEig2x2Second_pos {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    0 < approxEig2x2Second η lam M D ε := by
  rw [← approxEig3x2Second_eq_approxEig2x2Second]; exact approxEig3x2Second_pos hη hlam hM hD hε

/-- Strict ordering $\lambda_3^{3 \times 3}(\epsilon) < \lambda_2^{3 \times 3}(\epsilon) <
\lambda_1^{3 \times 3}(\epsilon)$ for $\epsilon > 0$. -/
theorem approxEig3x3_strict_order {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    approxEig3x3Third η lam M D ε < approxEig3x3Second η lam M D ε ∧
      approxEig3x3Second η lam M D ε < approxEig3x3First η lam M D ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  have hc : 0 < (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) := by positivity
  have h1 : 1 / (ε ^ 2 + 1) < Real.arctan ε / ε := inv_sq_add_one_lt_arctan_div hε
  have h2 : 0 < 1 / (ε ^ 2 + 1) := by positivity
  constructor
  · rw [approxEig3x3Third_def, approxEig3x3Second_def]
    exact mul_lt_mul_of_pos_left (by linarith) hc
  · rw [approxEig3x3Second_def, approxEig3x3First_def]
    have hrew :
        (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε) =
          (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2) * (2 * (Real.arctan ε / ε)) := by ring
    rw [hrew]
    exact mul_lt_mul_of_pos_left (by linarith) hc

/-- Strict ordering $\lambda_3^{3 \times 2}(\epsilon) < \lambda_2^{3 \times 2}(\epsilon) <
\lambda_1^{3 \times 2}(\epsilon)$ for $\epsilon > 0$. -/
theorem approxEig3x2_strict_order {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) :
    approxEig3x2Third η lam M D ε < approxEig3x2Second η lam M D ε ∧
      approxEig3x2Second η lam M D ε < approxEig3x2First η lam M D ε := by
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  have hc : 0 < (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) := by positivity
  have h1 : 1 / (ε ^ 2 + 1) < Real.arctan ε / ε := inv_sq_add_one_lt_arctan_div hε
  have hz : 0 < Real.arctan ε / ε := (by positivity : 0 < 1 / (ε ^ 2 + 1)).trans h1
  constructor
  · rw [approxEig3x2Third_def, approxEig3x2Second_def, mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ hc
    have hrat : (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2 < (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2 :=
      div_lt_div_of_pos_right (by nlinarith) (by positivity)
    linarith
  · rw [approxEig3x2Second_def, approxEig3x2First_def, mul_div_assoc]
    have hrew :
        (η / (2 * lam)) ^ 2 * (2 * (M : ℝ) / D ^ 2) * (Real.arctan ε / ε) =
          (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2)) * (8 * (Real.arctan ε / ε)) := by ring
    rw [hrew]
    refine mul_lt_mul_of_pos_left ?_ hc
    have hrat : (3 * ε ^ 2 + 5) / (ε ^ 2 + 1) ^ 2 < 5 / (ε ^ 2 + 1) := by
      have hd : 0 < ε ^ 2 + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hd]
      nlinarith [sq_pos_of_pos hε]
    have : 5 / (ε ^ 2 + 1) = 5 * (1 / (ε ^ 2 + 1)) := by ring
    linarith

/-! ### Section V-A property (iii): monotonicity of $\lambda_1, \lambda_2$ and interior maximum
of $\lambda_3$ -/

/-- Section V-A property (iii): $\lambda_1^{3 \times 3}(\epsilon)$ (hence also
$\lambda_1^{3 \times 2}$ and $\lambda_1^{2 \times 2}$) is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_approxEig3x3First {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (approxEig3x3First η lam M D) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := Set.mem_Ioi.mp ha
  have hb0 : 0 < b := Set.mem_Ioi.mp hb
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  rw [approxEig3x3First_def, approxEig3x3First_def, ← zeta_of_ne_zero ha0.ne',
    ← zeta_of_ne_zero hb0.ne']
  exact mul_lt_mul_of_pos_left (strictAntiOn_zeta ha0.le hb0.le hab) (by positivity)

/-- Section V-A property (iii): $\lambda_2^{3 \times 3}(\epsilon)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_approxEig3x3Second {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (approxEig3x3Second η lam M D) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := Set.mem_Ioi.mp ha
  have hb0 : 0 < b := Set.mem_Ioi.mp hb
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  rw [approxEig3x3Second_def, approxEig3x3Second_def, ← zeta_of_ne_zero ha0.ne',
    ← zeta_of_ne_zero hb0.ne']
  have hz : zeta b < zeta a := strictAntiOn_zeta ha0.le hb0.le hab
  have hw : 1 / (b ^ 2 + 1) < 1 / (a ^ 2 + 1) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    nlinarith
  exact mul_lt_mul_of_pos_left (add_lt_add hz hw) (by positivity)

/-- Section V-A property (iii): $\lambda_2^{3 \times 2}(\epsilon)$ (hence also
$\lambda_2^{2 \times 2}(\epsilon)$) is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_approxEig3x2Second {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (approxEig3x2Second η lam M D) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := Set.mem_Ioi.mp ha
  have hb0 : 0 < b := Set.mem_Ioi.mp hb
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  rw [approxEig3x2Second_def, approxEig3x2Second_def, mul_div_assoc, mul_div_assoc,
    ← zeta_of_ne_zero ha0.ne', ← zeta_of_ne_zero hb0.ne']
  have hz : zeta b < zeta a := strictAntiOn_zeta ha0.le hb0.le hab
  have hrat : (3 * b ^ 2 + 5) / (b ^ 2 + 1) ^ 2 < (3 * a ^ 2 + 5) / (a ^ 2 + 1) ^ 2 :=
    strictAntiOn_ratTerm2x2 ha0.le hb0.le hab
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Helper: any continuous function on $[0, \infty)$ vanishing at $0$, positive on $(0, \infty)$,
and tending to $0$ at $\infty$ attains a positive interior global maximum on $(0, \infty)$. -/
theorem exists_isMaxOn_of_continuous_zero_pos_tendsto {F : ℝ → ℝ} (hcont : Continuous F)
    (h0 : F 0 = 0) (hpos : ∀ ε > 0, 0 < F ε)
    (htend : Filter.Tendsto F Filter.atTop (nhds 0)) :
    ∃ ε_star > 0, IsMaxOn F (Set.Ioi 0) ε_star := by
  have hF1 : 0 < F 1 := hpos 1 zero_lt_one
  have hev : ∀ᶠ ε in Filter.atTop, F ε < F 1 := htend.eventually (gt_mem_nhds hF1)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨R₀, hR₀⟩
  set R : ℝ := max 1 R₀
  have h1R : (1 : ℝ) ≤ R := le_max_left 1 R₀
  have h0R : (0 : ℝ) ≤ R := zero_le_one.trans h1R
  obtain ⟨ε_star, hε_mem, hε_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h0R) hcont.continuousOn
  have hF1_le : F 1 ≤ F ε_star := hε_max ⟨zero_le_one, h1R⟩
  have hF_star_pos : 0 < F ε_star := hF1.trans_le hF1_le
  have hε_pos : 0 < ε_star := by
    rcases eq_or_lt_of_le hε_mem.1 with h_eq | h_lt
    · exfalso; rw [← h_eq, h0] at hF_star_pos; exact lt_irrefl 0 hF_star_pos
    · exact h_lt
  refine ⟨ε_star, hε_pos, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := Set.mem_Ioi.mp hε
  by_cases hle : ε ≤ R
  · exact hε_max ⟨hε0.le, hle⟩
  · exact (hR₀ ε ((le_max_right 1 R₀).trans (not_le.mp hle).le)).le.trans hF1_le

/-- Section V-A property (iii): $\lambda_3^{3 \times 3}(\epsilon)$ attains a non-trivial global
maximum at an interior aperture ratio $\epsilon^* > 0$. -/
theorem exists_isMaxOn_approxEig3x3Third {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    ∃ ε_star > 0, IsMaxOn (approxEig3x3Third η lam M D) (Set.Ioi 0) ε_star := by
  set c : ℝ := (η / (2 * lam)) ^ 2 * ((M : ℝ) / D ^ 2)
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  have hc : 0 < c := by positivity
  set G : ℝ → ℝ := fun ε ↦ c * (zeta ε - 1 / (ε ^ 2 + 1))
  have h_inv : Filter.Tendsto (fun ε : ℝ ↦ 1 / (ε ^ 2 + 1)) Filter.atTop (nhds 0) := by
    have h_atTop : Filter.Tendsto (fun ε : ℝ ↦ ε ^ 2 + 1) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add (Filter.tendsto_pow_atTop (by decide)) tendsto_const_nhds
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h_atTop
  have hcont : Continuous G :=
    continuous_const.mul (continuous_zeta.sub
      (continuous_const.div (by fun_prop) (fun ε ↦ by positivity)))
  have h0 : G 0 = 0 := by simp [G]
  have hpos : ∀ ε > 0, 0 < G ε := fun ε hε ↦ mul_pos hc (sub_one_div_sq_add_one_pos hε)
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    simpa [G] using (tendsto_zeta_atTop.sub h_inv).const_mul c
  obtain ⟨ε_star, hε_star, hmax⟩ :=
    exists_isMaxOn_of_continuous_zero_pos_tendsto hcont h0 hpos htend
  refine ⟨ε_star, hε_star, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := Set.mem_Ioi.mp hε
  have hle := hmax hε
  simpa [G, c, approxEig3x3Third_def, zeta_of_ne_zero hε0.ne', zeta_of_ne_zero hε_star.ne']
    using hle

/-- Section V-A property (iii): $\lambda_3^{3 \times 2}(\epsilon)$ attains a non-trivial global
maximum at an interior aperture ratio $\epsilon^* > 0$. -/
theorem exists_isMaxOn_approxEig3x2Third {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    ∃ ε_star > 0, IsMaxOn (approxEig3x2Third η lam M D) (Set.Ioi 0) ε_star := by
  set c : ℝ := (η / (2 * lam)) ^ 2 * ((M : ℝ) / (4 * D ^ 2))
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  have hc : 0 < c := by positivity
  set G : ℝ → ℝ := fun ε ↦ c * (zeta ε + (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2)
  have h_inv : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ 2 + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add (Filter.tendsto_pow_atTop (by decide)) tendsto_const_nhds)
  have h_rat :
      Filter.Tendsto (fun ε : ℝ ↦ (ε ^ 2 - 1) / (ε ^ 2 + 1) ^ 2) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ε ↦ ?_) h_inv
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (ε ^ 2 + 1) ^ 2),
      show (ε ^ 2 + 1)⁻¹ = (ε ^ 2 + 1) / (ε ^ 2 + 1) ^ 2 by
        have : ε ^ 2 + 1 ≠ 0 := by positivity
        field_simp [this]]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) (by positivity)
    constructor <;> nlinarith [sq_nonneg ε]
  have hcont : Continuous G :=
    continuous_const.mul (continuous_zeta.add
      ((by fun_prop : Continuous fun ε : ℝ ↦ ε ^ 2 - 1).div (by fun_prop)
        (fun ε ↦ by positivity)))
  have h0 : G 0 = 0 := by dsimp [G]; norm_num
  have hpos : ∀ ε > 0, 0 < G ε := fun ε hε ↦ mul_pos hc (add_sq_sub_one_div_sq_pos hε)
  have htend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    simpa [G] using (tendsto_zeta_atTop.add h_rat).const_mul c
  obtain ⟨ε_star, hε_star, hmax⟩ :=
    exists_isMaxOn_of_continuous_zero_pos_tendsto hcont h0 hpos htend
  refine ⟨ε_star, hε_star, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := Set.mem_Ioi.mp hε
  have hle := hmax hε
  simpa [G, c, approxEig3x2Third_def, zeta_of_ne_zero hε0.ne', zeta_of_ne_zero hε_star.ne']
    using hle

/-- As a function of the antenna spacing $\Delta_T > 0$, the first and second continuum eigenvalues
are strictly decreasing while $\lambda_3^{3 \times 3}$ and $\lambda_3^{3 \times 2}$ each attain a
non-trivial interior maximum (Section V-A property (iii)). -/
theorem approxEig_spacing_monotonicity_and_max {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) {D : ℝ} (hD : 0 < D) :
    StrictAntiOn (fun Δ_T ↦ approxEig3x3First η lam M D (apertureRatio M Δ_T D)) (Set.Ioi 0) ∧
      StrictAntiOn (fun Δ_T ↦ approxEig3x3Second η lam M D (apertureRatio M Δ_T D)) (Set.Ioi 0) ∧
      StrictAntiOn (fun Δ_T ↦ approxEig3x2Second η lam M D (apertureRatio M Δ_T D)) (Set.Ioi 0) ∧
      (∃ Δ_star > 0,
        IsMaxOn (fun Δ_T ↦ approxEig3x3Third η lam M D (apertureRatio M Δ_T D))
          (Set.Ioi 0) Δ_star) ∧
      (∃ Δ_star > 0,
        IsMaxOn (fun Δ_T ↦ approxEig3x2Third η lam M D (apertureRatio M Δ_T D))
          (Set.Ioi 0) Δ_star) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := natCast_pos_of_one_le hM
  have hap_pos : ∀ {Δ_T : ℝ}, 0 < Δ_T → 0 < apertureRatio M Δ_T D := fun h ↦ by
    rw [apertureRatio_def]; positivity
  have hap_lt : ∀ {a b : ℝ}, a < b → apertureRatio M a D < apertureRatio M b D := fun hab ↦ by
    rw [apertureRatio_def, apertureRatio_def]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hMpos) hD
  refine ⟨fun a ha b hb hab ↦
      strictAntiOn_approxEig3x3First hη hlam hM hD (hap_pos ha) (hap_pos hb) (hap_lt hab),
    fun a ha b hb hab ↦
      strictAntiOn_approxEig3x3Second hη hlam hM hD (hap_pos ha) (hap_pos hb) (hap_lt hab),
    fun a ha b hb hab ↦
      strictAntiOn_approxEig3x2Second hη hlam hM hD (hap_pos ha) (hap_pos hb) (hap_lt hab),
    ?_, ?_⟩
  · obtain ⟨ε_star, hε, hmax⟩ := exists_isMaxOn_approxEig3x3Third hη hlam hM hD
    refine ⟨ε_star * D / (M : ℝ), by positivity, fun Δ_T hΔ ↦ ?_⟩
    have hre : apertureRatio M (ε_star * D / (M : ℝ)) D = ε_star := by
      rw [apertureRatio_def]; field_simp [hMpos.ne', hD.ne']
    change approxEig3x3Third η lam M D (apertureRatio M Δ_T D) ≤
      approxEig3x3Third η lam M D (apertureRatio M (ε_star * D / (M : ℝ)) D)
    rw [hre]
    exact hmax (hap_pos hΔ)
  · obtain ⟨ε_star, hε, hmax⟩ := exists_isMaxOn_approxEig3x2Third hη hlam hM hD
    refine ⟨ε_star * D / (M : ℝ), by positivity, fun Δ_T hΔ ↦ ?_⟩
    have hre : apertureRatio M (ε_star * D / (M : ℝ)) D = ε_star := by
      rw [apertureRatio_def]; field_simp [hMpos.ne', hD.ne']
    change approxEig3x2Third η lam M D (apertureRatio M Δ_T D) ≤
      approxEig3x2Third η lam M D (apertureRatio M (ε_star * D / (M : ℝ)) D)
    rw [hre]
    exact hmax (hap_pos hΔ)

end Papers.arxiv_2311_18334

end
