module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Anisotropic 3D Phase Function, Planck Spectrum, and Monotone RTE Iteration

Foundational physical and analytic theory for 3D radiative transfer with anisotropic scattering
under standard Lean axioms:

1. **Planck spectrum and Stefan–Boltzmann integral**: `planckFun`, `scaledPlanckFun`, scaling
   identity, positivity, temperature monotonicity, and the exact integral $(\pi^4 / 15) T^4$.
2. **Anisotropic 3D phase function**: `anisoPhase3D`, symmetry, nonnegativity characterization
   $|\beta| \le 1$, spherical normalization to $4\pi$, and witnesses for
   $\beta \in \{0, 1/2, 3/4\}$.
3. **Spherical moments and 3D RTE equivalence**: `meanIntensity3D`, `fluxVector3D`, `rteSource3D`,
   flux-to-mean bound, and exact algebraic equivalences for transport and radiative equilibrium.
4. **Monotone iteration step**: `StrictPointwiseLt`, weak and strict source monotonicity, and
   temperature-update monotonicity.

## Source correspondence

- `scatteringPHT.tex`, Sections 1, 2, 3, and 5.3 (compiled lines
  193–292 and 646–659): polar phase plot ($\beta \in \{0, 1/2, 3/4\}$), 3D RTE and equilibrium,
  Planck function and scaling, Stefan–Boltzmann integral, moment-source reformulation `rteSource3D`,
  and monotone order `StrictPointwiseLt`.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_05833

open KineticTransport MeasureTheory Filter Set
open scoped Real InnerProductSpace

/-! ### 1. Planck function and Stefan–Boltzmann integral -/

/-- Unscaled Planck black-body spectral radiance
$B_\nu(T) = 2 h \nu^3 / (c^2 (e^{h \nu / (k T)} - 1))$. -/
def planckFun (h c k ν T : ℝ) : ℝ :=
  2 * h * ν ^ 3 / (c ^ 2 * (Real.exp (h * ν / (k * T)) - 1))

/-- Function-level unfolding lemma for `planckFun`. -/
theorem planckFun_def : planckFun = fun h c k ν T : ℝ ↦
    2 * h * ν ^ 3 / (c ^ 2 * (Real.exp (h * ν / (k * T)) - 1)) := by
  funext h c k ν T; rw [planckFun]

/-- Pointwise evaluation lemma for `planckFun`. -/
theorem planckFun_apply (h c k ν T : ℝ) :
    planckFun h c k ν T = 2 * h * ν ^ 3 / (c ^ 2 * (Real.exp (h * ν / (k * T)) - 1)) := by
  rw [planckFun]

/-- Scaled Planck function $B_0 \nu^3 / (e^{\nu / T} - 1)$. -/
def scaledPlanckFun (B₀ ν T : ℝ) : ℝ := B₀ * (ν ^ 3 / (Real.exp (ν / T) - 1))

/-- Function-level unfolding lemma for `scaledPlanckFun`. -/
theorem scaledPlanckFun_def :
    scaledPlanckFun = fun B₀ ν T : ℝ ↦ B₀ * (ν ^ 3 / (Real.exp (ν / T) - 1)) := by
  funext B₀ ν T; rw [scaledPlanckFun]

/-- Pointwise evaluation lemma for `scaledPlanckFun`. -/
theorem scaledPlanckFun_apply (B₀ ν T : ℝ) :
    scaledPlanckFun B₀ ν T = B₀ * (ν ^ 3 / (Real.exp (ν / T) - 1)) := by
  rw [scaledPlanckFun]

/-- Scaling relation between `planckFun` and `scaledPlanckFun` under
$\nu' = \alpha \nu$, $T' = \alpha (k/h) T$, and $B_0 = 2 h / (c^2 \alpha^3)$. -/
theorem planckFun_eq_scaledPlanckFun {α h c k ν T : ℝ} (hα : α ≠ 0) (hh : h ≠ 0) :
    planckFun h c k ν T =
      scaledPlanckFun (2 * h / (c ^ 2 * α ^ 3)) (α * ν) (α * (k / h) * T) := by
  have hexp : α * ν / (α * (k / h) * T) = h * ν / (k * T) := by
    by_cases hkT : k * T = 0
    · have hden : α * (k / h) * T = 0 := by linear_combination (α / h) * hkT
      rw [hden, hkT, div_zero, div_zero]
    · have hk := left_ne_zero_of_mul hkT; have hT := right_ne_zero_of_mul hkT; field_simp
  rw [planckFun_apply, scaledPlanckFun_apply, hexp]
  set D : ℝ := Real.exp (h * ν / (k * T)) - 1
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hD : D = 0 <;> [simp [hD]; field_simp]

/-- Positivity of `planckFun` for positive parameters, frequency, and temperature. -/
theorem planckFun_pos {h c k ν T : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hν : 0 < ν) (hT : 0 < T) : 0 < planckFun h c k ν T := by
  rw [planckFun_apply]
  exact div_pos (by positivity)
    (mul_pos (sq_pos_of_pos hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))))

/-- Strict monotonicity of `planckFun` in temperature `T > 0` for positive `h, c, k, ν`. -/
theorem planckFun_strictMono_temp {h c k ν T₁ T₂ : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ < T₂) :
    planckFun h c k ν T₁ < planckFun h c k ν T₂ := by
  rw [planckFun_apply, planckFun_apply]
  have hT₂ : 0 < T₂ := hT₁.trans hT
  have hexp : Real.exp (h * ν / (k * T₂)) < Real.exp (h * ν / (k * T₁)) := Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_left (mul_pos hh hν) (mul_pos hk hT₁) (mul_lt_mul_of_pos_left hT hk))
  have hden₂ : 0 < c ^ 2 * (Real.exp (h * ν / (k * T₂)) - 1) :=
    mul_pos (sq_pos_of_pos hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  exact div_lt_div_of_pos_left (by positivity) hden₂
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hexp 1) (sq_pos_of_pos hc))

/-- Weak monotonicity of `planckFun` in temperature `T > 0` for positive `h, c, k, ν`. -/
theorem planckFun_mono_temp {h c k ν T₁ T₂ : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂) :
    planckFun h c k ν T₁ ≤ planckFun h c k ν T₂ :=
  (eq_or_lt_of_le hT).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (planckFun_strictMono_temp hh hc hk hν hT₁ h).le

private theorem tsum_cube_mul_exp_neg_eq {ν : ℝ} (hν : 0 < ν) :
    ∑' n : ℕ, ν ^ 3 * Real.exp (-((n + 1 : ℝ) * ν)) = ν ^ 3 / (Real.exp ν - 1) := by
  have hsum := (hasSum_geometric_of_lt_one (Real.exp_nonneg (-ν))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))).mul_left (ν ^ 3 * Real.exp (-ν))
  have hterm : (fun n : ℕ ↦ ν ^ 3 * Real.exp (-ν) * (Real.exp (-ν)) ^ n) =
      fun n : ℕ ↦ ν ^ 3 * Real.exp (-((n + 1 : ℝ) * ν)) := by
    ext n; rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hterm] at hsum
  refine hsum.tsum_eq.trans ?_
  have h1 : Real.exp ν ≠ 0 := (Real.exp_pos ν).ne'
  have h2 : Real.exp ν - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hν).ne'
  have h3 : 1 - Real.exp (-ν) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)).ne'
  rw [Real.exp_neg] at h3 ⊢; field_simp

private theorem integral_Ioi_cube_mul_exp_neg (n : ℕ) :
    ∫ ν in Ioi (0 : ℝ), ν ^ 3 * Real.exp (-((n + 1 : ℝ) * ν)) =
      6 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) := by
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := (n + 1 : ℝ))
    (by norm_num) (by positivity)
  have hcongr : ∫ ν in Ioi (0 : ℝ), ν ^ 3 * Real.exp (-((n + 1 : ℝ) * ν)) =
      ∫ ν in Ioi (0 : ℝ), ν ^ ((4 : ℝ) - 1) * Real.exp (-((n + 1 : ℝ) * ν)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hcongr, hgam, hG4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div_pow]
  push_cast; ring

/-- Exact Stefan–Boltzmann dimensionless integral
$\int_0^\infty \nu^3 / (e^\nu - 1)\,\mathrm{d}\nu = \pi^4 / 15$. -/
theorem integral_Ioi_cube_div_exp_sub_one :
    ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp ν - 1) = Real.pi ^ 4 / 15 := by
  let F : ℕ → ℝ → ℝ := fun n ν ↦ ν ^ 3 * Real.exp (-((n + 1 : ℝ) * ν))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi 0) := fun n ↦
    .of_integral_ne_zero (by rw [integral_Ioi_cube_mul_exp_neg n]; positivity)
  have hF_norm : ∀ n : ℕ, ∫ ν in Ioi (0 : ℝ), ‖F n ν‖ =
      6 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4) := fun n ↦
    (setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg (le_of_lt hν) 3) (Real.exp_nonneg _))).trans
      (integral_Ioi_cube_mul_exp_neg n)
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) (Real.pi ^ 4 / 90) := by
    convert (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 4) 1).mpr
      hasSum_zeta_four using 1
    norm_num
  have htsum := integral_tsum_of_summable_integral_norm hF_int
    (by simp_rw [hF_norm]; exact hzeta.summable.mul_left 6)
  have hcongr : ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp ν - 1) =
      ∫ ν in Ioi (0 : ℝ), ∑' n : ℕ, F n ν :=
    setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ (tsum_cube_mul_exp_neg_eq hν).symm
  rw [hcongr, ← htsum]
  simp_rw [F, integral_Ioi_cube_mul_exp_neg, tsum_mul_left, hzeta.tsum_eq]; ring

/-- Scaled Stefan–Boltzmann integral
$\int_0^\infty \nu^3 / (e^{\nu / T} - 1)\,\mathrm{d}\nu = (\pi^4 / 15) T^4$ for `0 < T`. -/
theorem integral_Ioi_cube_div_exp_sub_one_div {T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp (ν / T) - 1) = (Real.pi ^ 4 / 15) * T ^ 4 := by
  have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ 3 / (Real.exp u - 1)) 0 (inv_pos.mpr hT)
  rw [mul_zero, inv_inv, smul_eq_mul, integral_Ioi_cube_div_exp_sub_one] at hsub
  have hcongr : ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp (ν / T) - 1) =
      ∫ ν in Ioi (0 : ℝ), T ^ 3 * ((T⁻¹ * ν) ^ 3 / (Real.exp (T⁻¹ * ν) - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ν _ ↦ by
      rw [show ν / T = T⁻¹ * ν by ring, mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hT.ne', one_pow, one_mul]
  rw [hcongr, integral_const_mul, hsub]; ring

/-- Exact Stefan–Boltzmann frequency integral for `scaledPlanckFun`:
$\int_0^\infty B_0 \nu^3 / (e^{\nu / T} - 1)\,\mathrm{d}\nu = B_0 (\pi^4 / 15) T^4$. -/
theorem integral_Ioi_scaledPlanckFun {B₀ T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), scaledPlanckFun B₀ ν T = B₀ * (Real.pi ^ 4 / 15) * T ^ 4 := by
  simp_rw [scaledPlanckFun_apply, integral_const_mul, integral_Ioi_cube_div_exp_sub_one_div hT]
  ring

/-- Integrability of `planckFun` on `(0, ∞)` for positive parameters and temperature. -/
theorem integrableOn_Ioi_planckFun {h c k T : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hT : 0 < T) : IntegrableOn (fun ν ↦ planckFun h c k ν T) (Ioi 0) := by
  have heq : (fun ν ↦ planckFun h c k ν T) =
      fun ν ↦ scaledPlanckFun (2 * h / c ^ 2) ν ((k / h) * T) :=
    funext fun ν ↦ by simpa using planckFun_eq_scaledPlanckFun (α := 1) one_ne_zero hh.ne'
  rw [heq]
  exact .of_integral_ne_zero (by rw [integral_Ioi_scaledPlanckFun (by positivity)]; positivity)

/-! ### 2. Anisotropic 3D phase function -/

/-- Anisotropic 3D phase function $p(\omega, \omega') = 1 + \beta \langle \omega, \omega' \rangle$
on $S^2$. -/
def anisoPhase3D (β : ℝ) (ω ω' : UnitSphere 3) : ℝ := 1 + β * ⟪ω.1, ω'.1⟫_ℝ

/-- Function-level unfolding lemma for `anisoPhase3D`. -/
theorem anisoPhase3D_def :
    anisoPhase3D = fun β : ℝ ↦ fun ω ω' : UnitSphere 3 ↦ 1 + β * ⟪ω.1, ω'.1⟫_ℝ := by
  funext β ω ω'; rw [anisoPhase3D]

/-- Pointwise evaluation lemma for `anisoPhase3D`. -/
theorem anisoPhase3D_apply (β : ℝ) (ω ω' : UnitSphere 3) :
    anisoPhase3D β ω ω' = 1 + β * ⟪ω.1, ω'.1⟫_ℝ := by rw [anisoPhase3D]

/-- Isotropic phase function at $\beta = 0$ equals $1$. -/
@[simp] theorem anisoPhase3D_zero (ω ω' : UnitSphere 3) : anisoPhase3D 0 ω ω' = 1 := by
  simp [anisoPhase3D_apply]

/-- Symmetry of `anisoPhase3D`: $p(\omega, \omega') = p(\omega', \omega)$. -/
theorem anisoPhase3D_symm (β : ℝ) (ω ω' : UnitSphere 3) :
    anisoPhase3D β ω ω' = anisoPhase3D β ω' ω := by
  simp only [anisoPhase3D_apply, real_inner_comm]

private theorem abs_inner_sphere_le_one (ω ω' : UnitSphere 3) : |⟪ω.1, ω'.1⟫_ℝ| ≤ 1 :=
  (abs_real_inner_le_norm ω.1 ω'.1).trans_eq
    (by rw [mem_sphere_zero_iff_norm.mp ω.2, mem_sphere_zero_iff_norm.mp ω'.2, one_mul])

/-- Nonnegativity of `anisoPhase3D` whenever $|\beta| \le 1$. -/
theorem anisoPhase3D_nonneg {β : ℝ} (hβ : |β| ≤ 1) (ω ω' : UnitSphere 3) :
    0 ≤ anisoPhase3D β ω ω' := by
  rw [anisoPhase3D_apply]
  have hbd : |β * ⟪ω.1, ω'.1⟫_ℝ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_inner_sphere_le_one ω ω') (abs_nonneg _)).trans
      (by linarith)
  linarith [neg_le_of_abs_le hbd]

/-- Strict positivity of `anisoPhase3D` whenever $|\beta| < 1$. -/
theorem anisoPhase3D_pos {β : ℝ} (hβ : |β| < 1) (ω ω' : UnitSphere 3) :
    0 < anisoPhase3D β ω ω' := by
  rw [anisoPhase3D_apply]
  have hbd : |β * ⟪ω.1, ω'.1⟫_ℝ| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_inner_sphere_le_one ω ω') (abs_nonneg _)).trans_lt
      (by linarith)
  linarith [neg_lt_of_abs_lt hbd]

/-- Exact characterization of nonnegativity of `anisoPhase3D`: nonnegativity on $S^2 \times S^2$
holds if and only if $|\beta| \le 1$. -/
theorem anisoPhase3D_nonneg_iff (β : ℝ) :
    (∀ ω ω' : UnitSphere 3, 0 ≤ anisoPhase3D β ω ω') ↔ |β| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hβ ω ω' ↦ anisoPhase3D_nonneg hβ ω ω'⟩
  let e₀ : UnitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : UnitSphere 3 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have he₀ : ⟪e₀.1, e₀.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.2, one_pow]
  have h1 := h e₀ e₀; have h2 := h e₀ neg_e₀
  rw [anisoPhase3D_apply, he₀, mul_one] at h1
  rw [anisoPhase3D_apply, show neg_e₀.1 = -e₀.1 from rfl, inner_neg_right, he₀, mul_neg_one] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Spherical normalization: $\int_{S^2} (1 + \beta \langle \omega, \omega' \rangle)\,
\mathrm{d}\sigma(\omega') = 4\pi$ for every $\beta \in \mathbb{R}$ and $\omega \in S^2$. -/
theorem integral_anisoPhase3D_eq_four_pi (β : ℝ) (ω : UnitSphere 3) :
    ∫ ω' : UnitSphere 3, anisoPhase3D β ω ω' ∂sphereMeasure 3 = 4 * Real.pi := by
  have hrew : (fun ω' : UnitSphere 3 ↦ anisoPhase3D β ω ω') =
      fun ω' ↦ (1 : ℝ) + β * ⟪ω'.1, ω.1⟫_ℝ :=
    funext fun ω' ↦ by rw [anisoPhase3D_apply, real_inner_comm]
  have hint_inner :
      Integrable (fun ω' : UnitSphere 3 ↦ β * ⟪ω'.1, ω.1⟫_ℝ) (sphereMeasure 3) :=
    (by fun_prop : Continuous fun ω' : UnitSphere 3 ↦ β * ⟪ω'.1, ω.1⟫_ℝ)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hrew, integral_add (integrable_const 1) hint_inner, integral_const, smul_eq_mul, mul_one,
    ← sphereArea_def, sphereArea_three, integral_const_mul, integral_sphere_inner_eq_zero,
    mul_zero, add_zero]

/-- Polar-plot witnesses for $\beta \in \{0, 1/2, 3/4\}$, verifying nonnegativity, spherical
normalization to $4\pi$, and forward-scattering values. -/
theorem anisoPhase3D_polar_witnesses :
    (∀ β ∈ ({0, 1 / 2, 3 / 4} : Set ℝ),
      (∀ ω ω' : UnitSphere 3, 0 ≤ anisoPhase3D β ω ω') ∧
      (∀ ω : UnitSphere 3, ∫ ω', anisoPhase3D β ω ω' ∂sphereMeasure 3 = 4 * Real.pi)) ∧
    (∀ ω ω' : UnitSphere 3, anisoPhase3D 0 ω ω' = 1) ∧
    (∀ ω : UnitSphere 3, anisoPhase3D (1 / 2) ω ω = 3 / 2) ∧
    (∀ ω : UnitSphere 3, anisoPhase3D (3 / 4) ω ω = 7 / 4) := by
  refine ⟨fun β hβ ↦ ⟨?_, integral_anisoPhase3D_eq_four_pi β⟩, anisoPhase3D_zero, ?_, ?_⟩
  · rcases hβ with rfl | rfl | rfl <;> exact anisoPhase3D_nonneg (by norm_num)
  · intro ω; rw [anisoPhase3D_apply, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2]
    norm_num
  · intro ω; rw [anisoPhase3D_apply, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2]
    norm_num

/-! ### 3. Spherical moments and 3D radiative transfer equivalence -/

/-- Zeroth spherical moment (mean intensity) $J = \frac{1}{4\pi} \int_{S^2} I(\omega)\,
\mathrm{d}\sigma(\omega)$. -/
def meanIntensity3D (I : UnitSphere 3 → ℝ) : ℝ := (4 * Real.pi)⁻¹ * ∫ ω, I ω ∂sphereMeasure 3

/-- Function-level unfolding lemma for `meanIntensity3D`. -/
theorem meanIntensity3D_def :
    meanIntensity3D = fun I : UnitSphere 3 → ℝ ↦ (4 * Real.pi)⁻¹ * ∫ ω, I ω ∂sphereMeasure 3 := by
  funext I; rw [meanIntensity3D]

/-- Pointwise evaluation lemma for `meanIntensity3D`. -/
theorem meanIntensity3D_apply (I : UnitSphere 3 → ℝ) :
    meanIntensity3D I = (4 * Real.pi)⁻¹ * ∫ ω, I ω ∂sphereMeasure 3 := by rw [meanIntensity3D]

/-- First spherical moment (radiative flux vector) $\mathbf{K} = \frac{1}{4\pi} \int_{S^2}
I(\omega) \omega\,\mathrm{d}\sigma(\omega)$. -/
def fluxVector3D (I : UnitSphere 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (4 * Real.pi)⁻¹ • ∫ ω, I ω • ω.1 ∂sphereMeasure 3

/-- Function-level unfolding lemma for `fluxVector3D`. -/
theorem fluxVector3D_def :
    fluxVector3D = fun I : UnitSphere 3 → ℝ ↦
      (4 * Real.pi)⁻¹ • ∫ ω, I ω • ω.1 ∂sphereMeasure 3 := by
  funext I; rw [fluxVector3D]

/-- Pointwise evaluation lemma for `fluxVector3D`. -/
theorem fluxVector3D_apply (I : UnitSphere 3 → ℝ) :
    fluxVector3D I = (4 * Real.pi)⁻¹ • ∫ ω, I ω • ω.1 ∂sphereMeasure 3 := by rw [fluxVector3D]

/-- Mean intensity of a constant radiance field equals the constant. -/
@[simp] theorem meanIntensity3D_const (c : ℝ) :
    meanIntensity3D (fun _ : UnitSphere 3 ↦ c) = c := by
  rw [meanIntensity3D_apply, integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]
  field_simp [Real.pi_ne_zero]

/-- Radiative flux vector of a constant radiance field vanishes. -/
@[simp] theorem fluxVector3D_const (c : ℝ) :
    fluxVector3D (fun _ : UnitSphere 3 ↦ c) = 0 := by
  rw [fluxVector3D_apply, smul_eq_zero]; right
  refine ext_inner_right ℝ fun ξ ↦ ?_
  have hint : Integrable (fun ω : UnitSphere 3 ↦ c • ω.1) (sphereMeasure 3) :=
    (by fun_prop : Continuous fun ω : UnitSphere 3 ↦ c • ω.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [real_inner_comm, ← integral_inner hint, inner_zero_left]
  simp_rw [inner_smul_right, integral_const_mul]
  rw [show (fun ω : UnitSphere 3 ↦ ⟪ξ, ω.1⟫_ℝ) = fun ω ↦ ⟪ω.1, ξ⟫_ℝ from
      funext fun ω ↦ (real_inner_comm ξ ω.1).symm, integral_sphere_inner_eq_zero ξ, mul_zero]

/-- Nonnegativity of `meanIntensity3D` for nonnegative radiance fields. -/
theorem meanIntensity3D_nonneg {I : UnitSphere 3 → ℝ} (hI : ∀ ω, 0 ≤ I ω) :
    0 ≤ meanIntensity3D I := mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg hI)

/-- Monotonicity of `meanIntensity3D` for integrable radiance fields. -/
theorem meanIntensity3D_mono {I₁ I₂ : UnitSphere 3 → ℝ}
    (h₁ : Integrable I₁ (sphereMeasure 3)) (h₂ : Integrable I₂ (sphereMeasure 3))
    (h : ∀ ω, I₁ ω ≤ I₂ ω) : meanIntensity3D I₁ ≤ meanIntensity3D I₂ :=
  mul_le_mul_of_nonneg_left (integral_mono h₁ h₂ h) (by positivity)

/-- Radiative flux norm is bounded by the mean intensity for nonnegative radiance fields:
$\|\mathbf{K}\| \le J$. -/
theorem norm_fluxVector3D_le_meanIntensity3D {I : UnitSphere 3 → ℝ} (hI : ∀ ω, 0 ≤ I ω) :
    ‖fluxVector3D I‖ ≤ meanIntensity3D I := by
  rw [fluxVector3D_apply, meanIntensity3D_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [norm_smul, Real.norm_of_nonneg (hI ω), mem_sphere_zero_iff_norm.mp ω.2, mul_one]

private theorem integrable_mul_inner_sphere3 {I : UnitSphere 3 → ℝ}
    (hI : Integrable I (sphereMeasure 3)) (w : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ω : UnitSphere 3 ↦ I ω * ⟪ω.1, w⟫_ℝ) (sphereMeasure 3) := by
  refine (hI.norm.const_mul ‖w‖).mono' (hI.aestronglyMeasurable.mul
    (continuous_subtype_val.inner continuous_const).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, mul_comm ‖w‖]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.mp ω.2, one_mul]))
    (norm_nonneg _)

private theorem integrable_anisoPhase3D_mul {I : UnitSphere 3 → ℝ}
    (hI : Integrable I (sphereMeasure 3)) (β : ℝ) (ω : UnitSphere 3) :
    Integrable (fun ω' ↦ anisoPhase3D β ω ω' * I ω') (sphereMeasure 3) := by
  have hrew : (fun ω' ↦ anisoPhase3D β ω ω' * I ω') =
      fun ω' ↦ I ω' + β * (I ω' * ⟪ω'.1, ω.1⟫_ℝ) :=
    funext fun ω' ↦ by rw [anisoPhase3D_apply, real_inner_comm ω.1]; ring
  rw [hrew]; exact hI.add ((integrable_mul_inner_sphere3 hI ω.1).const_mul β)

/-- Exact moment expansion of the anisotropic scattering integral on $S^2$:
$\frac{1}{4\pi} \int_{S^2} (1 + \beta \langle \omega, \omega' \rangle) I(\omega')\,
\mathrm{d}\sigma(\omega') = J(I) + \beta \langle \omega, \mathbf{K}(I) \rangle$. -/
theorem mean_anisoPhase3D_mul_eq {I : UnitSphere 3 → ℝ} (hI : Integrable I (sphereMeasure 3))
    (β : ℝ) (ω : UnitSphere 3) :
    (4 * Real.pi)⁻¹ * ∫ ω', anisoPhase3D β ω ω' * I ω' ∂sphereMeasure 3 =
      meanIntensity3D I + β * ⟪ω.1, fluxVector3D I⟫_ℝ := by
  have hrew : (fun ω' : UnitSphere 3 ↦ anisoPhase3D β ω ω' * I ω') =
      fun ω' ↦ I ω' + β * (I ω' * ⟪ω'.1, ω.1⟫_ℝ) :=
    funext fun ω' ↦ by rw [anisoPhase3D_apply, real_inner_comm ω.1]; ring
  have hK : ⟪ω.1, fluxVector3D I⟫_ℝ =
      (4 * Real.pi)⁻¹ * ∫ ω', I ω' * ⟪ω'.1, ω.1⟫_ℝ ∂sphereMeasure 3 := by
    rw [real_inner_comm, fluxVector3D_apply, inner_smul_left, RCLike.conj_to_real,
      ← sphereFirstMoment_def I, inner_sphereFirstMoment hI ω.1]
  rw [hrew, integral_add hI ((integrable_mul_inner_sphere3 hI ω.1).const_mul β),
    integral_const_mul, mul_add, ← meanIntensity3D_apply, hK]; ring

/-- Algebraically consistent 3D radiative transfer source term
$\mathcal{S}(\omega) = \kappa(1 - a) B + \kappa a (J + \beta \langle \omega, \mathbf{K} \rangle)$.
-/
def rteSource3D (κ a β B J : ℝ) (K : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  κ * (1 - a) * B + κ * a * (J + β * ⟪ω.1, K⟫_ℝ)

/-- Function-level unfolding lemma for `rteSource3D`. -/
theorem rteSource3D_def :
    rteSource3D = fun κ a β B J : ℝ ↦ fun K : EuclideanSpace ℝ (Fin 3) ↦
      fun ω : UnitSphere 3 ↦ κ * (1 - a) * B + κ * a * (J + β * ⟪ω.1, K⟫_ℝ) := by
  funext κ a β B J K ω; rw [rteSource3D]

/-- Pointwise evaluation lemma for `rteSource3D`. -/
theorem rteSource3D_apply (κ a β B J : ℝ) (K : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    rteSource3D κ a β B J K ω = κ * (1 - a) * B + κ * a * (J + β * ⟪ω.1, K⟫_ℝ) := by
  rw [rteSource3D]

/-- Exact algebraic equivalence between the integro-differential 3D RTE balance and the
moment-source form `dI + κ * I ω = rteSource3D κ a β B (meanIntensity3D I) (fluxVector3D I) ω`. -/
theorem rteTransportLHS_eq_iff {I : UnitSphere 3 → ℝ} (hI : Integrable I (sphereMeasure 3))
    (dI κ a β B : ℝ) (ω : UnitSphere 3) :
    dI + κ * a *
        (I ω - (4 * Real.pi)⁻¹ * ∫ ω', anisoPhase3D β ω ω' * I ω' ∂sphereMeasure 3) =
      κ * (1 - a) * (B - I ω) ↔
      dI + κ * I ω = rteSource3D κ a β B (meanIntensity3D I) (fluxVector3D I) ω := by
  rw [mean_anisoPhase3D_mul_eq hI β ω, rteSource3D_apply]
  constructor <;> intro h <;> linarith

private theorem sphere_equilibrium_integrand_eq {κ a B : ℝ → ℝ} {I : ℝ → UnitSphere 3 → ℝ}
    {ν : ℝ} (hI : Integrable (I ν) (sphereMeasure 3)) :
    ∫ ω, κ ν * (1 - a ν) * (B ν - I ν ω) ∂sphereMeasure 3 =
      -(4 * Real.pi) * (κ ν * (1 - a ν) * (meanIntensity3D (I ν) - B ν)) := by
  rw [integral_const_mul, integral_sub (integrable_const (B ν)) hI, integral_const, smul_eq_mul,
    ← sphereArea_def, sphereArea_three]
  have hmean : ∫ ω, I ν ω ∂sphereMeasure 3 = (4 * Real.pi) * meanIntensity3D (I ν) := by
    rw [meanIntensity3D_apply]; field_simp [Real.pi_ne_zero]
  rw [hmean]; ring

/-- Equivalence of frequency-integrability for the double-integral and mean-intensity forms of
the radiative equilibrium equation. -/
theorem integrableOn_radiativeEquilibrium_iff {κ a B : ℝ → ℝ} {I : ℝ → UnitSphere 3 → ℝ}
    (hω : ∀ ν ∈ Ioi (0 : ℝ), Integrable (I ν) (sphereMeasure 3)) :
    IntegrableOn
        (fun ν ↦ ∫ ω, κ ν * (1 - a ν) * (B ν - I ν ω) ∂sphereMeasure 3) (Ioi 0) ↔
      IntegrableOn
        (fun ν ↦ κ ν * (1 - a ν) * (meanIntensity3D (I ν) - B ν)) (Ioi 0) := by
  have hfun : EqOn
      (fun ν ↦ ∫ ω, κ ν * (1 - a ν) * (B ν - I ν ω) ∂sphereMeasure 3)
      (fun ν ↦ -(4 * Real.pi) * (κ ν * (1 - a ν) * (meanIntensity3D (I ν) - B ν)))
      (Ioi 0) := fun ν hν ↦ sphere_equilibrium_integrand_eq (hω ν hν)
  rw [integrableOn_congr_fun hfun measurableSet_Ioi]
  have hne : (-(4 * Real.pi) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  exact ⟨fun h ↦ (h.const_mul (-(4 * Real.pi))⁻¹).congr (ae_of_all _ fun ν ↦ by
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]), fun h ↦ h.const_mul _⟩

/-- Equivalence of the double-integral radiative equilibrium condition and the mean-intensity
equilibrium equation under spherical integrability on `(0, ∞)`. -/
theorem radiativeEquilibrium_iff_meanIntensity {κ a B : ℝ → ℝ} {I : ℝ → UnitSphere 3 → ℝ}
    (hω : ∀ ν ∈ Ioi (0 : ℝ), Integrable (I ν) (sphereMeasure 3)) :
    ∫ ν in Ioi (0 : ℝ),
        ∫ ω, κ ν * (1 - a ν) * (B ν - I ν ω) ∂sphereMeasure 3 = 0 ↔
      ∫ ν in Ioi (0 : ℝ),
        κ ν * (1 - a ν) * (meanIntensity3D (I ν) - B ν) = 0 := by
  have hcongr : ∫ ν in Ioi (0 : ℝ),
        ∫ ω, κ ν * (1 - a ν) * (B ν - I ν ω) ∂sphereMeasure 3 =
      -(4 * Real.pi) * ∫ ν in Ioi (0 : ℝ),
        κ ν * (1 - a ν) * (meanIntensity3D (I ν) - B ν) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦
      sphere_equilibrium_integrand_eq (hω ν hν), integral_const_mul]
  rw [hcongr, mul_eq_zero]
  have hne : (-(4 * Real.pi) : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  simp [hne]

/-! ### 4. Monotone iteration step -/

/-- Strict pointwise order $f \prec g$: $f(x) \le g(x)$ everywhere and $f \ne g$. -/
def StrictPointwiseLt {α : Type*} (f g : α → ℝ) : Prop := (∀ x, f x ≤ g x) ∧ f ≠ g

/-- Unfolding lemma for `StrictPointwiseLt`. -/
theorem strictPointwiseLt_def {α : Type*} (f g : α → ℝ) :
    StrictPointwiseLt f g = ((∀ x, f x ≤ g x) ∧ f ≠ g) := by rw [StrictPointwiseLt]

/-- Characterization of `StrictPointwiseLt`. -/
@[simp, grind =] theorem strictPointwiseLt_iff {α : Type*} (f g : α → ℝ) :
    StrictPointwiseLt f g ↔ (∀ x, f x ≤ g x) ∧ f ≠ g := by rw [StrictPointwiseLt]

/-- Pointwise weak inequality extracted from `StrictPointwiseLt`. -/
theorem StrictPointwiseLt.le {α : Type*} {f g : α → ℝ} (h : StrictPointwiseLt f g) (x : α) :
    f x ≤ g x := h.1 x

/-- Strict inequality at some point extracted from `StrictPointwiseLt`. -/
theorem StrictPointwiseLt.exists_lt {α : Type*} {f g : α → ℝ} (h : StrictPointwiseLt f g) :
    ∃ x, f x < g x := by
  have hne : ∃ x, f x ≠ g x := by by_contra hall; push Not at hall; exact h.2 (funext hall)
  obtain ⟨x, hx⟩ := hne; exact ⟨x, lt_of_le_of_ne (h.1 x) hx⟩

private theorem scatteringOperator_mono {I₁ I₂ : UnitSphere 3 → ℝ}
    (hI₁ : Integrable I₁ (sphereMeasure 3)) (hI₂ : Integrable I₂ (sphereMeasure 3))
    (hI_le : ∀ ω', I₁ ω' ≤ I₂ ω') {β : ℝ} (hβ : |β| ≤ 1) (ω : UnitSphere 3) :
    meanIntensity3D I₁ + β * ⟪ω.1, fluxVector3D I₁⟫_ℝ ≤
      meanIntensity3D I₂ + β * ⟪ω.1, fluxVector3D I₂⟫_ℝ := by
  rw [← mean_anisoPhase3D_mul_eq hI₁ β ω, ← mean_anisoPhase3D_mul_eq hI₂ β ω]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (integrable_anisoPhase3D_mul hI₁ β ω) (integrable_anisoPhase3D_mul hI₂ β ω)
    fun ω' ↦ mul_le_mul_of_nonneg_left (hI_le ω') (anisoPhase3D_nonneg hβ ω ω')) (by positivity)

private theorem scatteringOperator_strictMono {I₁ I₂ : UnitSphere 3 → ℝ}
    (hI₁ : Continuous I₁) (hI₂ : Continuous I₂) (hI_lt : StrictPointwiseLt I₁ I₂)
    {β : ℝ} (hβ : |β| < 1) (ω : UnitSphere 3) :
    meanIntensity3D I₁ + β * ⟪ω.1, fluxVector3D I₁⟫_ℝ <
      meanIntensity3D I₂ + β * ⟪ω.1, fluxVector3D I₂⟫_ℝ := by
  have hint₁ : Integrable I₁ (sphereMeasure 3) :=
    hI₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable I₂ (sphereMeasure 3) :=
    hI₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← mean_anisoPhase3D_mul_eq hint₁ β ω, ← mean_anisoPhase3D_mul_eq hint₂ β ω]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hg_cont : Continuous fun ω' : UnitSphere 3 ↦ anisoPhase3D β ω ω' * (I₂ ω' - I₁ ω') :=
    (continuous_const.add (continuous_const.mul
      (continuous_const.inner continuous_subtype_val))).mul (hI₂.sub hI₁)
  obtain ⟨ω₀, hω₀⟩ := hI_lt.exists_lt
  have hpos : 0 < ∫ ω', anisoPhase3D β ω ω' * (I₂ ω' - I₁ ω') ∂sphereMeasure 3 :=
    integral_pos_of_integrable_nonneg_ne_zero hg_cont
      (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun ω' ↦ mul_nonneg (anisoPhase3D_nonneg hβ.le ω ω') (sub_nonneg.mpr (hI_lt.le ω')))
      (mul_ne_zero (anisoPhase3D_pos hβ ω ω₀).ne' (sub_pos.mpr hω₀).ne')
  have hsub : ∫ ω', anisoPhase3D β ω ω' * (I₂ ω' - I₁ ω') ∂sphereMeasure 3 =
      ∫ ω', anisoPhase3D β ω ω' * I₂ ω' ∂sphereMeasure 3 -
        ∫ ω', anisoPhase3D β ω ω' * I₁ ω' ∂sphereMeasure 3 := by
    simp_rw [mul_sub]
    exact integral_sub
      (integrable_anisoPhase3D_mul hint₂ β ω) (integrable_anisoPhase3D_mul hint₁ β ω)
  linarith

/-- Weak monotonicity of the 3D RTE source term in intensity `I` and temperature `T`. -/
theorem rteSource3D_mono {I₁ I₂ : UnitSphere 3 → ℝ}
    (hI₁ : Integrable I₁ (sphereMeasure 3)) (hI₂ : Integrable I₂ (sphereMeasure 3))
    (hI_le : ∀ ω', I₁ ω' ≤ I₂ ω') {h c k ν T₁ T₂ κ a β : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂)
    (hκ : 0 ≤ κ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hβ : |β| ≤ 1) (ω : UnitSphere 3) :
    rteSource3D κ a β (planckFun h c k ν T₁) (meanIntensity3D I₁) (fluxVector3D I₁) ω ≤
      rteSource3D κ a β (planckFun h c k ν T₂) (meanIntensity3D I₂) (fluxVector3D I₂) ω := by
  simp only [rteSource3D_apply]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (planckFun_mono_temp hh hc hk hν hT₁ hT)
      (mul_nonneg hκ (sub_nonneg.mpr ha₁)))
    (mul_le_mul_of_nonneg_left (scatteringOperator_mono hI₁ hI₂ hI_le hβ ω) (mul_nonneg hκ ha₀))

/-- Strict monotonicity of the 3D RTE source term from continuous `StrictPointwiseLt I₁ I₂`
when `0 < κ`, `0 < a`, `|β| < 1`. -/
theorem rteSource3D_strictMono_intensity {I₁ I₂ : UnitSphere 3 → ℝ}
    (hI₁ : Continuous I₁) (hI₂ : Continuous I₂) (hI_lt : StrictPointwiseLt I₁ I₂)
    {h c k ν T₁ T₂ κ a β : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂)
    (hκ : 0 < κ) (ha₀ : 0 < a) (ha₁ : a ≤ 1) (hβ : |β| < 1) (ω : UnitSphere 3) :
    rteSource3D κ a β (planckFun h c k ν T₁) (meanIntensity3D I₁) (fluxVector3D I₁) ω <
      rteSource3D κ a β (planckFun h c k ν T₂) (meanIntensity3D I₂) (fluxVector3D I₂) ω := by
  simp only [rteSource3D_apply]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (planckFun_mono_temp hh hc hk hν hT₁ hT)
      (mul_nonneg hκ.le (sub_nonneg.mpr ha₁)))
    (mul_lt_mul_of_pos_left (scatteringOperator_strictMono hI₁ hI₂ hI_lt hβ ω) (mul_pos hκ ha₀))

/-- Strict monotonicity of the 3D RTE source term from `T₁ < T₂` when `0 < κ` and `a < 1`. -/
theorem rteSource3D_strictMono_temp {I₁ I₂ : UnitSphere 3 → ℝ}
    (hI₁ : Integrable I₁ (sphereMeasure 3)) (hI₂ : Integrable I₂ (sphereMeasure 3))
    (hI_le : ∀ ω', I₁ ω' ≤ I₂ ω') {h c k ν T₁ T₂ κ a β : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hν : 0 < ν) (hT₁ : 0 < T₁) (hT : T₁ < T₂)
    (hκ : 0 < κ) (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hβ : |β| ≤ 1) (ω : UnitSphere 3) :
    rteSource3D κ a β (planckFun h c k ν T₁) (meanIntensity3D I₁) (fluxVector3D I₁) ω <
      rteSource3D κ a β (planckFun h c k ν T₂) (meanIntensity3D I₂) (fluxVector3D I₂) ω := by
  simp only [rteSource3D_apply]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (planckFun_strictMono_temp hh hc hk hν hT₁ hT)
      (mul_pos hκ (sub_pos.mpr ha₁)))
    (mul_le_mul_of_nonneg_left (scatteringOperator_mono hI₁ hI₂ hI_le hβ ω) (mul_nonneg hκ.le ha₀))

private theorem setIntegral_Ioi_pos_of_Ioo {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0))
    (hg_nn : ∀ ν ∈ Ioi (0 : ℝ), 0 ≤ g ν) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hg_pos : ∀ ν ∈ Ioo r₁ r₂, 0 < g ν) : 0 < ∫ ν in Ioi (0 : ℝ), g ν := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hg_nn)) hg_int).mpr ?_
  refine lt_of_lt_of_le ?_ (measure_mono (fun ν hν ↦
    ⟨(hg_pos ν hν).ne', lt_of_le_of_lt hr₁ hν.1⟩ : Ioo r₁ r₂ ⊆ Function.support g ∩ Ioi 0))
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)

/-- Weak temperature-update monotonicity from $\Phi(T_i) = \int_0^\infty \kappa_\nu (1 - a_\nu)
J_i(\nu)\,\mathrm{d}\nu$ and $J_1 \le J_2$ on $(0, \infty)$ with a nontrivial absorption band. -/
theorem tempUpdate_mono {h c k T₁ T₂ : ℝ} {κ a J₁ J₂ : ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT₂ : 0 < T₂)
    (hκa_nn : ∀ ν ∈ Ioi (0 : ℝ), 0 ≤ κ ν * (1 - a ν))
    (hB₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₁) (Ioi 0))
    (hB₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₂) (Ioi 0))
    (hJ₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₁ ν) (Ioi 0))
    (hJ₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₂ ν) (Ioi 0))
    (hpos_band : ∃ r₁ r₂, 0 ≤ r₁ ∧ r₁ < r₂ ∧ ∀ ν ∈ Ioo r₁ r₂, 0 < κ ν * (1 - a ν))
    (hEq₁ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₁ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₁ ν)
    (hEq₂ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₂ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₂ ν)
    (hJ_le : ∀ ν ∈ Ioi (0 : ℝ), J₁ ν ≤ J₂ ν) : T₁ ≤ T₂ := by
  by_contra hlt; push Not at hlt
  obtain ⟨r₁, r₂, hr₁, hr, hκa_pos⟩ := hpos_band
  have hΦ_le : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₁ ≤
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₂ := by
    rw [hEq₁, hEq₂]; exact setIntegral_mono_on hJ₁_int hJ₂_int measurableSet_Ioi fun ν hν ↦
      mul_le_mul_of_nonneg_left (hJ_le ν hν) (hκa_nn ν hν)
  have hdiff_pos : 0 < ∫ ν in Ioi (0 : ℝ),
      (κ ν * (1 - a ν) * planckFun h c k ν T₁ - κ ν * (1 - a ν) * planckFun h c k ν T₂) := by
    refine setIntegral_Ioi_pos_of_Ioo (hB₁_int.sub hB₂_int) (fun ν hν ↦ ?_) hr₁ hr fun ν hν ↦ ?_
    · rw [← mul_sub]; exact mul_nonneg (hκa_nn ν hν)
        (sub_nonneg.mpr (planckFun_mono_temp hh hc hk hν hT₂ hlt.le))
    · rw [← mul_sub]; exact mul_pos (hκa_pos ν hν)
        (sub_pos.mpr (planckFun_strictMono_temp hh hc hk (lt_of_le_of_lt hr₁ hν.1) hT₂ hlt))
  rw [integral_sub hB₁_int hB₂_int] at hdiff_pos; linarith

/-- Strict temperature-update monotonicity when $J_1 < J_2$ and $\kappa(1 - a) > 0$ on a
nonempty open subinterval $(r_1, r_2) \subseteq (0, \infty)$. -/
theorem tempUpdate_strictMono_of_Ioo {h c k T₁ T₂ r₁ r₂ : ℝ} {κ a J₁ J₂ : ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT₂ : 0 < T₂)
    (hκa_nn : ∀ ν ∈ Ioi (0 : ℝ), 0 ≤ κ ν * (1 - a ν))
    (hB₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₁) (Ioi 0))
    (hB₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₂) (Ioi 0))
    (hJ₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₁ ν) (Ioi 0))
    (hJ₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₂ ν) (Ioi 0))
    (hEq₁ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₁ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₁ ν)
    (hEq₂ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₂ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₂ ν)
    (hJ_le : ∀ ν ∈ Ioi (0 : ℝ), J₁ ν ≤ J₂ ν) (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    (hκa_pos : ∀ ν ∈ Ioo r₁ r₂, 0 < κ ν * (1 - a ν))
    (hJ_lt : ∀ ν ∈ Ioo r₁ r₂, J₁ ν < J₂ ν) : T₁ < T₂ := by
  have hdiff_pos : 0 < ∫ ν in Ioi (0 : ℝ),
      (κ ν * (1 - a ν) * J₂ ν - κ ν * (1 - a ν) * J₁ ν) := by
    refine setIntegral_Ioi_pos_of_Ioo (hJ₂_int.sub hJ₁_int) (fun ν hν ↦ ?_) hr₁ hr fun ν hν ↦ ?_
    · rw [← mul_sub]; exact mul_nonneg (hκa_nn ν hν) (sub_nonneg.mpr (hJ_le ν hν))
    · rw [← mul_sub]; exact mul_pos (hκa_pos ν hν) (sub_pos.mpr (hJ_lt ν hν))
  rw [integral_sub hJ₂_int hJ₁_int, ← hEq₂, ← hEq₁] at hdiff_pos
  by_contra hle; push Not at hle
  have hΦ_le : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₂ ≤
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₁ :=
    setIntegral_mono_on hB₂_int hB₁_int measurableSet_Ioi fun ν hν ↦
      mul_le_mul_of_nonneg_left (planckFun_mono_temp hh hc hk hν hT₂ hle) (hκa_nn ν hν)
  linarith

/-- Strict temperature-update monotonicity when $J_1, J_2$ are continuous on $(0, \infty)$ with
`StrictPointwiseLt` on $(0, \infty)$ and $\kappa(1 - a) > 0$ on $(0, \infty)$. -/
theorem tempUpdate_strictMono_of_strictPointwiseLt {h c k T₁ T₂ : ℝ} {κ a J₁ J₂ : ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT₂ : 0 < T₂)
    (hκa_pos : ∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν * (1 - a ν))
    (hJ₁_cont : ContinuousOn J₁ (Ioi 0)) (hJ₂_cont : ContinuousOn J₂ (Ioi 0))
    (hJ_lt : StrictPointwiseLt (fun ν : Ioi (0 : ℝ) ↦ J₁ ν) (fun ν : Ioi (0 : ℝ) ↦ J₂ ν))
    (hB₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₁) (Ioi 0))
    (hB₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν T₂) (Ioi 0))
    (hJ₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₁ ν) (Ioi 0))
    (hJ₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₂ ν) (Ioi 0))
    (hEq₁ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₁ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₁ ν)
    (hEq₂ : ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν T₂ =
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * J₂ ν) : T₁ < T₂ := by
  obtain ⟨⟨ν₀, hν₀⟩, hν₀_lt⟩ := hJ_lt.exists_lt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (((hJ₂_cont.sub hJ₁_cont).continuousAt (isOpen_Ioi.mem_nhds hν₀)).eventually
      (lt_mem_nhds (sub_pos.mpr hν₀_lt)))
  let η : ℝ := min (δ / 2) (ν₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hν₀)
  have hr₁ : 0 ≤ ν₀ - η := by have := min_le_right (δ / 2) (ν₀ / 2); linarith
  refine tempUpdate_strictMono_of_Ioo hh hc hk hT₂ (fun ν hν ↦ (hκa_pos ν hν).le)
    hB₁_int hB₂_int hJ₁_int hJ₂_int hEq₁ hEq₂ (fun ν hν ↦ hJ_lt.le ⟨ν, hν⟩)
    hr₁ (by linarith) (fun ν hν ↦ hκa_pos ν (lt_of_le_of_lt hr₁ hν.1)) fun ν hν ↦ ?_
  have hη_le : η ≤ δ / 2 := min_le_left _ _
  refine sub_pos.mp (hδ ?_)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hν.1], by linarith [hν.2]⟩

/-- Non-vacuity witness showing that all hypotheses of `tempUpdate_mono` and
`tempUpdate_strictMono_of_strictPointwiseLt` are jointly inhabited by the Planck spectrum. -/
theorem tempUpdate_planck_witness :
    ∃ (κ a J₁ J₂ : ℝ → ℝ) (T₁ T₂ : ℝ),
      0 < T₁ ∧ T₁ < T₂ ∧ (∀ ν ∈ Ioi (0 : ℝ), 0 < κ ν * (1 - a ν)) ∧
      ContinuousOn J₁ (Ioi 0) ∧ ContinuousOn J₂ (Ioi 0) ∧
      StrictPointwiseLt (fun ν : Ioi (0 : ℝ) ↦ J₁ ν) (fun ν : Ioi (0 : ℝ) ↦ J₂ ν) ∧
      IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun 1 1 1 ν T₁) (Ioi 0) ∧
      IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun 1 1 1 ν T₂) (Ioi 0) ∧
      IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₁ ν) (Ioi 0) ∧
      IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * J₂ ν) (Ioi 0) := by
  let κ : ℝ → ℝ := fun _ ↦ 1
  let a : ℝ → ℝ := fun _ ↦ 1 / 2
  let J₁ : ℝ → ℝ := fun ν ↦ planckFun 1 1 1 ν 1
  let J₂ : ℝ → ℝ := fun ν ↦ planckFun 1 1 1 ν 2
  have hcont : ∀ T : ℝ, 0 < T → ContinuousOn (fun ν ↦ planckFun 1 1 1 ν T) (Ioi 0) := by
    intro T hT ν hν; simp_rw [planckFun_def]
    refine (ContinuousAt.div (by fun_prop) (ContinuousAt.mul continuousAt_const
      ((Real.continuous_exp.continuousAt.comp (by fun_prop)).sub continuousAt_const)) ?_)
      |>.continuousWithinAt
    have hν0 : 0 < ν := mem_Ioi.mp hν
    exact mul_ne_zero (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hint : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun 1 1 1 ν T) (Ioi 0) := fun T hT ↦
    (integrableOn_Ioi_planckFun one_pos one_pos one_pos hT).const_mul (1 * (1 - 1 / 2))
  refine ⟨κ, a, J₁, J₂, 1, 2, one_pos, one_lt_two, fun _ _ ↦ by norm_num [κ, a],
    hcont 1 one_pos, hcont 2 two_pos, ?_, hint 1 one_pos, hint 2 two_pos,
    hint 1 one_pos, hint 2 two_pos⟩
  refine ⟨fun ⟨ν, hν⟩ ↦ (planckFun_strictMono_temp one_pos one_pos one_pos hν one_pos
    one_lt_two).le, fun heq ↦ ?_⟩
  exact (planckFun_strictMono_temp one_pos one_pos one_pos one_pos one_pos one_lt_two).ne
    (congrFun heq ⟨1, one_pos⟩)

end Papers.arxiv_2306_05833
