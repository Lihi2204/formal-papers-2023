module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark,
   "Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies",
   arXiv:2301.02957 (v1), https://arxiv.org/abs/2301.02957v1, DOI:
   https://doi.org/10.1080/03091929.2023.2169283. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02957.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Anticyclonic Vortices with Finite Escape Times

Formalization of Section 3.2 of Liu and Clark,
*Semi-Analytical Solutions of Shallow Water Waves with Idealised Bottom Topographies*,
analyzing anticyclonic vortex flows over flat bottom topography (`D = 0`) that exhibit finite
escape times.

## Main declarations

- `condIVInitial`, `condVInitial`, `condVIInitial`, `condVIIInitial`,
  `anticyclonic_initial_vorticity`: initial conditions IV–VII
  (–) and their anticyclonic initial vorticity.
- `condIVExactU`, `condIVExactV`, `condIVExactH` through `condVIIExactU`, `condVIIExactV`,
  `condVIIExactH`: closed-form exact velocity and free-surface height solutions.
- `adm_partial_derivative_coeff_tan_u`, `adm_partial_derivative_coeff_tan_v`: invariance of
  linear/constant spatial structure across all Adomian decomposition orders `n ≥ 1` (Lemmas 3.5
  and 3.6, ,
  ).
- `swe_iff_reduced_ode_tan_u`, `swe_iff_reduced_ode_tan_v`, `adm_order_n_tan_u`,
  `adm_order_n_tan_v`: reduction of the two-dimensional shallow water PDE system to four-variable
  time-dependent ODE systems (Theorems 3.7 and 3.8, ,
  ).
- `anticyclonic_vor_a_i`, `anticyclonic_vor_a_ii`, `anticyclonic_vor_b_i`,
  `anticyclonic_vor_b_ii`: verification that the closed-form tangent/secant vortex solutions
  satisfy the governing shallow water equations on `{t | cos (f_bar * t) ≠ 0}` and on
  `[0, π / (2 * |f_bar|))`, the initial conditions IV–VII, and the reduced ODE systems
  (Theorems 3.9 and 3.10, , ).
- `condIV_unique_of_ode`, `condV_unique_of_ode`, `condVI_unique_of_ode`,
  `condVII_unique_of_ode`: uniqueness of solutions to the reduced ODE systems
  and  on `[0, π / (2 * |f_bar|))` under initial conditions IV–VII.

## Source correspondence

- Initial conditions `(27)`–`(30)` (–),
  Lemmas 3.5–3.6, Theorems 3.7–3.8, and Theorems 3.9–3.10 in Section 3.2 of
  `arXiv:2301.02957v1` (`GAFD-2022-0015-main.tex`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_02957

/-! ### Initial Conditions IV–VII and Closed-Form Exact Solutions -/

/-- Condition IV initial data `u₀(x, y) = f_bar * y`, `v₀(x, y) = 0`, `h₀(x, y) = h₀`. -/
def condIVInitial (f_bar h₀ : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ y ↦ f_bar * y, fun _ _ ↦ 0, fun _ _ ↦ h₀)

/-- Condition V initial data `u₀(x, y) = f_bar * y`, `v₀(x, y) = -f_bar * x + f_bar * y`,
`h₀(x, y) = h₀`. -/
def condVInitial (f_bar h₀ : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ y ↦ f_bar * y, fun x y ↦ -f_bar * x + f_bar * y, fun _ _ ↦ h₀)

/-- Condition VI initial data `u₀(x, y) = 0`, `v₀(x, y) = -f_bar * x`, `h₀(x, y) = h₀`. -/
def condVIInitial (f_bar h₀ : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun _ _ ↦ 0, fun x _ ↦ -f_bar * x, fun _ _ ↦ h₀)

/-- Condition VII initial data `u₀(x, y) = f_bar * x + f_bar * y`, `v₀(x, y) = -f_bar * x`,
`h₀(x, y) = h₀`. -/
def condVIIInitial (f_bar h₀ : ℝ) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  (fun x y ↦ f_bar * x + f_bar * y, fun x _ ↦ -f_bar * x, fun _ _ ↦ h₀)

lemma condIVInitial_def :
    condIVInitial = fun f_bar h₀ ↦ (fun _ y ↦ f_bar * y, fun _ _ ↦ 0, fun _ _ ↦ h₀) := by
  unfold condIVInitial; rfl
lemma condVInitial_def :
    condVInitial = fun f_bar h₀ ↦
      (fun _ y ↦ f_bar * y, fun x y ↦ -f_bar * x + f_bar * y, fun _ _ ↦ h₀) := by
  unfold condVInitial; rfl
lemma condVIInitial_def :
    condVIInitial = fun f_bar h₀ ↦ (fun _ _ ↦ 0, fun x _ ↦ -f_bar * x, fun _ _ ↦ h₀) := by
  unfold condVIInitial; rfl
lemma condVIIInitial_def :
    condVIIInitial = fun f_bar h₀ ↦
      (fun x y ↦ f_bar * x + f_bar * y, fun x _ ↦ -f_bar * x, fun _ _ ↦ h₀) := by
  unfold condVIIInitial; rfl

@[simp] lemma condIVInitial_apply (f_bar h₀ x y : ℝ) :
    (condIVInitial f_bar h₀).1 x y = f_bar * y ∧
    (condIVInitial f_bar h₀).2.1 x y = 0 ∧ (condIVInitial f_bar h₀).2.2 x y = h₀ := by
  simp [condIVInitial_def]
@[simp] lemma condVInitial_apply (f_bar h₀ x y : ℝ) :
    (condVInitial f_bar h₀).1 x y = f_bar * y ∧
    (condVInitial f_bar h₀).2.1 x y = -f_bar * x + f_bar * y ∧
    (condVInitial f_bar h₀).2.2 x y = h₀ := by simp [condVInitial_def]
@[simp] lemma condVIInitial_apply (f_bar h₀ x y : ℝ) :
    (condVIInitial f_bar h₀).1 x y = 0 ∧
    (condVIInitial f_bar h₀).2.1 x y = -f_bar * x ∧ (condVIInitial f_bar h₀).2.2 x y = h₀ := by
  simp [condVIInitial_def]
@[simp] lemma condVIIInitial_apply (f_bar h₀ x y : ℝ) :
    (condVIIInitial f_bar h₀).1 x y = f_bar * x + f_bar * y ∧
    (condVIIInitial f_bar h₀).2.1 x y = -f_bar * x ∧ (condVIIInitial f_bar h₀).2.2 x y = h₀ := by
  simp [condVIIInitial_def]

/-- Initial relative vorticity `∂_x v₀ - ∂_y u₀` for Conditions IV–VII
(–): `-f_bar` for Conditions IV and VI, and
`-2 * f_bar` for Conditions V and VII. -/
lemma anticyclonic_initial_vorticity (f_bar h₀ x y : ℝ) :
    (partialX (condIVInitial f_bar h₀).2.1 x y -
      partialY (condIVInitial f_bar h₀).1 x y = -f_bar) ∧
    (partialX (condVInitial f_bar h₀).2.1 x y -
      partialY (condVInitial f_bar h₀).1 x y = -2 * f_bar) ∧
    (partialX (condVIInitial f_bar h₀).2.1 x y -
      partialY (condVIInitial f_bar h₀).1 x y = -f_bar) ∧
    (partialX (condVIIInitial f_bar h₀).2.1 x y -
      partialY (condVIIInitial f_bar h₀).1 x y = -2 * f_bar) := by
  have huIV : (condIVInitial f_bar h₀).1 = fun x' y' ↦ 0 + 0 * x' + f_bar * y' := by
    ext x' y'; simp [condIVInitial_def]
  have huV : (condVInitial f_bar h₀).1 = fun x' y' ↦ 0 + 0 * x' + f_bar * y' := by
    ext x' y'; simp [condVInitial_def]
  have hvV : (condVInitial f_bar h₀).2.1 = fun x' y' ↦ 0 + (-f_bar) * x' + f_bar * y' := by
    ext x' y'; simp [condVInitial_def]
  have hvVI : (condVIInitial f_bar h₀).2.1 = fun x' y' ↦ 0 + (-f_bar) * x' + 0 * y' := by
    ext x' y'; simp [condVIInitial_def]
  have huVII : (condVIIInitial f_bar h₀).1 = fun x' y' ↦ 0 + f_bar * x' + f_bar * y' := by
    ext x' y'; simp [condVIIInitial_def]
  have hvVII : (condVIIInitial f_bar h₀).2.1 = fun x' y' ↦ 0 + (-f_bar) * x' + 0 * y' := by
    ext x' y'; simp [condVIIInitial_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [huIV]; simp only [condIVInitial_def]; rw [partialX_const, partialY_affine]; ring
  · rw [hvV, huV, partialX_affine, partialY_affine]; ring
  · rw [hvVI]; simp only [condVIInitial_def]; rw [partialX_affine, partialY_const]; ring
  · rw [hvVII, huVII, partialX_affine, partialY_affine]; ring

/-- Exact zonal velocity `u(x, y, t) = f_bar * y` for Condition IV. -/
def condIVExactU (f_bar _x y _t : ℝ) : ℝ := f_bar * y

/-- Exact meridional velocity `v(x, y, t) = -f_bar * y * tan(f_bar * t)` for Condition IV. -/
noncomputable def condIVExactV (f_bar _x y t : ℝ) : ℝ := -f_bar * y * Real.tan (f_bar * t)

/-- Exact free surface height `h(x, y, t) = h₀ * sec(f_bar * t)` for Condition IV. -/
noncomputable def condIVExactH (f_bar h₀ _x _y t : ℝ) : ℝ := h₀ * sec (f_bar * t)

/-- Exact zonal velocity `u(x, y, t) = f_bar * y` for Condition V. -/
def condVExactU (f_bar _x y _t : ℝ) : ℝ := f_bar * y

/-- Exact meridional velocity `v(x, y, t)` for Condition V. -/
noncomputable def condVExactV (f_bar x y t : ℝ) : ℝ :=
  f_bar * y * sec (f_bar * t) - f_bar * y * Real.tan (f_bar * t) +
    x * (-deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t)

/-- Exact free surface height `h(x, y, t)` for Condition V. -/
noncomputable def condVExactH (f_bar h₀ _x _y t : ℝ) : ℝ :=
  (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)

/-- Exact zonal velocity `u(x, y, t) = -f_bar * x * tan(f_bar * t)` for Condition VI. -/
noncomputable def condVIExactU (f_bar x _y t : ℝ) : ℝ := -f_bar * x * Real.tan (f_bar * t)

/-- Exact meridional velocity `v(x, y, t) = -f_bar * x` for Condition VI. -/
def condVIExactV (f_bar x _y _t : ℝ) : ℝ := -f_bar * x

/-- Exact free surface height `h(x, y, t) = h₀ * sec(f_bar * t)` for Condition VI. -/
noncomputable def condVIExactH (f_bar h₀ _x _y t : ℝ) : ℝ := h₀ * sec (f_bar * t)

/-- Exact zonal velocity `u(x, y, t)` for Condition VII. -/
noncomputable def condVIIExactU (f_bar x y t : ℝ) : ℝ :=
  f_bar * x * sec (f_bar * t) - f_bar * x * Real.tan (f_bar * t) +
    y * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)

/-- Exact meridional velocity `v(x, y, t) = -f_bar * x` for Condition VII. -/
def condVIIExactV (f_bar x _y _t : ℝ) : ℝ := -f_bar * x

/-- Exact free surface height `h(x, y, t)` for Condition VII. -/
noncomputable def condVIIExactH (f_bar h₀ _x _y t : ℝ) : ℝ :=
  (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)

lemma condIVExactU_def :
    condIVExactU = fun f_bar _x y _t ↦ f_bar * y := by unfold condIVExactU; rfl
lemma condIVExactV_def :
    condIVExactV = fun f_bar _x y t ↦ -f_bar * y * Real.tan (f_bar * t) := by
  unfold condIVExactV; rfl
lemma condIVExactH_def :
    condIVExactH = fun f_bar h₀ _x _y t ↦ h₀ * sec (f_bar * t) := by unfold condIVExactH; rfl
lemma condVExactU_def :
    condVExactU = fun f_bar _x y _t ↦ f_bar * y := by unfold condVExactU; rfl
lemma condVExactV_def :
    condVExactV = fun f_bar x y t ↦
      f_bar * y * sec (f_bar * t) - f_bar * y * Real.tan (f_bar * t) +
        x * (-deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t) := by
  unfold condVExactV; rfl
lemma condVExactH_def :
    condVExactH = fun f_bar h₀ _x _y t ↦ (h₀ / f_bar) *
      (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  unfold condVExactH; rfl
lemma condVIExactU_def :
    condVIExactU = fun f_bar x _y t ↦ -f_bar * x * Real.tan (f_bar * t) := by
  unfold condVIExactU; rfl
lemma condVIExactV_def :
    condVIExactV = fun f_bar x _y _t ↦ -f_bar * x := by unfold condVIExactV; rfl
lemma condVIExactH_def :
    condVIExactH = fun f_bar h₀ _x _y t ↦ h₀ * sec (f_bar * t) := by unfold condVIExactH; rfl
lemma condVIIExactU_def :
    condVIIExactU = fun f_bar x y t ↦
      f_bar * x * sec (f_bar * t) - f_bar * x * Real.tan (f_bar * t) +
        y * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  unfold condVIIExactU; rfl
lemma condVIIExactV_def :
    condVIIExactV = fun f_bar x _y _t ↦ -f_bar * x := by unfold condVIIExactV; rfl
lemma condVIIExactH_def :
    condVIIExactH = fun f_bar h₀ _x _y t ↦ (h₀ / f_bar) *
      (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  unfold condVIIExactH; rfl

@[simp] lemma condIVExactU_apply (f_bar x y t : ℝ) :
    condIVExactU f_bar x y t = f_bar * y := by simp [condIVExactU_def]
@[simp] lemma condIVExactV_apply (f_bar x y t : ℝ) :
    condIVExactV f_bar x y t = -f_bar * y * Real.tan (f_bar * t) := by simp [condIVExactV_def]
@[simp] lemma condIVExactH_apply (f_bar h₀ x y t : ℝ) :
    condIVExactH f_bar h₀ x y t = h₀ * sec (f_bar * t) := by simp [condIVExactH_def]
@[simp] lemma condVExactU_apply (f_bar x y t : ℝ) :
    condVExactU f_bar x y t = f_bar * y := by simp [condVExactU_def]
@[simp] lemma condVExactV_apply (f_bar x y t : ℝ) :
    condVExactV f_bar x y t =
      f_bar * y * sec (f_bar * t) - f_bar * y * Real.tan (f_bar * t) +
        x * (-deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t) := by
  simp [condVExactV_def]
@[simp] lemma condVExactH_apply (f_bar h₀ x y t : ℝ) :
    condVExactH f_bar h₀ x y t = (h₀ / f_bar) *
      (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  simp [condVExactH_def]
@[simp] lemma condVIExactU_apply (f_bar x y t : ℝ) :
    condVIExactU f_bar x y t = -f_bar * x * Real.tan (f_bar * t) := by simp [condVIExactU_def]
@[simp] lemma condVIExactV_apply (f_bar x y t : ℝ) :
    condVIExactV f_bar x y t = -f_bar * x := by simp [condVIExactV_def]
@[simp] lemma condVIExactH_apply (f_bar h₀ x y t : ℝ) :
    condVIExactH f_bar h₀ x y t = h₀ * sec (f_bar * t) := by simp [condVIExactH_def]
@[simp] lemma condVIIExactU_apply (f_bar x y t : ℝ) :
    condVIIExactU f_bar x y t =
      f_bar * x * sec (f_bar * t) - f_bar * x * Real.tan (f_bar * t) +
        y * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  simp [condVIIExactU_def]
@[simp] lemma condVIIExactV_apply (f_bar x y t : ℝ) :
    condVIIExactV f_bar x y t = -f_bar * x := by simp [condVIIExactV_def]
@[simp] lemma condVIIExactH_apply (f_bar h₀ x y t : ℝ) :
    condVIIExactH f_bar h₀ x y t = (h₀ / f_bar) *
      (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  simp [condVIIExactH_def]

/-! ### Trigonometric Derivatives, Escape-Time Domain, and Adomian Helpers -/

lemma hasDerivAt_tan_mul (f_bar t : ℝ) (hcos : Real.cos (f_bar * t) ≠ 0) :
    HasDerivAt (fun s ↦ Real.tan (f_bar * s)) (f_bar * sec (f_bar * t) ^ 2) t := by
  have h0 : HasDerivAt Real.tan (sec (f_bar * t) ^ 2) (f_bar * t) := by
    convert Real.hasDerivAt_tan hcos using 1; rw [sec_def, inv_pow, one_div]
  have h1 : HasDerivAt (fun s ↦ f_bar * s) f_bar t := by
    simpa using (hasDerivAt_id t).const_mul f_bar
  simpa [Function.comp_def, mul_comm] using h0.comp t h1

lemma hasDerivAt_sec_mul (f_bar t : ℝ) (hcos : Real.cos (f_bar * t) ≠ 0) :
    HasDerivAt (fun s ↦ sec (f_bar * s)) (f_bar * sec (f_bar * t) * Real.tan (f_bar * t)) t := by
  have h1 : HasDerivAt (fun s ↦ f_bar * s) f_bar t := by
    simpa using (hasDerivAt_id t).const_mul f_bar
  simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
    (hasDerivAt_sec hcos).comp t h1

lemma deriv_tan_mul (f_bar t : ℝ) (hcos : Real.cos (f_bar * t) ≠ 0) :
    deriv (fun s ↦ Real.tan (f_bar * s)) t = f_bar * sec (f_bar * t) ^ 2 :=
  (hasDerivAt_tan_mul f_bar t hcos).deriv

lemma deriv_sec_mul (f_bar t : ℝ) (hcos : Real.cos (f_bar * t) ≠ 0) :
    deriv (fun s ↦ sec (f_bar * s)) t = f_bar * sec (f_bar * t) * Real.tan (f_bar * t) :=
  (hasDerivAt_sec_mul f_bar t hcos).deriv

lemma hasDerivAt_deriv_tan_sub_sec (f_bar t : ℝ) (hcos : Real.cos (f_bar * t) ≠ 0) :
    HasDerivAt
      (fun s ↦ deriv (fun r ↦ Real.tan (f_bar * r)) s - deriv (fun r ↦ sec (f_bar * r)) s)
      (f_bar ^ 2 * sec (f_bar * t) *
        (2 * sec (f_bar * t) * Real.tan (f_bar * t) -
          Real.tan (f_bar * t) ^ 2 - sec (f_bar * t) ^ 2)) t := by
  have hT : IsOpen {s : ℝ | Real.cos (f_bar * s) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hbase := (((hasDerivAt_sec_mul f_bar t hcos).fun_pow 2).mul_const f_bar).fun_sub
    (((hasDerivAt_sec_mul f_bar t hcos).fun_mul (hasDerivAt_tan_mul f_bar t hcos)).mul_const
      f_bar)
  have hev : (fun s ↦ deriv (fun r ↦ Real.tan (f_bar * r)) s - deriv (fun r ↦ sec (f_bar * r)) s)
      =ᶠ[nhds t]
      fun s ↦ (sec (f_bar * s) ^ 2) * f_bar - (sec (f_bar * s) * Real.tan (f_bar * s)) * f_bar := by
    filter_upwards [hT.mem_nhds hcos] with s hs
    rw [deriv_tan_mul f_bar s hs, deriv_sec_mul f_bar s hs]; ring
  convert hbase.congr_of_eventuallyEq hev using 1; simp; ring

lemma ico_half_pi_div_abs_subset_cos_ne_zero {f_bar : ℝ} (hf : f_bar ≠ 0) :
    Set.Ico 0 (Real.pi / (2 * |f_bar|)) ⊆ {t : ℝ | Real.cos (f_bar * t) ≠ 0} := by
  intro t ht
  have habs : 0 < |f_bar| := abs_pos.mpr hf
  have h1 : |f_bar * t| < Real.pi / 2 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    linarith [(lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * |f_bar|)).mp ht.2]
  exact ne_of_gt (Real.cos_pos_of_mem_Ioo (abs_lt.mp h1))

lemma isSWESolutionOn_mono {T₁ T₂ : Set ℝ} (hsub : T₁ ⊆ T₂)
    {F f_bar : ℝ} {D : ℝ → ℝ → ℝ} {u v h : ℝ → ℝ → ℝ → ℝ}
    (hsol : IsSWESolutionOn T₂ F f_bar D u v h) :
    IsSWESolutionOn T₁ F f_bar D u v h :=
  (isSWESolutionOn_iff T₁ F f_bar D u v h).mpr fun x y t ht ↦
    (isSWESolutionOn_iff T₂ F f_bar D u v h).mp hsol x y t (hsub ht)

private lemma sum_affine_mul {ι : Type*} (s : Finset ι) (a b c d : ι → ℝ) (x y : ℝ) :
    (∑ j ∈ s, (a j + b j * x + c j * y) * d j) =
      (∑ j ∈ s, a j * d j) + (∑ j ∈ s, b j * d j) * x + (∑ j ∈ s, c j * d j) * y := by
  have h1 : (∑ j ∈ s, (a j + b j * x + c j * y) * d j) =
      (∑ j ∈ s, (a j * d j + b j * d j * x)) + ∑ j ∈ s, c j * d j * y := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

private lemma adomianPoly_eq_zero_term {u v : ℕ → ℝ} (n : ℕ) (hu : ∀ j ≥ 1, j ≤ n → u j = 0) :
    adomianPoly u v n = u 0 * v n := by
  rw [adomianPoly_def, Finset.sum_eq_single 0]
  · simp
  · intro j hj _; rw [hu j (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma adomianPoly_eq_last_term {u v : ℕ → ℝ} (n : ℕ) (hv : ∀ j ≥ 1, j ≤ n → v j = 0) :
    adomianPoly u v n = u n * v 0 := by
  rw [adomianPoly_def, Finset.sum_eq_single n]
  · simp
  · intro j hj _; have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hv (n - j) (by omega) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma second_partials_zero_of_affine {f : ℝ → ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x y : ℝ, f x y = a + b * x + c * y) (x y : ℝ) :
    partialX2 f x y = 0 ∧ partialY2 f x y = 0 ∧ partialXY f x y = 0 := by
  have h1 : f = fun x' y' ↦ a + b * x' + c * y' := funext fun x' ↦ funext (hf x')
  have hpx : partialX (fun x' y' ↦ a + b * x' + c * y') = fun _ _ ↦ b := by
    ext x' y'; exact partialX_affine a b c x' y'
  have hpy : partialY (fun x' y' ↦ a + b * x' + c * y') = fun _ _ ↦ c := by
    ext x' y'; exact partialY_affine a b c x' y'
  rw [h1]
  exact ⟨by rw [partialX2_apply, hpx]; exact partialX_const _ x y,
    by rw [partialY2_apply, hpy]; exact partialY_const _ x y,
    by rw [partialXY_apply, hpy]; exact partialX_const _ x y⟩

private lemma first_partials_zero_of_const {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ∀ x y : ℝ, f x y = c) (x y : ℝ) :
    partialX f x y = 0 ∧ partialY f x y = 0 := by
  have heq : f = fun _ _ ↦ c := funext fun x' ↦ funext (hf x')
  rw [heq]; exact ⟨partialX_const _ x y, partialY_const _ x y⟩

/-! ### Spatial Structure of ADM Iterates and Lemmas 3.5–3.6 -/

private lemma adomianPoly_swap (op₁ op₂ : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (hop : ∀ f x y, op₁ (fun x' y' ↦ f y' x') x y = op₂ f y x)
    (A B C D : ℕ → ℝ → ℝ → ℝ → ℝ) (m : ℕ) (x y τ : ℝ)
    (h1 : ∀ j ≤ m, A j x y τ = C j y x τ)
    (h2 : ∀ j ≤ m, (fun x' y' ↦ B j x' y' τ) = fun x' y' ↦ D j y' x' τ) :
    adomianPoly (fun j ↦ A j x y τ) (fun j ↦ op₁ (fun x' y' ↦ B j x' y' τ) x y) m =
    adomianPoly (fun j ↦ C j y x τ) (fun j ↦ op₂ (fun x' y' ↦ D j x' y' τ) y x) m := by
  rw [adomianPoly_def, adomianPoly_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [h1 j hj', h2 (m - j) (by omega), hop]

lemma adm_swap_symm (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ) (n : ℕ) :
    (∀ x y t : ℝ,
      admU F (-f_bar) (fun _ _ ↦ 0) (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x')
        (fun x' y' ↦ h₀ y' x') n x y t = admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n y x t) ∧
    (∀ x y t : ℝ,
      admV F (-f_bar) (fun _ _ ↦ 0) (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x')
        (fun x' y' ↦ h₀ y' x') n x y t = admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n y x t) ∧
    (∀ x y t : ℝ,
      admH F (-f_bar) (fun _ _ ↦ 0) (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x')
        (fun x' y' ↦ h₀ y' x') n x y t = admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n y x t) := by
  let uS := admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀
  let vS := admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀
  let hS := admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀
  let uS' := admU F (-f_bar) (fun _ _ ↦ 0)
    (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x')
  let vS' := admV F (-f_bar) (fun _ _ ↦ 0)
    (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x')
  let hS' := admH F (-f_bar) (fun _ _ ↦ 0)
    (fun x' y' ↦ v₀ y' x') (fun x' y' ↦ u₀ y' x') (fun x' y' ↦ h₀ y' x')
  change (∀ x y t : ℝ, uS' n x y t = vS n y x t) ∧ (∀ x y t : ℝ, vS' n x y t = uS n y x t) ∧
    (∀ x y t : ℝ, hS' n x y t = hS n y x t)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simp [uS, vS, hS, uS', vS', hS', admU_zero, admV_zero, admH_zero]
    · have hu_s : ∀ j ≤ m, ∀ τ, (fun x' y' ↦ uS' j x' y' τ) = fun x' y' ↦ vS j y' x' τ :=
        fun j hj τ ↦ by ext x' y'; exact (ih j (by omega)).1 x' y' τ
      have hv_s : ∀ j ≤ m, ∀ τ, (fun x' y' ↦ vS' j x' y' τ) = fun x' y' ↦ uS j y' x' τ :=
        fun j hj τ ↦ by ext x' y'; exact (ih j (by omega)).2.1 x' y' τ
      have hh_s : ∀ j ≤ m, ∀ τ, (fun x' y' ↦ hS' j x' y' τ) = fun x' y' ↦ hS j y' x' τ :=
        fun j hj τ ↦ by ext x' y'; exact (ih j (by omega)).2.2 x' y' τ
      have px_sw : ∀ (f : ℝ → ℝ → ℝ) x y, partialX (fun x' y' ↦ f y' x') x y = partialY f y x :=
        fun _ _ _ ↦ by rw [partialX_def, partialY_def]
      have py_sw : ∀ (f : ℝ → ℝ → ℝ) x y, partialY (fun x' y' ↦ f y' x') x y = partialX f y x :=
        fun _ _ _ ↦ by rw [partialY_def, partialX_def]
      refine ⟨fun x y t ↦ ?_, fun x y t ↦ ?_, fun x y t ↦ ?_⟩
      · dsimp only [uS', vS]; rw [admU_succ, admV_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have h1 := adomianPoly_swap partialX partialY px_sw uS' uS' vS vS m x y τ
          (fun j hj ↦ (ih j (by omega)).1 x y τ) (fun j hj ↦ hu_s j hj τ)
        have h2 := adomianPoly_swap partialY partialX py_sw vS' uS' uS vS m x y τ
          (fun j hj ↦ (ih j (by omega)).2.1 x y τ) (fun j hj ↦ hu_s j hj τ)
        have h3 := (ih m (by omega)).2.1 x y τ; have h4 := hh_s m le_rfl τ
        dsimp only [uS', vS', hS', uS, vS, hS] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, px_sw]; ring
      · dsimp only [vS', uS]; rw [admV_succ, admU_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have h1 := adomianPoly_swap partialX partialY px_sw uS' vS' vS uS m x y τ
          (fun j hj ↦ (ih j (by omega)).1 x y τ) (fun j hj ↦ hv_s j hj τ)
        have h2 := adomianPoly_swap partialY partialX py_sw vS' vS' uS uS m x y τ
          (fun j hj ↦ (ih j (by omega)).2.1 x y τ) (fun j hj ↦ hv_s j hj τ)
        have h3 := (ih m (by omega)).1 x y τ; have h4 := hh_s m le_rfl τ
        dsimp only [uS', vS', hS', uS, vS, hS] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, py_sw]; ring
      · dsimp only [hS', hS]; rw [admH_succ, admH_succ]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have ha1 : (fun x' y' ↦ adomianPoly (fun j ↦ uS' j x' y' τ) (fun j ↦ hS' j x' y' τ) m) =
            fun x' y' ↦ adomianPoly (fun j ↦ vS j y' x' τ) (fun j ↦ hS j y' x' τ) m := by
          ext x' y'; exact adomianPoly_swap (fun f a b ↦ f a b) (fun f a b ↦ f a b)
            (fun _ _ _ ↦ rfl) uS' hS' vS hS m x' y' τ (fun j hj ↦ (ih j (by omega)).1 x' y' τ)
            fun j hj ↦ hh_s j hj τ
        have ha2 : (fun x' y' ↦ adomianPoly (fun j ↦ vS' j x' y' τ) (fun j ↦ hS' j x' y' τ) m) =
            fun x' y' ↦ adomianPoly (fun j ↦ uS j y' x' τ) (fun j ↦ hS j y' x' τ) m := by
          ext x' y'; exact adomianPoly_swap (fun f a b ↦ f a b) (fun f a b ↦ f a b)
            (fun _ _ _ ↦ rfl) vS' hS' uS hS m x' y' τ (fun j hj ↦ (ih j (by omega)).2.1 x' y' τ)
            fun j hj ↦ hh_s j hj τ
        dsimp only [uS', vS', hS', uS, vS, hS] at ha1 ha2 ⊢
        simp only [mul_zero, partialX_const, partialY_const]
        rw [ha1, ha2, px_sw (fun x' y' ↦ adomianPoly (fun j ↦ vS j x' y' τ)
          (fun j ↦ hS j x' y' τ) m), py_sw (fun x' y' ↦ adomianPoly (fun j ↦ uS j x' y' τ)
          (fun j ↦ hS j x' y' τ) m)]; ring

lemma adm_tan_u_structure {F f_bar a₀ ax ay c₀ : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    (hu₀ : ∀ x y : ℝ, u₀ x y = f_bar * y)
    (hv₀ : ∀ x y : ℝ, v₀ x y = a₀ + ax * x + ay * y)
    (hh₀ : ∀ x y : ℝ, h₀ x y = c₀) (m : ℕ) :
    ∀ j ≤ m,
      (1 ≤ j → ∀ x y t : ℝ, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = 0) ∧
      (∃ α β γ : ℝ → ℝ, Continuous α ∧ Continuous β ∧ Continuous γ ∧
        ∀ x y t : ℝ, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = α t + β t * x + γ t * y) ∧
      (∃ δ : ℝ → ℝ, Continuous δ ∧
        ∀ x y t : ℝ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = δ t) := by
  induction m with
  | zero =>
    intro j hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨fun h1 ↦ by omega,
      ⟨fun _ ↦ a₀, fun _ ↦ ax, fun _ ↦ ay, continuous_const, continuous_const, continuous_const,
        fun x y t ↦ by simp [admV_zero, hv₀]⟩,
      ⟨fun _ ↦ c₀, continuous_const, fun x y t ↦ by simp [admH_zero, hh₀]⟩⟩
  | succ m ih =>
    intro j hj; rcases Nat.of_le_succ hj with hjm | rfl
    · exact ih j hjm
    have hu_eq : ∀ j (hj : j ≤ m), 1 ≤ j → ∀ x y t : ℝ,
        admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x y t = 0 := fun j hj h1 ↦ (ih j hj).1 h1
    choose α β γ hαc hβc hγc hv_eq using fun j (hj : j ≤ m) ↦ (ih j hj).2.1
    choose δ hδc hh_eq using fun j (hj : j ≤ m) ↦ (ih j hj).2.2
    have hu0_fn : ∀ τ, (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ 0 x' y' τ) =
        fun x' y' ↦ 0 + 0 * x' + f_bar * y' := fun _ ↦ by ext x' y'; simp [admU_zero, hu₀]
    have huS_fn : ∀ k (hk : k + 1 ≤ m) τ,
        (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (k + 1) x' y' τ) = fun _ _ ↦ 0 :=
      fun k hk τ ↦ by ext x' y'; exact hu_eq (k + 1) hk (by omega) x' y' τ
    have hv_fn : ∀ j (hj : j ≤ m) τ,
        (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) =
          fun x' y' ↦ α j hj τ + β j hj τ * x' + γ j hj τ * y' :=
      fun j hj τ ↦ by ext x' y'; exact hv_eq j hj x' y' τ
    have hpu_x : ∀ j (_ : j ≤ m) (x y τ : ℝ),
        partialX (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y = 0 := by
      intro j hj x y τ; rcases j with _ | k
      · rw [hu0_fn τ]; exact partialX_affine 0 0 f_bar x y
      · rw [huS_fn k hj τ]; exact partialX_const 0 x y
    have hpu_y : ∀ j (_ : j ≤ m) (x y τ : ℝ),
        partialY (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ j x' y' τ) x y =
          if j = 0 then f_bar else 0 := by
      intro j hj x y τ; rcases j with _ | k
      · rw [hu0_fn τ]; exact partialY_affine 0 0 f_bar x y
      · rw [huS_fn k hj τ]; exact partialY_const 0 x y
    have hph : ∀ x y τ : ℝ,
        (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x' y' τ) = fun _ _ ↦ δ m le_rfl τ :=
      fun _ _ τ ↦ by ext x' y'; exact hh_eq m le_rfl x' y' τ
    let idx := (Finset.range (m + 1)).attach
    have hidx (k : {x // x ∈ Finset.range (m + 1)}) : k.1 ≤ m :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2)
    refine ⟨?_, ?_, ?_⟩
    · intro _ x y t; rw [admU_succ]
      refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [adomianPoly_def, Finset.sum_eq_zero (fun k hk ↦ by
          have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [hpu_x (m - k) (by omega) x y τ, mul_zero]),
        adomianPoly_eq_last_term (v := fun k ↦ partialY
          (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ) x y) m
          (fun k hk1 hkm ↦ by rw [hpu_y k hkm x y τ, ite_eq_right_iff.mpr fun h ↦ by omega]),
        hpu_y 0 (Nat.zero_le m) x y τ, hph x y τ, partialX_const]; simp; ring
    · let B₀ : ℝ → ℝ := fun τ ↦
        -(∑ k ∈ idx, α k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ)
      let Bx : ℝ → ℝ := fun τ ↦
        -(∑ k ∈ idx, β k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ)
      let By : ℝ → ℝ := fun τ ↦
        -(∑ k ∈ idx, γ k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ) -
          f_bar * β m le_rfl τ - if m = 0 then f_bar ^ 2 else 0
      have hB₀c : Continuous B₀ := by dsimp only [B₀]; fun_prop
      have hBxc : Continuous Bx := by dsimp only [Bx]; fun_prop
      have hByc : Continuous By := by dsimp only [By]; fun_prop
      refine ⟨fun t ↦ ∫ τ in (0 : ℝ)..t, B₀ τ, fun t ↦ ∫ τ in (0 : ℝ)..t, Bx τ,
        fun t ↦ ∫ τ in (0 : ℝ)..t, By τ,
        intervalIntegral.continuous_primitive (fun a b ↦ hB₀c.intervalIntegrable a b) 0,
        intervalIntegral.continuous_primitive (fun a b ↦ hBxc.intervalIntegrable a b) 0,
        intervalIntegral.continuous_primitive (fun a b ↦ hByc.intervalIntegrable a b) 0,
        fun x y t ↦ ?_⟩
      rw [← intervalIntegral_affine_xy hB₀c hBxc hByc x y t, admV_succ]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hterm : adomianPoly (fun k ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y τ)
          (fun k ↦ partialY (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ) x y) m =
          (∑ k ∈ idx, α k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ) +
            (∑ k ∈ idx, β k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ) * x +
            (∑ k ∈ idx, γ k.1 (hidx k) τ * γ (m - k.1) (Nat.sub_le m k.1) τ) * y := by
        dsimp only [idx]; rw [adomianPoly_def, ← Finset.sum_attach]
        have hc : (∑ k ∈ (Finset.range (m + 1)).attach,
            admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k.1 x y τ *
              partialY (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - k.1) x' y' τ)
                x y) =
            ∑ k ∈ (Finset.range (m + 1)).attach,
              (α k.1 (hidx k) τ + β k.1 (hidx k) τ * x + γ k.1 (hidx k) τ * y) *
                γ (m - k.1) (Nat.sub_le m k.1) τ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hv_eq k.1 (hidx k) x y τ, hv_fn (m - k.1) (Nat.sub_le m k.1) τ, partialY_affine]
        rw [hc]; exact sum_affine_mul _ _ _ _ _ x y
      have hum : f_bar * admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ m x y τ =
          (if m = 0 then f_bar ^ 2 else 0) * y := by
        rcases m with _ | k
        · simp [admU_zero, hu₀]; ring
        · rw [hu_eq (k + 1) le_rfl (by omega) x y τ]; simp
      rw [adomianPoly_eq_zero_term (u := fun k ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x y τ) m
          (fun k hk1 hkm ↦ hu_eq k hkm hk1 x y τ), admU_zero, hu₀, hv_fn m le_rfl τ,
        partialX_affine, hterm, hph x y τ, partialY_const, hum]; dsimp only [B₀, Bx, By]; ring
    · let C₀ : ℝ → ℝ := fun τ ↦
        -(∑ k ∈ idx, γ k.1 (hidx k) τ * δ (m - k.1) (Nat.sub_le m k.1) τ)
      have hC₀c : Continuous C₀ := by dsimp only [C₀]; fun_prop
      refine ⟨fun t ↦ ∫ τ in (0 : ℝ)..t, C₀ τ,
        intervalIntegral.continuous_primitive (fun a b ↦ hC₀c.intervalIntegrable a b) 0,
        fun x y t ↦ ?_⟩
      rw [admH_succ]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have ha1 : (fun x' y' ↦
          adomianPoly (fun k ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ)
            (fun k ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ) m) =
          fun x' y' ↦ 0 + 0 * x' + (f_bar * δ m le_rfl τ) * y' := by
        ext x' y'
        rw [adomianPoly_eq_zero_term (u := fun k ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ)
          m (fun k hk1 hkm ↦ hu_eq k hkm hk1 x' y' τ), admU_zero, hu₀, hh_eq m le_rfl x' y' τ]
        ring
      have ha2 : (fun x' y' ↦
          adomianPoly (fun k ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ)
            (fun k ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k x' y' τ) m) =
          fun x' y' ↦
            (∑ k ∈ idx, α k.1 (hidx k) τ * δ (m - k.1) (Nat.sub_le m k.1) τ) +
              (∑ k ∈ idx, β k.1 (hidx k) τ * δ (m - k.1) (Nat.sub_le m k.1) τ) * x' +
              (∑ k ∈ idx, γ k.1 (hidx k) τ * δ (m - k.1) (Nat.sub_le m k.1) τ) * y' := by
        ext x' y'; dsimp only [idx]; rw [adomianPoly_def, ← Finset.sum_attach]
        have hc : (∑ k ∈ (Finset.range (m + 1)).attach,
            admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ k.1 x' y' τ *
              admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ (m - k.1) x' y' τ) =
            ∑ k ∈ (Finset.range (m + 1)).attach,
              (α k.1 (hidx k) τ + β k.1 (hidx k) τ * x' + γ k.1 (hidx k) τ * y') *
                δ (m - k.1) (Nat.sub_le m k.1) τ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hv_eq k.1 (hidx k) x' y' τ, hh_eq (m - k.1) (Nat.sub_le m k.1) x' y' τ]
        rw [hc]; exact sum_affine_mul _ _ _ _ _ x' y'
      simp only [mul_zero, partialX_const, partialY_const]
      rw [ha1, ha2, partialX_affine, partialY_affine]; dsimp only [C₀]; ring

lemma adm_tan_v_structure {F f_bar a₀ ax ay c₀ : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    (hv₀ : ∀ x y : ℝ, v₀ x y = -f_bar * x)
    (hu₀ : ∀ x y : ℝ, u₀ x y = a₀ + ax * x + ay * y)
    (hh₀ : ∀ x y : ℝ, h₀ x y = c₀) (n : ℕ) :
    (∃ α β γ : ℝ → ℝ,
      ∀ x y t : ℝ, admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = α t + β t * x + γ t * y) ∧
    (1 ≤ n → ∀ x y t : ℝ, admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = 0) ∧
    (∃ δ : ℝ → ℝ, ∀ x y t : ℝ, admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = δ t) := by
  have hu0' : ∀ x y : ℝ, v₀ y x = (-f_bar) * y := fun x y ↦ by rw [hv₀ y x, neg_mul]
  have hv0' : ∀ x y : ℝ, u₀ y x = a₀ + ay * x + ax * y := fun x y ↦ by rw [hu₀ y x]; ring
  obtain ⟨hv_zero, ⟨α, β, γ, _, _, _, hu_eq⟩, ⟨δ, _, hh_eq⟩⟩ :=
    adm_tan_u_structure (F := F) (f_bar := -f_bar) hu0' hv0' (fun x y ↦ hh₀ y x) n n le_rfl
  obtain ⟨hsw1, hsw2, hsw3⟩ := adm_swap_symm F f_bar u₀ v₀ h₀ n
  refine ⟨⟨α, γ, β, fun x y t ↦ ?_⟩, fun hn x y t ↦ ?_, ⟨δ, fun x y t ↦ ?_⟩⟩
  · rw [← hsw2 y x t, hu_eq y x t]; ring
  · rw [← hsw1 y x t, hv_zero hn y x t]
  · rw [← hsw3 y x t, hh_eq y x t]

/-- **Lemma 3.5**: Over flat bottom topography
`D = 0`, if `u₀(x, y) = f_bar * y`, `v₀` has vanishing second partial derivatives, and `h₀` has
vanishing first partial derivatives, then for every `n ≥ 1`, `u_n(x, y, t) = 0`, all second
spatial partial derivatives of `v_n` vanish, and all first spatial partial derivatives of `h_n`
vanish. -/
theorem adm_partial_derivative_coeff_tan_u (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hu₀ : ∀ x y : ℝ, u₀ x y = f_bar * y)
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hvxx₀ : ∀ x y : ℝ, partialX2 v₀ x y = 0) (hvyy₀ : ∀ x y : ℝ, partialY2 v₀ x y = 0)
    (hvxy₀ : ∀ x y : ℝ, partialXY v₀ x y = 0)
    (hhx₀ : ∀ x y : ℝ, partialX h₀ x y = 0) (hhy₀ : ∀ x y : ℝ, partialY h₀ x y = 0)
    {n : ℕ} (hn : 1 ≤ n) (x y t : ℝ) :
    admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = 0 ∧
    (partialX2 (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) ∧
    (partialY2 (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) ∧
    partialXY (fun x' y' ↦ admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 := by
  obtain ⟨a₀, ax, ay, hv_aff⟩ := affine_of_second_partials_zero hv₀ hvxx₀ hvyy₀ hvxy₀
  have hh_const : ∀ x' y' : ℝ, h₀ x' y' = h₀ 0 0 := const_of_first_partials_zero hh₀ hhx₀ hhy₀
  obtain ⟨hu_eq, ⟨α, β, γ, _, _, _, hv_eq⟩, ⟨δ, _, hh_eq⟩⟩ :=
    adm_tan_u_structure (F := F) hu₀ hv_aff hh_const n n le_rfl
  obtain ⟨hvx, hvy, hvxy⟩ := second_partials_zero_of_affine (fun x' y' ↦ hv_eq x' y' t) x y
  obtain ⟨hhx, hhy⟩ := first_partials_zero_of_const (fun x' y' ↦ hh_eq x' y' t) x y
  exact ⟨hu_eq hn x y t, ⟨hvx, hhx⟩, ⟨hvy, hhy⟩, hvxy⟩

/-- **Lemma 3.6**: Over flat bottom topography
`D = 0`, if `v₀(x, y) = -f_bar * x`, `u₀` has vanishing second partial derivatives, and `h₀` has
vanishing first partial derivatives, then for every `n ≥ 1`, `v_n(x, y, t) = 0`, all second
spatial partial derivatives of `u_n` vanish, and all first spatial partial derivatives of `h_n`
vanish. -/
theorem adm_partial_derivative_coeff_tan_v (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (hv₀ : ∀ x y : ℝ, v₀ x y = -f_bar * x)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (huxx₀ : ∀ x y : ℝ, partialX2 u₀ x y = 0) (huyy₀ : ∀ x y : ℝ, partialY2 u₀ x y = 0)
    (huxy₀ : ∀ x y : ℝ, partialXY u₀ x y = 0)
    (hhx₀ : ∀ x y : ℝ, partialX h₀ x y = 0) (hhy₀ : ∀ x y : ℝ, partialY h₀ x y = 0)
    {n : ℕ} (hn : 1 ≤ n) (x y t : ℝ) :
    admV F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x y t = 0 ∧
    (partialX2 (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialX (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) ∧
    (partialY2 (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 ∧
      partialY (fun x' y' ↦ admH F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0) ∧
    partialXY (fun x' y' ↦ admU F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ n x' y' t) x y = 0 := by
  obtain ⟨a₀, ax, ay, hu_aff⟩ := affine_of_second_partials_zero hu₀ huxx₀ huyy₀ huxy₀
  have hh_const : ∀ x' y' : ℝ, h₀ x' y' = h₀ 0 0 := const_of_first_partials_zero hh₀ hhx₀ hhy₀
  obtain ⟨⟨α, β, γ, hu_eq⟩, hv_eq, ⟨δ, hh_eq⟩⟩ :=
    adm_tan_v_structure (F := F) hv₀ hu_aff hh_const n
  obtain ⟨hux, huy, huxy⟩ := second_partials_zero_of_affine (fun x' y' ↦ hu_eq x' y' t) x y
  obtain ⟨hhx, hhy⟩ := first_partials_zero_of_const (fun x' y' ↦ hh_eq x' y' t) x y
  exact ⟨hv_eq hn x y t, ⟨hux, hhx⟩, ⟨huy, hhy⟩, huxy⟩

/-! ### Reduced ODE Systems and Series Characterizations (Theorems 3.7 and 3.8) -/

private lemma reduced_ode_tan_u_of_eqOn {T : Set ℝ} {F f_bar : ℝ}
    {u v h : ℝ → ℝ → ℝ → ℝ} {vTilde0 vTildeX vTildeY hTilde0 : ℝ → ℝ}
    (hu : ∀ x y t : ℝ, t ∈ T → u x y t = f_bar * y)
    (hv : ∀ x y t : ℝ, t ∈ T → v x y t = vTilde0 t + vTildeX t * x + vTildeY t * y)
    (hh : ∀ x y t : ℝ, t ∈ T → h x y t = hTilde0 t)
    (hsol : IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h) :
    ∀ t ∈ T,
      HasDerivAt (fun s ↦ v 0 0 s) (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt (fun s ↦ v 1 0 s - v 0 0 s) (-vTildeX t * vTildeY t) t ∧
      HasDerivAt (fun s ↦ v 0 1 s - v 0 0 s)
        (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt (fun s ↦ h 0 0 s) (-hTilde0 t * vTildeY t) t := by
  intro t ht
  have h00 := (isSWESolutionOn_iff ..).mp hsol 0 0 t ht
  have h10 := (isSWESolutionOn_iff ..).mp hsol 1 0 t ht
  have h01 := (isSWESolutionOn_iff ..).mp hsol 0 1 t ht
  have dv00 : DifferentiableAt ℝ (fun s ↦ v 0 0 s) t := (hasSWEDerivsAt_iff ..).mp h00.1 |>.2.1
  have dv10 : DifferentiableAt ℝ (fun s ↦ v 1 0 s) t := (hasSWEDerivsAt_iff ..).mp h10.1 |>.2.1
  have dv01 : DifferentiableAt ℝ (fun s ↦ v 0 1 s) t := (hasSWEDerivsAt_iff ..).mp h01.1 |>.2.1
  have dh00 : DifferentiableAt ℝ (fun s ↦ h 0 0 s) t := (hasSWEDerivsAt_iff ..).mp h00.1 |>.2.2.1
  have hfv : (fun x' y' ↦ v x' y' t) =
      fun x' y' ↦ vTilde0 t + vTildeX t * x' + vTildeY t * y' := by
    ext x' y'; exact hv x' y' t ht
  have hfh : (fun x' y' ↦ h x' y' t) = fun _ _ ↦ hTilde0 t := by ext x' y'; exact hh x' y' t ht
  have hfuh : (fun x' y' ↦ u x' y' t * (h x' y' t + 0)) =
      fun x' y' ↦ 0 + 0 * x' + (f_bar * hTilde0 t) * y' := by
    ext x' y'; rw [hu x' y' t ht, hh x' y' t ht]; ring
  have hfvh : (fun x' y' ↦ v x' y' t * (h x' y' t + 0)) =
      fun x' y' ↦ vTilde0 t * hTilde0 t + (vTildeX t * hTilde0 t) * x' +
        (vTildeY t * hTilde0 t) * y' := by
    ext x' y'; rw [hv x' y' t ht, hh x' y' t ht]; ring
  have hv_pt : ∀ a b : ℝ, deriv (fun s ↦ v a b s) t =
      -(vTilde0 t + vTildeX t * a + vTildeY t * b) * vTildeY t -
        (f_bar * vTildeX t + f_bar ^ 2) * b := fun a b ↦ by
    have h2 := ((isSWESolutionOn_iff ..).mp hsol a b t ht).2.2.1
    rw [partialT_def, hfv, hfh, partialX_affine, partialY_affine, partialY_const,
      hu a b t ht, hv a b t ht] at h2
    rw [h2]; ring
  have eh00 : deriv (fun s ↦ h 0 0 s) t = -hTilde0 t * vTildeY t := by
    have h2 := h00.2.2.2
    rw [partialT_def, hfuh, hfvh, partialX_affine, partialY_affine] at h2
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hv_pt 0 0] using dv00.hasDerivAt
  · convert dv10.hasDerivAt.sub dv00.hasDerivAt using 1; rw [hv_pt 1 0, hv_pt 0 0]; ring
  · convert dv01.hasDerivAt.sub dv00.hasDerivAt using 1; rw [hv_pt 0 1, hv_pt 0 0]; ring
  · simpa [eh00] using dh00.hasDerivAt

/-- Equivalence between the 2D rotating shallow water PDEs over flat bottom (`D = 0`) for the
ansatz `u(x, y, t) = f_bar * y`, `v(x, y, t) = vTilde0(t) + vTildeX(t) * x + vTildeY(t) * y`,
`h(x, y, t) = hTilde0(t)` and the four-variable reduced ODE system. -/
theorem swe_iff_reduced_ode_tan_u {T : Set ℝ} {F f_bar : ℝ}
    {vTilde0 vTildeX vTildeY hTilde0 : ℝ → ℝ} :
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0)
      (fun _ y _ ↦ f_bar * y)
      (fun x y t ↦ vTilde0 t + vTildeX t * x + vTildeY t * y)
      (fun _ _ t ↦ hTilde0 t) ↔
    ∀ t ∈ T,
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t := by
  constructor
  · intro hsol t ht
    have hode := reduced_ode_tan_u_of_eqOn
      (vTilde0 := vTilde0) (vTildeX := vTildeX) (vTildeY := vTildeY) (hTilde0 := hTilde0)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hsol t ht
    have e0 : (fun s ↦ vTilde0 s + vTildeX s * 0 + vTildeY s * 0) = vTilde0 := by ext s; ring
    have ex : (fun s ↦ (vTilde0 s + vTildeX s * 1 + vTildeY s * 0) -
        (vTilde0 s + vTildeX s * 0 + vTildeY s * 0)) = vTildeX := by ext s; ring
    have ey : (fun s ↦ (vTilde0 s + vTildeX s * 0 + vTildeY s * 1) -
        (vTilde0 s + vTildeX s * 0 + vTildeY s * 0)) = vTildeY := by ext s; ring
    rwa [e0, ex, ey] at hode
  · rw [isSWESolutionOn_iff]
    intro hode x y t ht
    obtain ⟨hv0_d, hvx_d, hvy_d, hh0_d⟩ := hode t ht
    have hderivs : HasSWEDerivsAt (fun _ _ ↦ 0) (fun _ y _ ↦ f_bar * y)
        (fun x y t ↦ vTilde0 t + vTildeX t * x + vTildeY t * y) (fun _ _ t ↦ hTilde0 t) x y t := by
      have hv0d := hv0_d.differentiableAt; have hvxd := hvx_d.differentiableAt
      have hvyd := hvy_d.differentiableAt; have hh0d := hh0_d.differentiableAt
      rw [hasSWEDerivsAt_iff]
      refine ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop,
        by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
    have htu : partialT (fun _ y' _ ↦ f_bar * y') x y t = 0 := by
      rw [partialT_def]; exact deriv_const t (f_bar * y)
    have htv : partialT (fun x' y' t' ↦ vTilde0 t' + vTildeX t' * x' + vTildeY t' * y') x y t =
        (-vTilde0 t * vTildeY t) + (-vTildeX t * vTildeY t) * x +
          (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) * y := by
      rw [partialT_def]; exact ((hv0_d.add (hvx_d.mul_const x)).add (hvy_d.mul_const y)).deriv
    have hth : partialT (fun _ _ t' ↦ hTilde0 t') x y t = -hTilde0 t * vTildeY t := by
      rw [partialT_def]; exact hh0_d.deriv
    have hpux : partialX (fun _ y' ↦ f_bar * y') x y = 0 := by
      rw [partialX_def]; exact deriv_const x (f_bar * y)
    have hpuy : partialY (fun _ y' ↦ f_bar * y') x y = f_bar := by
      convert partialY_affine 0 0 f_bar x y using 2; ext a b; ring
    have hpuhx : partialX (fun x' y' ↦ f_bar * y' * (hTilde0 t + 0)) x y = 0 := by
      rw [partialX_def]; exact deriv_const x (f_bar * y * (hTilde0 t + 0))
    have hpvhy : partialY (fun x' y' ↦
        (vTilde0 t + vTildeX t * x' + vTildeY t * y') * (hTilde0 t + 0)) x y =
        vTildeY t * hTilde0 t := by
      convert partialY_affine (vTilde0 t * hTilde0 t) (vTildeX t * hTilde0 t)
        (vTildeY t * hTilde0 t) x y using 2; ext a b; ring
    refine ⟨hderivs, ?_, ?_, ?_⟩
    · simp only [htu, hpux, hpuy, partialX_const]; ring
    · simp only [htv, partialX_affine, partialY_affine, partialY_const]; ring
    · simp only [hth, hpuhx, hpvhy]; ring

private lemma hasSWEDerivsAt_swap {u v h : ℝ → ℝ → ℝ → ℝ} {x y t : ℝ}
    (hd : HasSWEDerivsAt (fun _ _ ↦ 0) u v h y x t) :
    HasSWEDerivsAt (fun _ _ ↦ 0)
      (fun x' y' t' ↦ v y' x' t') (fun x' y' t' ↦ u y' x' t')
      (fun x' y' t' ↦ h y' x' t') x y t := by
  rw [hasSWEDerivsAt_iff] at hd ⊢
  rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact ⟨h2, h1, h3, h7, h6, h5, h4, h9, h8, h11, h10⟩

lemma swe_swap_symm {T : Set ℝ} {F f_bar : ℝ} {u v h : ℝ → ℝ → ℝ → ℝ} :
    IsSWESolutionOn T F (-f_bar) (fun _ _ ↦ 0)
      (fun x y t ↦ v y x t) (fun x y t ↦ u y x t) (fun x y t ↦ h y x t) ↔
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h := by
  rw [isSWESolutionOn_iff, isSWESolutionOn_iff]
  constructor <;> intro hsol x y t ht <;> obtain ⟨hd, h1, h2, h3⟩ := hsol y x t ht <;>
    refine ⟨hasSWEDerivsAt_swap hd, ?_, ?_, ?_⟩ <;>
    simp only [partialT_def, partialX_def, partialY_def] at h1 h2 h3 ⊢ <;> linarith

/-- Equivalence between the 2D rotating shallow water PDEs over flat bottom (`D = 0`) for the
ansatz `u(x, y, t) = uTilde0(t) + uTildeX(t) * x + uTildeY(t) * y`, `v(x, y, t) = -f_bar * x`,
`h(x, y, t) = hTilde0(t)` and the four-variable reduced ODE system. -/
theorem swe_iff_reduced_ode_tan_v {T : Set ℝ} {F f_bar : ℝ}
    {uTilde0 uTildeX uTildeY hTilde0 : ℝ → ℝ} :
    IsSWESolutionOn T F f_bar (fun _ _ ↦ 0)
      (fun x y t ↦ uTilde0 t + uTildeX t * x + uTildeY t * y)
      (fun x _ _ ↦ -f_bar * x)
      (fun _ _ t ↦ hTilde0 t) ↔
    ∀ t ∈ T,
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t := by
  have heq : IsSWESolutionOn T F f_bar (fun _ _ ↦ 0)
      (fun x y t ↦ uTilde0 t + uTildeX t * x + uTildeY t * y)
      (fun x _ _ ↦ -f_bar * x) (fun _ _ t ↦ hTilde0 t) ↔
      IsSWESolutionOn T F (-f_bar) (fun _ _ ↦ 0) (fun _ y _ ↦ (-f_bar) * y)
        (fun x y t ↦ uTilde0 t + uTildeY t * x + uTildeX t * y) (fun _ _ t ↦ hTilde0 t) := by
    rw [← swe_swap_symm (T := T) (F := F) (f_bar := f_bar)]
    have h1 : (fun x y _ : ℝ ↦ (-f_bar) * y) = fun x y _ ↦ -f_bar * y := by ext x y t; ring
    have h2 : (fun x y t : ℝ ↦ uTilde0 t + uTildeX t * y + uTildeY t * x) =
        fun x y t ↦ uTilde0 t + uTildeY t * x + uTildeX t * y := by ext x y t; ring
    rw [h1, h2]
  rw [heq, swe_iff_reduced_ode_tan_u]
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · refine ⟨h1, ?_, h2, h4⟩; convert h3 using 1; ring
  · refine ⟨h1, h3, ?_, h4⟩; convert h2 using 1; ring

lemma summable_tsum_affine_coeffs {T : Set ℝ} {seq : ℕ → ℝ → ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {α β γ : ℕ → ℝ → ℝ}
    (hs : ∀ x y t : ℝ, t ∈ T → Summable (fun n ↦ seq n x y t))
    (hf : ∀ x y t : ℝ, t ∈ T → f x y t = ∑' n, seq n x y t)
    (hform : ∀ (n : ℕ) (x y t : ℝ), seq n x y t = α n t + β n t * x + γ n t * y) :
    ∀ x y t : ℝ, t ∈ T →
      f x y t = (∑' n, α n t) + (∑' n, β n t) * x + (∑' n, γ n t) * y := by
  intro x y t ht; rw [hf x y t ht]
  have hsα : Summable (fun n ↦ α n t) := by
    have h00 := hs 0 0 t ht
    have : (fun n ↦ seq n 0 0 t) = fun n ↦ α n t := by ext n; simp [hform n 0 0 t]
    rwa [this] at h00
  have hsβ : Summable (fun n ↦ β n t) := by
    have h10 := hs 1 0 t ht
    have : (fun n ↦ seq n 1 0 t) = fun n ↦ α n t + β n t := by ext n; simp [hform n 1 0 t]
    rw [this] at h10; simpa using h10.sub hsα
  have hsγ : Summable (fun n ↦ γ n t) := by
    have h01 := hs 0 1 t ht
    have : (fun n ↦ seq n 0 1 t) = fun n ↦ α n t + γ n t := by ext n; simp [hform n 0 1 t]
    rw [this] at h01; simpa using h01.sub hsα
  have heq : (fun n ↦ seq n x y t) = fun n ↦ α n t + β n t * x + γ n t * y := by
    ext n; exact hform n x y t
  rw [heq, (hsα.add (hsβ.mul_right x)).tsum_add (hsγ.mul_right y),
    hsα.tsum_add (hsβ.mul_right x), tsum_mul_right, tsum_mul_right]

/-- **Theorem 3.7**: Under the initial conditions of Lemma 3.5,
any convergent Adomian series decomposition `(u, v, h)` on `T : Set ℝ` over flat bottom (`D = 0`)
satisfies `u(x, y, t) = f_bar * y`, `v(x, y, t) = vTilde0(t) + vTildeX(t) * x + vTildeY(t) * y`,
and `h(x, y, t) = hTilde0(t)` for `t ∈ T`. Moreover, if `(u, v, h)` solves the shallow water
equations on `T`, then `(vTilde0, vTildeX, vTildeY, hTilde0)` satisfies the reduced ODE system
 on `T`. -/
theorem adm_order_n_tan_u (T : Set ℝ) (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ)
    (hu₀ : ∀ x y : ℝ, u₀ x y = f_bar * y)
    (hv₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ v₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (hvxx₀ : ∀ x y : ℝ, partialX2 v₀ x y = 0) (hvyy₀ : ∀ x y : ℝ, partialY2 v₀ x y = 0)
    (hvxy₀ : ∀ x y : ℝ, partialXY v₀ x y = 0)
    (hhx₀ : ∀ x y : ℝ, partialX h₀ x y = 0) (hhy₀ : ∀ x y : ℝ, partialY h₀ x y = 0)
    (hADM : IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h) :
    ((∀ x y t : ℝ, t ∈ T → u x y t = f_bar * y) ∧
      (∀ x y t : ℝ, t ∈ T →
        partialX2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ v x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ v x' y' t) x y = 0) ∧
      (∀ x y t : ℝ, t ∈ T →
        partialX (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialY (fun x' y' ↦ h x' y' t) x y = 0)) ∧
    ∃ vTilde0 vTildeX vTildeY hTilde0 : ℝ → ℝ,
      (∀ x y t : ℝ, t ∈ T → v x y t = vTilde0 t + vTildeX t * x + vTildeY t * y) ∧
      (∀ x y t : ℝ, t ∈ T → h x y t = hTilde0 t) ∧
      (IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h →
        ∀ t ∈ T,
          HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
          HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
          HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
          HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t) := by
  obtain ⟨a₀, ax, ay, hv_aff⟩ := affine_of_second_partials_zero hv₀ hvxx₀ hvyy₀ hvxy₀
  have hh_const : ∀ x' y' : ℝ, h₀ x' y' = h₀ 0 0 := const_of_first_partials_zero hh₀ hhx₀ hhy₀
  have hst := fun n ↦ adm_tan_u_structure (F := F) hu₀ hv_aff hh_const n n le_rfl
  choose α β γ _ _ _ hv_n using fun n ↦ (hst n).2.1
  choose δ _ hh_n using fun n ↦ (hst n).2.2
  have hadm := (isADMDecompositionOn_iff ..).mp hADM
  have hu_eq : ∀ x y t : ℝ, t ∈ T → u x y t = f_bar * y := fun x y t ht ↦ by
    rw [(hadm x y t ht).2.2.2.1, tsum_eq_single 0]
    · simp [admU_zero, hu₀]
    · intro n hn; exact (hst n).1 (Nat.one_le_iff_ne_zero.mpr hn) x y t
  have hv_sum := summable_tsum_affine_coeffs (fun x y t ht ↦ (hadm x y t ht).2.1)
    (fun x y t ht ↦ (hadm x y t ht).2.2.2.2.1) hv_n
  have hh_sum : ∀ x y t : ℝ, t ∈ T → h x y t = ∑' n, δ n t := fun x y t ht ↦ by
    rw [(hadm x y t ht).2.2.2.2.2]; congr 1; ext n; exact hh_n n x y t
  let vTilde0 : ℝ → ℝ := fun s ↦ v 0 0 s
  let vTildeX : ℝ → ℝ := fun s ↦ v 1 0 s - v 0 0 s
  let vTildeY : ℝ → ℝ := fun s ↦ v 0 1 s - v 0 0 s
  let hTilde0 : ℝ → ℝ := fun s ↦ h 0 0 s
  have hv_eq : ∀ x y t : ℝ, t ∈ T → v x y t = vTilde0 t + vTildeX t * x + vTildeY t * y :=
    fun x y t ht ↦ by
      dsimp only [vTilde0, vTildeX, vTildeY]
      rw [hv_sum x y t ht, hv_sum 0 0 t ht, hv_sum 1 0 t ht, hv_sum 0 1 t ht]; ring
  have hh_eq : ∀ x y t : ℝ, t ∈ T → h x y t = hTilde0 t := fun x y t ht ↦ by
    dsimp only [hTilde0]; rw [hh_sum x y t ht, hh_sum 0 0 t ht]
  refine ⟨⟨hu_eq, fun x y t ht ↦ second_partials_zero_of_affine (fun x' y' ↦ hv_eq x' y' t ht) x y,
    fun x y t ht ↦ first_partials_zero_of_const (fun x' y' ↦ hh_eq x' y' t ht) x y⟩,
    vTilde0, vTildeX, vTildeY, hTilde0, hv_eq, hh_eq, fun hsol ↦ ?_⟩
  exact reduced_ode_tan_u_of_eqOn hu_eq hv_eq hh_eq hsol

/-- **Theorem 3.8**: Under the initial conditions of Lemma 3.6,
any convergent Adomian series decomposition `(u, v, h)` on `T : Set ℝ` over flat bottom (`D = 0`)
satisfies `u(x, y, t) = uTilde0(t) + uTildeX(t) * x + uTildeY(t) * y`, `v(x, y, t) = -f_bar * x`,
and `h(x, y, t) = hTilde0(t)` for `t ∈ T`. Moreover, if `(u, v, h)` solves the shallow water
equations on `T`, then `(uTilde0, uTildeX, uTildeY, hTilde0)` satisfies the reduced ODE system
 on `T`. -/
theorem adm_order_n_tan_v (T : Set ℝ) (F f_bar : ℝ) (u₀ v₀ h₀ : ℝ → ℝ → ℝ)
    (u v h : ℝ → ℝ → ℝ → ℝ)
    (hv₀ : ∀ x y : ℝ, v₀ x y = -f_bar * x)
    (hu₀ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ u₀ p.1 p.2))
    (hh₀ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ h₀ p.1 p.2))
    (huxx₀ : ∀ x y : ℝ, partialX2 u₀ x y = 0) (huyy₀ : ∀ x y : ℝ, partialY2 u₀ x y = 0)
    (huxy₀ : ∀ x y : ℝ, partialXY u₀ x y = 0)
    (hhx₀ : ∀ x y : ℝ, partialX h₀ x y = 0) (hhy₀ : ∀ x y : ℝ, partialY h₀ x y = 0)
    (hADM : IsADMDecompositionOn T F f_bar (fun _ _ ↦ 0) u₀ v₀ h₀ u v h) :
    ((∀ x y t : ℝ, t ∈ T →
        partialX2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialY2 (fun x' y' ↦ u x' y' t) x y = 0 ∧
        partialXY (fun x' y' ↦ u x' y' t) x y = 0) ∧
      (∀ x y t : ℝ, t ∈ T → v x y t = -f_bar * x) ∧
      (∀ x y t : ℝ, t ∈ T →
        partialX (fun x' y' ↦ h x' y' t) x y = 0 ∧
        partialY (fun x' y' ↦ h x' y' t) x y = 0)) ∧
    ∃ uTilde0 uTildeX uTildeY hTilde0 : ℝ → ℝ,
      (∀ x y t : ℝ, t ∈ T → u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y) ∧
      (∀ x y t : ℝ, t ∈ T → h x y t = hTilde0 t) ∧
      (IsSWESolutionOn T F f_bar (fun _ _ ↦ 0) u v h →
        ∀ t ∈ T,
          HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
          HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
          HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
          HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t) := by
  obtain ⟨a₀, ax, ay, hu_aff⟩ := affine_of_second_partials_zero hu₀ huxx₀ huyy₀ huxy₀
  have hh_const : ∀ x' y' : ℝ, h₀ x' y' = h₀ 0 0 := const_of_first_partials_zero hh₀ hhx₀ hhy₀
  have hst := fun n ↦ adm_tan_v_structure (F := F) hv₀ hu_aff hh_const n
  choose α β γ hu_n using fun n ↦ (hst n).1
  choose δ hh_n using fun n ↦ (hst n).2.2
  have hadm := (isADMDecompositionOn_iff ..).mp hADM
  have hv_eq : ∀ x y t : ℝ, t ∈ T → v x y t = -f_bar * x := fun x y t ht ↦ by
    rw [(hadm x y t ht).2.2.2.2.1, tsum_eq_single 0]
    · simp [admV_zero, hv₀]
    · intro n hn; exact (hst n).2.1 (Nat.one_le_iff_ne_zero.mpr hn) x y t
  have hu_sum := summable_tsum_affine_coeffs (fun x y t ht ↦ (hadm x y t ht).1)
    (fun x y t ht ↦ (hadm x y t ht).2.2.2.1) hu_n
  have hh_sum : ∀ x y t : ℝ, t ∈ T → h x y t = ∑' n, δ n t := fun x y t ht ↦ by
    rw [(hadm x y t ht).2.2.2.2.2]; congr 1; ext n; exact hh_n n x y t
  let uTilde0 : ℝ → ℝ := fun s ↦ u 0 0 s
  let uTildeX : ℝ → ℝ := fun s ↦ u 1 0 s - u 0 0 s
  let uTildeY : ℝ → ℝ := fun s ↦ u 0 1 s - u 0 0 s
  let hTilde0 : ℝ → ℝ := fun s ↦ h 0 0 s
  have hu_eq : ∀ x y t : ℝ, t ∈ T → u x y t = uTilde0 t + uTildeX t * x + uTildeY t * y :=
    fun x y t ht ↦ by
      dsimp only [uTilde0, uTildeX, uTildeY]
      rw [hu_sum x y t ht, hu_sum 0 0 t ht, hu_sum 1 0 t ht, hu_sum 0 1 t ht]; ring
  have hh_eq : ∀ x y t : ℝ, t ∈ T → h x y t = hTilde0 t := fun x y t ht ↦ by
    dsimp only [hTilde0]; rw [hh_sum x y t ht, hh_sum 0 0 t ht]
  refine ⟨⟨fun x y t ht ↦ second_partials_zero_of_affine (fun x' y' ↦ hu_eq x' y' t ht) x y,
    hv_eq, fun x y t ht ↦ first_partials_zero_of_const (fun x' y' ↦ hh_eq x' y' t ht) x y⟩,
    uTilde0, uTildeX, uTildeY, hTilde0, hu_eq, hh_eq, fun hsol t ht ↦ ?_⟩
  have hode := reduced_ode_tan_u_of_eqOn
    (u := fun x y t ↦ v y x t) (v := fun x y t ↦ u y x t) (h := fun x y t ↦ h y x t)
    (vTilde0 := uTilde0) (vTildeX := uTildeY) (vTildeY := uTildeX) (hTilde0 := hTilde0)
    (fun x y t ht' ↦ by rw [hv_eq y x t ht', neg_mul])
    (fun x y t ht' ↦ by rw [hu_eq y x t ht']; ring)
    (fun x y t ht' ↦ hh_eq y x t ht')
    (swe_swap_symm.mpr hsol) t ht
  refine ⟨hode.1, ?_, hode.2.1, hode.2.2.2⟩
  convert hode.2.2.1 using 1; ring

/-! ### Closed-Form Anticyclonic Vortex Solutions (Theorems 3.9 and 3.10) -/

private lemma isSWESolutionOn_tan_u_pair {F f_bar : ℝ} (hf : f_bar ≠ 0)
    (u v h : ℝ → ℝ → ℝ → ℝ) {v0 vx vy h0 : ℝ → ℝ}
    (hu : u = fun _ y _ ↦ f_bar * y) (hv : v = fun x y t ↦ v0 t + vx t * x + vy t * y)
    (hh : h = fun _ _ t ↦ h0 t)
    (hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0}, HasDerivAt v0 (-v0 t * vy t) t ∧
      HasDerivAt vx (-vx t * vy t) t ∧ HasDerivAt vy (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt h0 (-h0 t * vy t) t) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0) u v h ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0) u v h := by
  have hsolT : IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0) u v h := by
    rw [hu, hv, hh]; exact swe_iff_reduced_ode_tan_u.mpr hode
  exact ⟨hsolT, isSWESolutionOn_mono (ico_half_pi_div_abs_subset_cos_ne_zero hf) hsolT⟩

private lemma isSWESolutionOn_tan_v_pair {F f_bar : ℝ} (hf : f_bar ≠ 0)
    (u v h : ℝ → ℝ → ℝ → ℝ) {u0 ux uy h0 : ℝ → ℝ}
    (hu : u = fun x y t ↦ u0 t + ux t * x + uy t * y) (hv : v = fun x _ _ ↦ -f_bar * x)
    (hh : h = fun _ _ t ↦ h0 t)
    (hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0}, HasDerivAt u0 (-u0 t * ux t) t ∧
      HasDerivAt ux (-ux t ^ 2 + f_bar * uy t - f_bar ^ 2) t ∧ HasDerivAt uy (-uy t * ux t) t ∧
      HasDerivAt h0 (-h0 t * ux t) t) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0) u v h ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0) u v h := by
  have hsolT : IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0) u v h := by
    rw [hu, hv, hh]; exact swe_iff_reduced_ode_tan_v.mpr hode
  exact ⟨hsolT, isSWESolutionOn_mono (ico_half_pi_div_abs_subset_cos_ne_zero hf) hsolT⟩

/-- **Theorem 3.9(i)** (, Condition IV ):
For `f_bar ≠ 0` and any `F, h₀ : ℝ`, the closed-form solution `(condIVExactU, condIVExactV,
condIVExactH)` satisfies the governing shallow water equations over flat bottom (`D = 0`) on
`T = {t | cos (f_bar * t) ≠ 0}` and on `[0, π / (2 * |f_bar|))`, the Condition IV initial data
`(27)`, and the reduced ODE system . -/
theorem anticyclonic_vor_a_i {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0)
      (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀) ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0)
      (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀) ∧
    SatisfiesSWEInitial
      (condIVInitial f_bar h₀).1 (condIVInitial f_bar h₀).2.1 (condIVInitial f_bar h₀).2.2
      (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀) ∧
    let vTilde0 : ℝ → ℝ := fun _ ↦ 0
    let vTildeX : ℝ → ℝ := fun _ ↦ 0
    let vTildeY : ℝ → ℝ := fun t ↦ -f_bar * Real.tan (f_bar * t)
    let hTilde0 : ℝ → ℝ := fun t ↦ h₀ * sec (f_bar * t)
    ∀ t : ℝ, Real.cos (f_bar * t) ≠ 0 →
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t := by
  let vTilde0 : ℝ → ℝ := fun _ ↦ 0
  let vTildeX : ℝ → ℝ := fun _ ↦ 0
  let vTildeY : ℝ → ℝ := fun t ↦ -f_bar * Real.tan (f_bar * t)
  let hTilde0 : ℝ → ℝ := fun t ↦ h₀ * sec (f_bar * t)
  have hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0},
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t := fun t ht ↦ by
    have hsec := sec_sq_sub_tan_sq ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [vTilde0]
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [vTildeX]
    · convert (hasDerivAt_tan_mul f_bar t ht).const_mul (-f_bar) using 1
      dsimp only [vTildeX, vTildeY]; linear_combination f_bar ^ 2 * hsec
    · convert (hasDerivAt_sec_mul f_bar t ht).const_mul h₀ using 1
      dsimp only [hTilde0, vTildeY]; ring
  have hsol := isSWESolutionOn_tan_u_pair (F := F) hf
    (condIVExactU f_bar) (condIVExactV f_bar) (condIVExactH f_bar h₀)
    (by ext x y t; simp) (by ext x y t; simp [vTilde0, vTildeX, vTildeY]; ring)
    (by ext x y t; simp [hTilde0]) hode
  exact ⟨hsol.1, hsol.2, (satisfiesSWEInitial_iff ..).mpr fun x y ↦ by simp, hode⟩

/-- **Theorem 3.9(ii)** (, Condition V ):
For `f_bar ≠ 0` and any `F, h₀ : ℝ`, the closed-form solution `(condVExactU, condVExactV,
condVExactH)` satisfies the governing shallow water equations over flat bottom (`D = 0`) on
`T = {t | cos (f_bar * t) ≠ 0}` and on `[0, π / (2 * |f_bar|))`, the Condition V initial data
`(28)`, and the reduced ODE system . -/
theorem anticyclonic_vor_a_ii {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0)
      (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀) ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0)
      (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀) ∧
    SatisfiesSWEInitial
      (condVInitial f_bar h₀).1 (condVInitial f_bar h₀).2.1 (condVInitial f_bar h₀).2.2
      (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀) ∧
    let vTilde0 : ℝ → ℝ := fun _ ↦ 0
    let vTildeX : ℝ → ℝ := fun t ↦
      -deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t
    let vTildeY : ℝ → ℝ := fun t ↦ f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t)
    let hTilde0 : ℝ → ℝ := fun t ↦
      (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)
    ∀ t : ℝ, Real.cos (f_bar * t) ≠ 0 →
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t := by
  let vTilde0 : ℝ → ℝ := fun _ ↦ 0
  let vTildeX : ℝ → ℝ := fun t ↦
    -deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t
  let vTildeY : ℝ → ℝ := fun t ↦ f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t)
  let hTilde0 : ℝ → ℝ := fun t ↦
    (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)
  have hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0},
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t := fun t ht ↦ by
    have hsec := sec_sq_sub_tan_sq ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [vTilde0]
    · convert (hasDerivAt_deriv_tan_sub_sec f_bar t ht).fun_neg using 1
      · ext s; dsimp only [vTildeX]; ring
      · dsimp only [vTildeX, vTildeY]; rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]
        ring_nf
    · have hvy := ((hasDerivAt_sec_mul f_bar t ht).const_mul f_bar).fun_sub
        ((hasDerivAt_tan_mul f_bar t ht).const_mul f_bar)
      convert hvy using 1
      dsimp only [vTildeX, vTildeY]; rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]
      linear_combination f_bar ^ 2 * hsec
    · convert (hasDerivAt_deriv_tan_sub_sec f_bar t ht).const_mul (h₀ / f_bar) using 1
      dsimp only [hTilde0, vTildeY]
      rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]; field_simp [hf]; ring_nf
  have hsol := isSWESolutionOn_tan_u_pair (F := F) hf
    (condVExactU f_bar) (condVExactV f_bar) (condVExactH f_bar h₀)
    (by ext x y t; simp) (by ext x y t; simp [vTilde0, vTildeX, vTildeY]; ring)
    (by ext x y t; simp [hTilde0]) hode
  refine ⟨hsol.1, hsol.2, (satisfiesSWEInitial_iff ..).mpr fun x y ↦ ?_, hode⟩
  have hcos0 : Real.cos (f_bar * 0) ≠ 0 := by simp
  simp only [condVInitial_apply, condVExactU_apply, condVExactV_apply, condVExactH_apply,
    mul_zero, sec_zero, Real.tan_zero, deriv_tan_mul f_bar 0 hcos0, deriv_sec_mul f_bar 0 hcos0]
  exact ⟨trivial, by ring, by field_simp [hf]; ring⟩

/-- **Theorem 3.10(i)** (, Condition VI ):
For `f_bar ≠ 0` and any `F, h₀ : ℝ`, the closed-form solution `(condVIExactU, condVIExactV,
condVIExactH)` satisfies the governing shallow water equations over flat bottom (`D = 0`) on
`T = {t | cos (f_bar * t) ≠ 0}` and on `[0, π / (2 * |f_bar|))`, the Condition VI initial data
`(29)`, and the reduced ODE system . -/
theorem anticyclonic_vor_b_i {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0)
      (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀) ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0)
      (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀) ∧
    SatisfiesSWEInitial
      (condVIInitial f_bar h₀).1 (condVIInitial f_bar h₀).2.1 (condVIInitial f_bar h₀).2.2
      (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀) ∧
    let uTilde0 : ℝ → ℝ := fun _ ↦ 0
    let uTildeX : ℝ → ℝ := fun t ↦ -f_bar * Real.tan (f_bar * t)
    let uTildeY : ℝ → ℝ := fun _ ↦ 0
    let hTilde0 : ℝ → ℝ := fun t ↦ h₀ * sec (f_bar * t)
    ∀ t : ℝ, Real.cos (f_bar * t) ≠ 0 →
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t := by
  let uTilde0 : ℝ → ℝ := fun _ ↦ 0
  let uTildeX : ℝ → ℝ := fun t ↦ -f_bar * Real.tan (f_bar * t)
  let uTildeY : ℝ → ℝ := fun _ ↦ 0
  let hTilde0 : ℝ → ℝ := fun t ↦ h₀ * sec (f_bar * t)
  have hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0},
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t := fun t ht ↦ by
    have hsec := sec_sq_sub_tan_sq ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [uTilde0]
    · convert (hasDerivAt_tan_mul f_bar t ht).const_mul (-f_bar) using 1
      dsimp only [uTildeX, uTildeY]; linear_combination f_bar ^ 2 * hsec
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [uTildeY]
    · convert (hasDerivAt_sec_mul f_bar t ht).const_mul h₀ using 1
      dsimp only [hTilde0, uTildeX]; ring
  have hsol := isSWESolutionOn_tan_v_pair (F := F) hf
    (condVIExactU f_bar) (condVIExactV f_bar) (condVIExactH f_bar h₀)
    (by ext x y t; simp [uTilde0, uTildeX, uTildeY]; ring) (by ext x y t; simp)
    (by ext x y t; simp [hTilde0]) hode
  exact ⟨hsol.1, hsol.2, (satisfiesSWEInitial_iff ..).mpr fun x y ↦ by simp, hode⟩

/-- **Theorem 3.10(ii)** (, Condition VII ):
For `f_bar ≠ 0` and any `F, h₀ : ℝ`, the closed-form solution `(condVIIExactU, condVIIExactV,
condVIIExactH)` satisfies the governing shallow water equations over flat bottom (`D = 0`) on
`T = {t | cos (f_bar * t) ≠ 0}` and on `[0, π / (2 * |f_bar|))`, the Condition VII initial data
`(30)`, and the reduced ODE system . -/
theorem anticyclonic_vor_b_ii {F f_bar h₀ : ℝ} (hf : f_bar ≠ 0) :
    IsSWESolutionOn {t : ℝ | Real.cos (f_bar * t) ≠ 0} F f_bar (fun _ _ ↦ 0)
      (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀) ∧
    IsSWESolutionOn (Set.Ico 0 (Real.pi / (2 * |f_bar|))) F f_bar (fun _ _ ↦ 0)
      (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀) ∧
    SatisfiesSWEInitial
      (condVIIInitial f_bar h₀).1 (condVIIInitial f_bar h₀).2.1 (condVIIInitial f_bar h₀).2.2
      (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀) ∧
    let uTilde0 : ℝ → ℝ := fun _ ↦ 0
    let uTildeX : ℝ → ℝ := fun t ↦ f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t)
    let uTildeY : ℝ → ℝ := fun t ↦
      deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t
    let hTilde0 : ℝ → ℝ := fun t ↦
      (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)
    ∀ t : ℝ, Real.cos (f_bar * t) ≠ 0 →
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t := by
  let uTilde0 : ℝ → ℝ := fun _ ↦ 0
  let uTildeX : ℝ → ℝ := fun t ↦ f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t)
  let uTildeY : ℝ → ℝ := fun t ↦
    deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t
  let hTilde0 : ℝ → ℝ := fun t ↦
    (h₀ / f_bar) * (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t)
  have hode : ∀ t ∈ {t : ℝ | Real.cos (f_bar * t) ≠ 0},
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t := fun t ht ↦ by
    have hsec := sec_sq_sub_tan_sq ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t (0 : ℝ) using 1; simp [uTilde0]
    · have hux := ((hasDerivAt_sec_mul f_bar t ht).const_mul f_bar).fun_sub
        ((hasDerivAt_tan_mul f_bar t ht).const_mul f_bar)
      convert hux using 1
      dsimp only [uTildeX, uTildeY]; rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]
      linear_combination f_bar ^ 2 * hsec
    · convert hasDerivAt_deriv_tan_sub_sec f_bar t ht using 1
      dsimp only [uTildeX, uTildeY]; rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]
      ring_nf
    · convert (hasDerivAt_deriv_tan_sub_sec f_bar t ht).const_mul (h₀ / f_bar) using 1
      dsimp only [hTilde0, uTildeX]
      rw [deriv_tan_mul f_bar t ht, deriv_sec_mul f_bar t ht]; field_simp [hf]; ring_nf
  have hsol := isSWESolutionOn_tan_v_pair (F := F) hf
    (condVIIExactU f_bar) (condVIIExactV f_bar) (condVIIExactH f_bar h₀)
    (by ext x y t; simp [uTilde0, uTildeX, uTildeY]; ring) (by ext x y t; simp)
    (by ext x y t; simp [hTilde0]) hode
  refine ⟨hsol.1, hsol.2, (satisfiesSWEInitial_iff ..).mpr fun x y ↦ ?_, hode⟩
  have hcos0 : Real.cos (f_bar * 0) ≠ 0 := by simp
  simp only [condVIIInitial_apply, condVIIExactU_apply, condVIIExactV_apply, condVIIExactH_apply,
    mul_zero, sec_zero, Real.tan_zero, deriv_tan_mul f_bar 0 hcos0, deriv_sec_mul f_bar 0 hcos0]
  exact ⟨by ring, trivial, by field_simp [hf]; ring⟩

/-! ### Uniqueness for the Reduced ODE Systems -/

private lemma eq_of_hasDerivAt_zero_Ico {b : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ico 0 b, HasDerivAt g 0 s) :
    ∀ t ∈ Set.Ico 0 b, g t = g 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rfl
  · have hcont : ContinuousOn g (Set.Icc 0 t) := fun s hs ↦
      (hg s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g ((fun _ ↦ (0 : ℝ)) s) s := fun s hs ↦
      hg s ⟨hs.1.le, lt_trans hs.2 ht.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) ht_pos hcont hderiv
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne'))

private lemma reduced_ode_tan_u_unique {b f_bar : ℝ} (hb : 0 < b) {v0 vx vy h0 : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Ico 0 b,
      HasDerivAt v0 (-v0 t * vy t) t ∧ HasDerivAt vx (-vx t * vy t) t ∧
      HasDerivAt vy (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) t ∧ HasDerivAt h0 (-h0 t * vy t) t) :
    let w : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, if 0 ≤ τ then vy τ else vy 0)
    w 0 = 1 ∧ ∀ t ∈ Set.Ico 0 b,
      HasDerivAt w (w t * vy t) t ∧ HasDerivAt (fun s ↦ w s * v0 s) 0 t ∧
      HasDerivAt (fun s ↦ w s * vx s) 0 t ∧ HasDerivAt (fun s ↦ w s * h0 s) 0 t ∧
      HasDerivAt (fun s ↦ w s * vy s) (-f_bar * vx 0 - f_bar ^ 2 * w t) t := by
  let vy_ext : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then vy τ else vy 0
  let w : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, vy_ext τ)
  have hw0 : w 0 = 1 := by simp [w]
  have hcont_at : ∀ s ∈ Set.Iio b, ContinuousAt vy_ext s := fun s hs ↦ by
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have hev : vy_ext =ᶠ[nhds s] fun _ ↦ vy 0 := by
        filter_upwards [isOpen_Iio.mem_nhds hs_neg] with τ hτ; simp [vy_ext, not_le.mpr hτ]
      exact continuousAt_const.congr hev.symm
    · have hc0 : ContinuousAt vy 0 := (hode 0 ⟨le_rfl, hb⟩).2.2.1.continuousAt
      rw [Metric.continuousAt_iff] at hc0 ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hc0 ε hε; refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
      by_cases hnonneg : 0 ≤ τ
      · simpa [vy_ext, hnonneg] using hball hτ
      · simpa [vy_ext, hnonneg] using hε
    · exact (hode s ⟨hs_pos.le, hs⟩).2.2.1.continuousAt.congr
        (by filter_upwards [isOpen_Ioo.mem_nhds ⟨hs_pos, hs⟩] with τ hτ; simp [vy_ext, hτ.1.le])
  have hcont_Iio : ContinuousOn vy_ext (Set.Iio b) := fun s hs ↦
    (hcont_at s hs).continuousWithinAt
  have hw_deriv : ∀ t ∈ Set.Ico 0 b, HasDerivAt w (w t * vy t) t := fun t ht ↦ by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Iio b := by
      rw [Set.uIcc_of_le ht.1]; exact fun τ hτ ↦ lt_of_le_of_lt hτ.2 ht.2
    have hJ : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, vy_ext τ) (vy t) t := by
      simpa [vy_ext, ht.1] using intervalIntegral.integral_hasDerivAt_right
        (hcont_Iio.mono hsub).intervalIntegrable
        (hcont_Iio.stronglyMeasurableAtFilter isOpen_Iio t ht.2) (hcont_at t ht.2)
    simpa [w, Function.comp_def] using (Real.hasDerivAt_exp _).comp t hJ
  have hw_mul : ∀ {f : ℝ → ℝ}, (∀ t ∈ Set.Ico 0 b, HasDerivAt f (-f t * vy t) t) →
      ∀ t ∈ Set.Ico 0 b, HasDerivAt (fun s ↦ w s * f s) 0 t := fun hf t ht ↦ by
    convert (hw_deriv t ht).mul (hf t ht) using 1; ring
  have hw_vx := hw_mul (fun t ht ↦ (hode t ht).2.1)
  have hvx_const : ∀ t ∈ Set.Ico 0 b, w t * vx t = vx 0 := fun t ht ↦ by
    simpa [hw0] using eq_of_hasDerivAt_zero_Ico hw_vx t ht
  refine ⟨hw0, fun t ht ↦ ⟨hw_deriv t ht, hw_mul (fun s hs ↦ (hode s hs).1) t ht, hw_vx t ht,
    hw_mul (fun s hs ↦ (hode s hs).2.2.2) t ht, ?_⟩⟩
  convert (hw_deriv t ht).mul (hode t ht).2.2.1 using 1
  have h1 := hvx_const t ht
  have halg : w t * vy t * vy t + w t * (-f_bar * vx t - vy t ^ 2 - f_bar ^ 2) =
      -f_bar * (w t * vx t) - f_bar ^ 2 * w t := by ring
  rw [halg, h1]

private lemma reduced_ode_tan_u_eq_of_ic {b f_bar : ℝ}
    {v0₁ vx₁ vy₁ h0₁ v0₂ vx₂ vy₂ h0₂ : ℝ → ℝ}
    (hode₁ : ∀ t ∈ Set.Ico 0 b,
      HasDerivAt v0₁ (-v0₁ t * vy₁ t) t ∧ HasDerivAt vx₁ (-vx₁ t * vy₁ t) t ∧
      HasDerivAt vy₁ (-f_bar * vx₁ t - vy₁ t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt h0₁ (-h0₁ t * vy₁ t) t)
    (hode₂ : ∀ t ∈ Set.Ico 0 b,
      HasDerivAt v0₂ (-v0₂ t * vy₂ t) t ∧ HasDerivAt vx₂ (-vx₂ t * vy₂ t) t ∧
      HasDerivAt vy₂ (-f_bar * vx₂ t - vy₂ t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt h0₂ (-h0₂ t * vy₂ t) t)
    (hv0 : v0₁ 0 = v0₂ 0) (hvx : vx₁ 0 = vx₂ 0) (hvy : vy₁ 0 = vy₂ 0) (hh0 : h0₁ 0 = h0₂ 0) :
    ∀ t ∈ Set.Ico 0 b, v0₁ t = v0₂ t ∧ vx₁ t = vx₂ t ∧ vy₁ t = vy₂ t ∧ h0₁ t = h0₂ t := by
  by_cases hb : 0 < b
  · obtain ⟨hw₁0, hw₁⟩ := reduced_ode_tan_u_unique hb hode₁
    obtain ⟨hw₂0, hw₂⟩ := reduced_ode_tan_u_unique hb hode₂
    let w₁ : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, if 0 ≤ τ then vy₁ τ else vy₁ 0)
    let w₂ : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, if 0 ≤ τ then vy₂ τ else vy₂ 0)
    have hw₁0' : w₁ 0 = 1 := hw₁0
    have hw₂0' : w₂ 0 = 1 := hw₂0
    let dw : ℝ → ℝ := fun t ↦ w₁ t - w₂ t
    let dwp : ℝ → ℝ := fun t ↦ w₁ t * vy₁ t - w₂ t * vy₂ t
    let E : ℝ → ℝ := fun t ↦ dwp t ^ 2 + f_bar ^ 2 * dw t ^ 2
    have hE_deriv : ∀ t ∈ Set.Ico 0 b, HasDerivAt E 0 t := fun t ht ↦ by
      have hdw : HasDerivAt dw (dwp t) t := (hw₁ t ht).1.sub (hw₂ t ht).1
      have hdwp : HasDerivAt dwp (-f_bar ^ 2 * dw t) t := by
        convert (hw₁ t ht).2.2.2.2.sub (hw₂ t ht).2.2.2.2 using 1; dsimp only [dw]; rw [hvx]; ring
      convert (hdwp.pow 2).add ((hdw.pow 2).const_mul (f_bar ^ 2)) using 1; ring
    have hE0 : E 0 = 0 := by dsimp only [E, dwp, dw]; rw [hw₁0', hw₂0', hvy]; ring
    have hdwp_zero : ∀ t ∈ Set.Ico 0 b, dwp t = 0 := fun t ht ↦ by
      have hEt : E t = 0 := (eq_of_hasDerivAt_zero_Ico hE_deriv t ht).trans hE0
      have h1 : 0 ≤ dwp t ^ 2 := sq_nonneg _
      have h2 : 0 ≤ f_bar ^ 2 * dw t ^ 2 := by positivity
      exact sq_eq_zero_iff.mp (by dsimp only [E] at hEt; linarith)
    have hdw_zero : ∀ t ∈ Set.Ico 0 b, dw t = 0 := fun t ht ↦ by
      have hdw_d : ∀ s ∈ Set.Ico 0 b, HasDerivAt dw 0 s := fun s hs ↦ by
        have h : HasDerivAt dw (dwp s) s := (hw₁ s hs).1.sub (hw₂ s hs).1
        rwa [hdwp_zero s hs] at h
      exact (eq_of_hasDerivAt_zero_Ico hdw_d t ht).trans
        (by dsimp only [dw]; rw [hw₁0', hw₂0', sub_self])
    intro t ht
    have hw_eq : w₁ t = w₂ t := sub_eq_zero.mp (hdw_zero t ht)
    have hwp_eq : w₁ t * vy₁ t = w₂ t * vy₂ t := sub_eq_zero.mp (hdwp_zero t ht)
    have hw₂_ne : w₂ t ≠ 0 := Real.exp_ne_zero _
    have hcancel : ∀ {f₁ f₂ : ℝ → ℝ},
        (∀ s ∈ Set.Ico 0 b, HasDerivAt (fun r ↦ w₁ r * f₁ r) 0 s) →
        (∀ s ∈ Set.Ico 0 b, HasDerivAt (fun r ↦ w₂ r * f₂ r) 0 s) →
        f₁ 0 = f₂ 0 → f₁ t = f₂ t := fun {f₁ f₂} hf₁ hf₂ hf0 ↦ by
      have h1 : w₁ t * f₁ t = w₁ 0 * f₁ 0 := eq_of_hasDerivAt_zero_Ico hf₁ t ht
      have h2 : w₂ t * f₂ t = w₂ 0 * f₂ 0 := eq_of_hasDerivAt_zero_Ico hf₂ t ht
      exact mul_left_cancel₀ hw₂_ne (by rw [← hw_eq, h1, hw₁0', hf0, ← hw₂0', ← h2, hw_eq])
    refine ⟨hcancel (fun s hs ↦ (hw₁ s hs).2.1) (fun s hs ↦ (hw₂ s hs).2.1) hv0,
      hcancel (fun s hs ↦ (hw₁ s hs).2.2.1) (fun s hs ↦ (hw₂ s hs).2.2.1) hvx, ?_,
      hcancel (fun s hs ↦ (hw₁ s hs).2.2.2.1) (fun s hs ↦ (hw₂ s hs).2.2.2.1) hh0⟩
    rw [hw_eq] at hwp_eq; exact mul_left_cancel₀ hw₂_ne hwp_eq
  · intro t ht; exact absurd (lt_of_le_of_lt ht.1 ht.2) hb

private lemma reduced_ode_tan_v_iff_tan_u {T : Set ℝ} {f_bar : ℝ} {u0 ux uy h0 : ℝ → ℝ} :
    (∀ t ∈ T, HasDerivAt u0 (-u0 t * ux t) t ∧
      HasDerivAt ux (-ux t ^ 2 + f_bar * uy t - f_bar ^ 2) t ∧
      HasDerivAt uy (-uy t * ux t) t ∧ HasDerivAt h0 (-h0 t * ux t) t) ↔
    (∀ t ∈ T, HasDerivAt u0 (-u0 t * ux t) t ∧ HasDerivAt (fun s ↦ -uy s) (-(-uy t) * ux t) t ∧
      HasDerivAt ux (-f_bar * (-uy t) - ux t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt h0 (-h0 t * ux t) t) := by
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · exact ⟨h1, by convert h3.neg using 1; ring, by convert h2 using 1; ring, h4⟩
  · have hn := h2.neg
    have heq : (-fun s ↦ -uy s) = uy := by ext s; simp
    rw [heq] at hn; exact ⟨h1, by convert h3 using 1; ring, by convert hn using 1; ring, h4⟩

/-- **Uniqueness for Condition IV** ( with ):
on `[0, π / (2 * |f_bar|))`, any solution of the reduced ODE system
with Condition IV initial data `(0, 0, 0, h₀)` agrees with the closed-form Condition IV
solution . -/
theorem condIV_unique_of_ode {f_bar h₀ : ℝ} (hf : f_bar ≠ 0)
    {vTilde0 vTildeX vTildeY hTilde0 : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t)
    (hv0 : vTilde0 0 = 0) (hvx : vTildeX 0 = 0) (hvy : vTildeY 0 = 0) (hh0 : hTilde0 0 = h₀) :
    ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      vTilde0 t = 0 ∧ vTildeX t = 0 ∧
      vTildeY t = -f_bar * Real.tan (f_bar * t) ∧ hTilde0 t = h₀ * sec (f_bar * t) :=
  reduced_ode_tan_u_eq_of_ic hode
    (fun t ht ↦ (anticyclonic_vor_a_i (F := 1) hf).2.2.2 t
      (ico_half_pi_div_abs_subset_cos_ne_zero hf ht))
    hv0 hvx (by simp [hvy]) (by simp [hh0])

/-- **Uniqueness for Condition V** ( with ):
on `[0, π / (2 * |f_bar|))`, any solution of the reduced ODE system
with Condition V initial data `(0, -f_bar, f_bar, h₀)` agrees with the closed-form Condition V
solution coefficients . -/
theorem condV_unique_of_ode {f_bar h₀ : ℝ} (hf : f_bar ≠ 0)
    {vTilde0 vTildeX vTildeY hTilde0 : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      HasDerivAt vTilde0 (-vTilde0 t * vTildeY t) t ∧
      HasDerivAt vTildeX (-vTildeX t * vTildeY t) t ∧
      HasDerivAt vTildeY (-f_bar * vTildeX t - vTildeY t ^ 2 - f_bar ^ 2) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * vTildeY t) t)
    (hv0 : vTilde0 0 = 0) (hvx : vTildeX 0 = -f_bar) (hvy : vTildeY 0 = f_bar)
    (hh0 : hTilde0 0 = h₀) :
    ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      vTilde0 t = 0 ∧
      vTildeX t = -deriv (fun s ↦ Real.tan (f_bar * s)) t + deriv (fun s ↦ sec (f_bar * s)) t ∧
      vTildeY t = f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t) ∧
      hTilde0 t = (h₀ / f_bar) *
        (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) := by
  have hcos0 : Real.cos (f_bar * 0) ≠ 0 := by simp
  refine reduced_ode_tan_u_eq_of_ic hode
    (fun t ht ↦ (anticyclonic_vor_a_ii (F := 1) hf).2.2.2 t
      (ico_half_pi_div_abs_subset_cos_ne_zero hf ht)) hv0 ?_ ?_ ?_
  · simp [hvx, deriv_tan_mul f_bar 0 hcos0, deriv_sec_mul f_bar 0 hcos0]
  · simp [hvy]
  · simp only [hh0, deriv_tan_mul f_bar 0 hcos0, deriv_sec_mul f_bar 0 hcos0,
      mul_zero, sec_zero, Real.tan_zero]
    field_simp [hf]; ring

/-- **Uniqueness for Condition VI** ( with ):
on `[0, π / (2 * |f_bar|))`, any solution of the reduced ODE system
with Condition VI initial data `(0, 0, 0, h₀)` agrees with the closed-form Condition VI
solution . -/
theorem condVI_unique_of_ode {f_bar h₀ : ℝ} (hf : f_bar ≠ 0)
    {uTilde0 uTildeX uTildeY hTilde0 : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t)
    (hu0 : uTilde0 0 = 0) (hux : uTildeX 0 = 0) (huy : uTildeY 0 = 0) (hh0 : hTilde0 0 = h₀) :
    ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      uTilde0 t = 0 ∧ uTildeX t = -f_bar * Real.tan (f_bar * t) ∧
      uTildeY t = 0 ∧ hTilde0 t = h₀ * sec (f_bar * t) := fun t ht ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := condIV_unique_of_ode hf (reduced_ode_tan_v_iff_tan_u.mp hode)
    hu0 (by simp [huy]) hux hh0 t ht
  exact ⟨h1, h3, by linarith, h4⟩

/-- **Uniqueness for Condition VII** ( with ):
on `[0, π / (2 * |f_bar|))`, any solution of the reduced ODE system
with Condition VII initial data `(0, f_bar, f_bar, h₀)` agrees with the closed-form Condition VII
solution coefficients . -/
theorem condVII_unique_of_ode {f_bar h₀ : ℝ} (hf : f_bar ≠ 0)
    {uTilde0 uTildeX uTildeY hTilde0 : ℝ → ℝ}
    (hode : ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      HasDerivAt uTilde0 (-uTilde0 t * uTildeX t) t ∧
      HasDerivAt uTildeX (-uTildeX t ^ 2 + f_bar * uTildeY t - f_bar ^ 2) t ∧
      HasDerivAt uTildeY (-uTildeY t * uTildeX t) t ∧
      HasDerivAt hTilde0 (-hTilde0 t * uTildeX t) t)
    (hu0 : uTilde0 0 = 0) (hux : uTildeX 0 = f_bar) (huy : uTildeY 0 = f_bar)
    (hh0 : hTilde0 0 = h₀) :
    ∀ t ∈ Set.Ico 0 (Real.pi / (2 * |f_bar|)),
      uTilde0 t = 0 ∧
      uTildeX t = f_bar * sec (f_bar * t) - f_bar * Real.tan (f_bar * t) ∧
      uTildeY t = deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t ∧
      hTilde0 t = (h₀ / f_bar) *
        (deriv (fun s ↦ Real.tan (f_bar * s)) t - deriv (fun s ↦ sec (f_bar * s)) t) :=
  fun t ht ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := condV_unique_of_ode hf (reduced_ode_tan_v_iff_tan_u.mp hode)
      hu0 (by simp [huy]) hux hh0 t ht
    exact ⟨h1, h3, by linarith, h4⟩

end Papers.arxiv_2301_02957
