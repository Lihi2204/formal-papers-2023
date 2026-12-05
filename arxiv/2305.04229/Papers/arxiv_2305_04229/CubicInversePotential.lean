module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_04229.GeneralAnsatz
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cubic Inverse Potential `V(r) = -k/r - B/r³` and Generalized LRL Vector

Formalization of Section 4.3 (`Marek_main5.tex:673-828`) of
Batic, Nowakowski, and Abdelhaq, *"New vistas on the Laplace–Runge–Lenz vector"*
(`arXiv:2305.04229`), using standard Lean axioms: effective potential extrema and cases 1–3,
cubic turning points and Vieta parametrization, Riccati ansatz and elliptic solutions `(h₁, h₂)`
and `(g₁, g₂)`, LRL modulus `‖𝒜‖ = ℓ` and conservation, Jacobi elliptic trajectory `r(φ)`, and
formal refutations with sharp repairs for Section 4.3 errata (`L705`, `L721-725`/`816-825`, `L727`,
`L771`, `L785`, `L794`, `L803`).

Source correspondence (`Marek_main5.tex`): `\label{tukaj}`, `\label{figure4}`.
-/

public section

namespace Papers.arxiv_2305_04229

open Filter Set Topology
open scoped InnerProductSpace Real Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Potential, Extrema, and Cases 1–3 (`Marek_main5.tex:676-704`) -/

/-- Inverse-cubic perturbed Kepler potential `V(r) = -k/r - B/r³`. -/
noncomputable def V_cubicInv (k B r : ℝ) : ℝ := -k / r - B / r ^ 3
theorem V_cubicInv_def : V_cubicInv = fun k B r ↦ -k / r - B / r ^ 3 := by rfl
@[simp, grind =] theorem V_cubicInv_apply (k B r : ℝ) :
    V_cubicInv k B r = -k / r - B / r ^ 3 := by rfl

/-- Effective potential `(676)`: `V_eff(r) = ℓ²/(2r²) - k/r - B/r³`. -/
noncomputable def V_eff_cubicInv (ℓ k B r : ℝ) : ℝ := ℓ ^ 2 / (2 * r ^ 2) - k / r - B / r ^ 3
theorem V_eff_cubicInv_def :
    V_eff_cubicInv = fun ℓ k B r ↦ ℓ ^ 2 / (2 * r ^ 2) - k / r - B / r ^ 3 := by rfl
@[simp, grind =] theorem V_eff_cubicInv_apply (ℓ k B r : ℝ) :
    V_eff_cubicInv ℓ k B r = ℓ ^ 2 / (2 * r ^ 2) - k / r - B / r ^ 3 := by rfl

/-- First derivative of `V_eff_cubicInv`: `(k r² - ℓ² r + 3 B) / r⁴`. -/
noncomputable def V_eff'_cubicInv (ℓ k B r : ℝ) : ℝ := (k * r ^ 2 - ℓ ^ 2 * r + 3 * B) / r ^ 4
theorem V_eff'_cubicInv_def :
    V_eff'_cubicInv = fun ℓ k B r ↦ (k * r ^ 2 - ℓ ^ 2 * r + 3 * B) / r ^ 4 := by rfl
@[simp, grind =] theorem V_eff'_cubicInv_apply (ℓ k B r : ℝ) :
    V_eff'_cubicInv ℓ k B r = (k * r ^ 2 - ℓ ^ 2 * r + 3 * B) / r ^ 4 := by rfl

/-- Second derivative of `V_eff_cubicInv`: `(-2 k r² + 3 ℓ² r - 12 B) / r⁵`. -/
noncomputable def V_eff''_cubicInv (ℓ k B r : ℝ) : ℝ :=
  (-2 * k * r ^ 2 + 3 * ℓ ^ 2 * r - 12 * B) / r ^ 5
theorem V_eff''_cubicInv_def : V_eff''_cubicInv = fun ℓ k B r ↦
    (-2 * k * r ^ 2 + 3 * ℓ ^ 2 * r - 12 * B) / r ^ 5 := by rfl
@[simp, grind =] theorem V_eff''_cubicInv_apply (ℓ k B r : ℝ) :
    V_eff''_cubicInv ℓ k B r = (-2 * k * r ^ 2 + 3 * ℓ ^ 2 * r - 12 * B) / r ^ 5 := by rfl

/-- Dimensionless parameter `(685)`: `α = ℓ⁴ / (12 k B)`. -/
noncomputable def alpha_cubicInv (ℓ k B : ℝ) : ℝ := ℓ ^ 4 / (12 * k * B)
theorem alpha_cubicInv_def : alpha_cubicInv = fun ℓ k B ↦ ℓ ^ 4 / (12 * k * B) := by rfl
@[simp, grind =] theorem alpha_cubicInv_apply (ℓ k B : ℝ) :
    alpha_cubicInv ℓ k B = ℓ ^ 4 / (12 * k * B) := by rfl

/-- Inner extremum `(680)`: `(ℓ² - √(ℓ⁴ - 12 k B)) / (2 k)`. -/
noncomputable def rMax_cubicInv (ℓ k B : ℝ) : ℝ := (ℓ ^ 2 - √(ℓ ^ 4 - 12 * k * B)) / (2 * k)
theorem rMax_cubicInv_def :
    rMax_cubicInv = fun ℓ k B ↦ (ℓ ^ 2 - √(ℓ ^ 4 - 12 * k * B)) / (2 * k) := by rfl
@[simp, grind =] theorem rMax_cubicInv_apply (ℓ k B : ℝ) :
    rMax_cubicInv ℓ k B = (ℓ ^ 2 - √(ℓ ^ 4 - 12 * k * B)) / (2 * k) := by rfl

/-- Outer extremum `(681)`: `(ℓ² + √(ℓ⁴ - 12 k B)) / (2 k)`. -/
noncomputable def rMin_cubicInv (ℓ k B : ℝ) : ℝ := (ℓ ^ 2 + √(ℓ ^ 4 - 12 * k * B)) / (2 * k)
theorem rMin_cubicInv_def :
    rMin_cubicInv = fun ℓ k B ↦ (ℓ ^ 2 + √(ℓ ^ 4 - 12 * k * B)) / (2 * k) := by rfl
@[simp, grind =] theorem rMin_cubicInv_apply (ℓ k B : ℝ) :
    rMin_cubicInv ℓ k B = (ℓ ^ 2 + √(ℓ ^ 4 - 12 * k * B)) / (2 * k) := by rfl

/-- Outer zero `(694)` of `V_eff_cubicInv` for `α > 4/3`. -/
noncomputable def rI_cubicInv (ℓ k B : ℝ) : ℝ :=
  ℓ ^ 2 / (4 * k) * (1 + √(1 - 4 / (3 * alpha_cubicInv ℓ k B)))
theorem rI_cubicInv_def : rI_cubicInv = fun ℓ k B ↦
    ℓ ^ 2 / (4 * k) * (1 + √(1 - 4 / (3 * alpha_cubicInv ℓ k B))) := by rfl
@[simp, grind =] theorem rI_cubicInv_apply (ℓ k B : ℝ) :
    rI_cubicInv ℓ k B = ℓ ^ 2 / (4 * k) * (1 + √(1 - 4 / (3 * alpha_cubicInv ℓ k B))) := by rfl

/-- Inner zero `(694)` of `V_eff_cubicInv` for `α > 4/3`. -/
noncomputable def rII_cubicInv (ℓ k B : ℝ) : ℝ :=
  ℓ ^ 2 / (4 * k) * (1 - √(1 - 4 / (3 * alpha_cubicInv ℓ k B)))
theorem rII_cubicInv_def : rII_cubicInv = fun ℓ k B ↦
    ℓ ^ 2 / (4 * k) * (1 - √(1 - 4 / (3 * alpha_cubicInv ℓ k B))) := by rfl
@[simp, grind =] theorem rII_cubicInv_apply (ℓ k B : ℝ) : rII_cubicInv ℓ k B =
    ℓ ^ 2 / (4 * k) * (1 - √(1 - 4 / (3 * alpha_cubicInv ℓ k B))) := by rfl

theorem V_eff_cubicInv_eq_effectivePotential (ℓ k B r : ℝ) :
    V_eff_cubicInv ℓ k B r = effectivePotential 1 ℓ (V_cubicInv k B) r := by
  rw [V_eff_cubicInv_apply, effectivePotential_apply, V_cubicInv_apply]; ring

private lemma hasDerivAt_const_div_pow_ci (c : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ c / ρ ^ n) (-(n : ℝ) * c / r ^ (n + 1)) r := by
  refine ((((hasDerivAt_pow n r).inv (pow_ne_zero n hr)).const_mul c).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ (div_eq_mul_inv c (ρ ^ n)).symm)).congr_deriv ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp [hr, pow_ne_zero m hr]

theorem hasDerivAt_V_cubicInv {k B r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_cubicInv k B) (k / r ^ 2 + 3 * B / r ^ 4) r := by
  refine (((hasDerivAt_const_div_pow_ci (-k) 1 hr).sub
    (hasDerivAt_const_div_pow_ci B 3 hr)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [V_cubicInv_apply])).congr_deriv ?_
  simp only [Nat.cast_one, Nat.cast_ofNat]; field_simp [hr]; ring

theorem hasDerivAt_V_eff_cubicInv {ℓ k B r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B r) r := by
  refine (((hasDerivAt_const_div_pow_ci (ℓ ^ 2 / 2) 2 hr).add
    (hasDerivAt_V_cubicInv (k := k) (B := B) hr)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [V_eff_cubicInv_apply, V_cubicInv_apply]; ring)).congr_deriv ?_
  simp only [Nat.cast_ofNat, V_eff'_cubicInv_apply]; field_simp [hr]; ring

theorem hasDerivAt_V_eff'_cubicInv {ℓ k B r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff'_cubicInv ℓ k B) (V_eff''_cubicInv ℓ k B r) r := by
  refine ((((hasDerivAt_const_div_pow_ci k 2 hr).sub
    (hasDerivAt_const_div_pow_ci (ℓ ^ 2) 3 hr)).add
    (hasDerivAt_const_div_pow_ci (3 * B) 4 hr)).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [V_eff'_cubicInv_apply]; field_simp)).congr_deriv ?_
  simp only [Nat.cast_ofNat, V_eff''_cubicInv_apply]; field_simp [hr]; ring

theorem tendsto_V_eff_cubicInv_atTop (ℓ k B : ℝ) :
    Tendsto (V_eff_cubicInv ℓ k B) atTop (𝓝 0) := by
  have hi : ∀ (c : ℝ) (n : ℕ), n ≠ 0 → Tendsto (fun r : ℝ ↦ c / r ^ n) atTop (𝓝 0) :=
    fun c n hn ↦ by simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)
  rw [show V_eff_cubicInv ℓ k B = fun r ↦ (ℓ ^ 2 / 2) / r ^ 2 - k / r ^ 1 - B / r ^ 3 by
    ext r; rw [V_eff_cubicInv_apply, pow_one]; ring]
  simpa using ((hi (ℓ ^ 2 / 2) 2 two_ne_zero).sub (hi k 1 one_ne_zero)).sub (hi B 3 (by decide))

private lemma discr_extrema_pos {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) : 0 < ℓ ^ 4 - 12 * k * B := by
  rw [alpha_cubicInv_apply, one_lt_div (by positivity)] at hα; linarith

theorem rMax_cubicInv_pos {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) : 0 < rMax_cubicInv ℓ k B := by
  have hlt := Real.sqrt_lt_sqrt (discr_extrema_pos hk hB hα).le
    (show ℓ ^ 4 - 12 * k * B < (ℓ ^ 2) ^ 2 by nlinarith)
  rw [Real.sqrt_sq (sq_nonneg ℓ)] at hlt
  rw [rMax_cubicInv_apply]; exact div_pos (sub_pos.mpr hlt) (by linarith)

theorem rMax_lt_rMin_cubicInv {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) : rMax_cubicInv ℓ k B < rMin_cubicInv ℓ k B := by
  have hs : 0 < √(ℓ ^ 4 - 12 * k * B) := Real.sqrt_pos.mpr (discr_extrema_pos hk hB hα)
  rw [rMax_cubicInv_apply, rMin_cubicInv_apply, div_lt_div_iff_of_pos_right (by linarith)]; linarith

theorem V_eff'_cubicInv_eq_factored {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) {r : ℝ} (hr : r ≠ 0) :
    V_eff'_cubicInv ℓ k B r =
      k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B) / r ^ 4 := by
  rw [V_eff'_cubicInv_apply, rMin_cubicInv_apply, rMax_cubicInv_apply]
  set S := √(ℓ ^ 4 - 12 * k * B)
  have hS : S ^ 2 = ℓ ^ 4 - 12 * k * B := Real.sq_sqrt (discr_extrema_pos hk hB hα).le
  field_simp [hk.ne', hr]; linear_combination hS

theorem V_eff'_cubicInv_extremum_zero {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    V_eff'_cubicInv ℓ k B (rMax_cubicInv ℓ k B) = 0 ∧
      V_eff'_cubicInv ℓ k B (rMin_cubicInv ℓ k B) = 0 := by
  have hm := rMax_cubicInv_pos hk hB hα
  have hM := hm.trans (rMax_lt_rMin_cubicInv hk hB hα)
  exact ⟨by rw [V_eff'_cubicInv_eq_factored hk hB hα hm.ne', sub_self, mul_zero, zero_div],
    by rw [V_eff'_cubicInv_eq_factored hk hB hα hM.ne', sub_self, mul_zero, zero_mul, zero_div]⟩

private lemma continuousOn_V_eff_pos {ℓ k B : ℝ} {s : Set ℝ} (hs : ∀ r ∈ s, r ≠ 0) :
    ContinuousOn (V_eff_cubicInv ℓ k B) s := fun r hr ↦
  (hasDerivAt_V_eff_cubicInv (hs r hr)).continuousAt.continuousWithinAt

theorem strictMonoOn_V_eff_cubicInv_left {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    StrictMonoOn (V_eff_cubicInv ℓ k B) (Ioc 0 (rMax_cubicInv ℓ k B)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (continuousOn_V_eff_pos fun _ hr ↦ hr.1.ne') fun r hr ↦ ?_
  rw [interior_Ioc, mem_Ioo] at hr; have hm := rMax_lt_rMin_cubicInv hk hB hα
  rw [(hasDerivAt_V_eff_cubicInv hr.1.ne').deriv, V_eff'_cubicInv_eq_factored hk hB hα hr.1.ne']
  exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (by linarith [hr.2, hm]))
    (by linarith [hr.2])) (pow_pos hr.1 4)

theorem strictAntiOn_V_eff_cubicInv_mid {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    StrictAntiOn (V_eff_cubicInv ℓ k B) (Icc (rMax_cubicInv ℓ k B) (rMin_cubicInv ℓ k B)) := by
  have hm := rMax_cubicInv_pos hk hB hα
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_V_eff_pos fun _ hr ↦ (hm.trans_le hr.1).ne') fun r hr ↦ ?_
  rw [interior_Icc, mem_Ioo] at hr; have hrp : 0 < r := hm.trans hr.1
  rw [(hasDerivAt_V_eff_cubicInv hrp.ne').deriv, V_eff'_cubicInv_eq_factored hk hB hα hrp.ne']
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (by linarith [hr.2]))
    (by linarith [hr.1])) (pow_pos hrp 4)

theorem strictMonoOn_V_eff_cubicInv_right {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    StrictMonoOn (V_eff_cubicInv ℓ k B) (Ici (rMin_cubicInv ℓ k B)) := by
  have hM := (rMax_cubicInv_pos hk hB hα).trans (rMax_lt_rMin_cubicInv hk hB hα)
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_V_eff_pos fun _ hr ↦ (hM.trans_le hr).ne') fun r hr ↦ ?_
  rw [interior_Ici, mem_Ioi] at hr; have hrp : 0 < r := hM.trans hr
  have hm := rMax_lt_rMin_cubicInv hk hB hα
  rw [(hasDerivAt_V_eff_cubicInv hrp.ne').deriv, V_eff'_cubicInv_eq_factored hk hB hα hrp.ne']
  exact div_pos (mul_pos (mul_pos hk (by linarith)) (by linarith)) (pow_pos hrp 4)

private lemma V_eff_extremum_val {ℓ k B sgn r : ℝ} (hk : 0 < k) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hα : 1 < alpha_cubicInv ℓ k B) (hsgn : sgn = 1 ∨ sgn = -1)
    (hr : r = (ℓ ^ 2 - sgn * √(ℓ ^ 4 - 12 * k * B)) / (2 * k)) :
    V_eff_cubicInv ℓ k B r =
      (ℓ ^ 6 - 18 * k * B * ℓ ^ 2 + sgn * √((ℓ ^ 4 - 12 * k * B) ^ 3)) / (108 * B ^ 2) ∧
    V_eff_cubicInv ℓ k B r = (ℓ ^ 6 / (108 * B ^ 2)) *
      (1 - 3 / (2 * alpha_cubicInv ℓ k B) + sgn * √((1 - 1 / alpha_cubicInv ℓ k B) ^ 3)) := by
  have hd := discr_extrema_pos hk hB hα; set S := √(ℓ ^ 4 - 12 * k * B)
  have hS2 : S ^ 2 = ℓ ^ 4 - 12 * k * B := Real.sq_sqrt hd.le
  have hS3 : S ^ 3 = (ℓ ^ 4 - 12 * k * B) * S := by rw [pow_succ, hS2]
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn3 : sgn ^ 3 = sgn := by rcases hsgn with rfl | rfl <;> norm_num
  have hr_eq : r = ((ℓ ^ 2 + sgn * S) / (6 * B))⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [hr]; field_simp [hk.ne', hB.ne']; ring_nf; simp only [hS2, hsgn2]; ring)
  have h1 : V_eff_cubicInv ℓ k B r =
      (ℓ ^ 6 - 18 * k * B * ℓ ^ 2 + sgn * (ℓ ^ 4 - 12 * k * B) * S) / (108 * B ^ 2) := by
    rw [V_eff_cubicInv_apply, hr_eq]; simp only [inv_pow, div_inv_eq_mul]
    field_simp [hB.ne']; ring_nf; simp only [hS3, hsgn3]; ring
  have hc1 : √((ℓ ^ 4 - 12 * k * B) ^ 3) = (ℓ ^ 4 - 12 * k * B) * S := by
    rw [show (ℓ ^ 4 - 12 * k * B) ^ 3 = (ℓ ^ 4 - 12 * k * B) ^ 2 * (ℓ ^ 4 - 12 * k * B) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  have hc2 : √((1 - 1 / alpha_cubicInv ℓ k B) ^ 3) = (ℓ ^ 4 - 12 * k * B) * S / ℓ ^ 6 := by
    rw [alpha_cubicInv_apply, show 1 - 1 / (ℓ ^ 4 / (12 * k * B)) =
        (ℓ ^ 4 - 12 * k * B) / ℓ ^ 4 by field_simp [hℓ.ne'],
      div_pow, show (ℓ ^ 4) ^ 3 = (ℓ ^ 6) ^ 2 by ring, Real.sqrt_div (pow_nonneg hd.le 3),
      Real.sqrt_sq (by positivity), hc1]
  have h1' : V_eff_cubicInv ℓ k B r =
      (ℓ ^ 6 - 18 * k * B * ℓ ^ 2 + sgn * √((ℓ ^ 4 - 12 * k * B) ^ 3)) / (108 * B ^ 2) := by
    rw [hc1, h1]; ring
  refine ⟨h1', ?_⟩
  rw [h1', hc1, hc2, alpha_cubicInv_apply]; field_simp [hk.ne', hB.ne', hℓ.ne']; ring

theorem V_eff_rMax_cubicInv_eq {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) =
      (ℓ ^ 6 - 18 * k * B * ℓ ^ 2 + √((ℓ ^ 4 - 12 * k * B) ^ 3)) / (108 * B ^ 2) ∧
    V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) = (ℓ ^ 6 / (108 * B ^ 2)) *
      (1 - 3 / (2 * alpha_cubicInv ℓ k B) + √((1 - 1 / alpha_cubicInv ℓ k B) ^ 3)) := by
  simpa using V_eff_extremum_val hk hB hℓ hα (Or.inl rfl) (by simp)

theorem V_eff_rMin_cubicInv_eq {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hα : 1 < alpha_cubicInv ℓ k B) :
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) =
      (ℓ ^ 6 - 18 * k * B * ℓ ^ 2 - √((ℓ ^ 4 - 12 * k * B) ^ 3)) / (108 * B ^ 2) ∧
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) = (ℓ ^ 6 / (108 * B ^ 2)) *
      (1 - 3 / (2 * alpha_cubicInv ℓ k B) - √((1 - 1 / alpha_cubicInv ℓ k B) ^ 3)) := by
  have hr : rMin_cubicInv ℓ k B = (ℓ ^ 2 - (-1) * √(ℓ ^ 4 - 12 * k * B)) / (2 * k) := by
    rw [rMin_cubicInv_apply]; ring
  simpa [sub_eq_add_neg, neg_one_mul] using V_eff_extremum_val hk hB hℓ hα (Or.inr rfl) hr

private lemma lt_zero_of_strictMonoOn_atTop {f : ℝ → ℝ} {s : Set ℝ} {r : ℝ}
    (hf : StrictMonoOn f s) (ht : Tendsto f atTop (𝓝 0)) (hs : ∀ x, r ≤ x → x ∈ s) :
    f r < 0 := by
  have h1 := hf (hs r le_rfl) (hs (r + 1) (by linarith)) (by linarith)
  have hlim : f (r + 1) ≤ 0 := ge_of_tendsto ht ((eventually_ge_atTop (r + 1)).mono fun x hx ↦
    hf.monotoneOn (hs (r + 1) (by linarith)) (hs x (by linarith)) hx)
  linarith

theorem V_eff_rMin_lt_zero {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B) : V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < 0 :=
  lt_zero_of_strictMonoOn_atTop (strictMonoOn_V_eff_cubicInv_right hk hB hα)
    (tendsto_V_eff_cubicInv_atTop ℓ k B) fun _ hx ↦ hx

theorem cubicInv_case1 {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα1 : 1 < alpha_cubicInv ℓ k B) (hα2 : alpha_cubicInv ℓ k B < 4 / 3) :
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) ∧
      V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) < 0 ∧
      ∀ r, 0 < r → V_eff_cubicInv ℓ k B r < 0 := by
  have hm := rMax_lt_rMin_cubicInv hk hB hα1
  have hlt := (strictAntiOn_V_eff_cubicInv_mid hk hB hα1) (left_mem_Icc.mpr hm.le)
    (right_mem_Icc.mpr hm.le) hm
  have hneg : ∀ r, 0 < r → V_eff_cubicInv ℓ k B r < 0 := fun r hr ↦ by
    rw [alpha_cubicInv_apply, div_lt_div_iff₀ (by positivity) (by norm_num)] at hα2
    have hq : 0 < k * r ^ 2 - ℓ ^ 2 / 2 * r + B := by nlinarith [sq_nonneg (4 * k * r - ℓ ^ 2)]
    rw [V_eff_cubicInv_apply, show ℓ ^ 2 / (2 * r ^ 2) - k / r - B / r ^ 3 =
        -(k * r ^ 2 - ℓ ^ 2 / 2 * r + B) / r ^ 3 by field_simp [hr.ne']; ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (pow_pos hr 3)
  exact ⟨hlt, hneg _ (rMax_cubicInv_pos hk hB hα1), hneg⟩

theorem cubicInv_case2 {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : alpha_cubicInv ℓ k B < 1) :
    (∀ r, 0 < r → 0 < V_eff'_cubicInv ℓ k B r) ∧ StrictMonoOn (V_eff_cubicInv ℓ k B) (Ioi 0) ∧
      (∀ r, 0 < r → V_eff_cubicInv ℓ k B r < 0) ∧ Tendsto (V_eff_cubicInv ℓ k B) atTop (𝓝 0) := by
  rw [alpha_cubicInv_apply, div_lt_one (by positivity)] at hα
  have hp : ∀ r, 0 < r → 0 < V_eff'_cubicInv ℓ k B r := fun r hr ↦ by
    rw [V_eff'_cubicInv_apply]
    exact div_pos (by nlinarith [sq_nonneg (2 * k * r - ℓ ^ 2)]) (pow_pos hr 4)
  have hmono : StrictMonoOn (V_eff_cubicInv ℓ k B) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi _) (continuousOn_V_eff_pos fun _ hr ↦ hr.ne')
      fun r hr ↦ by
        rw [interior_Ioi, mem_Ioi] at hr
        rw [(hasDerivAt_V_eff_cubicInv hr.ne').deriv]; exact hp r hr
  exact ⟨hp, hmono, fun r hr ↦ lt_zero_of_strictMonoOn_atTop hmono
    (tendsto_V_eff_cubicInv_atTop ℓ k B) fun _ hx ↦ hr.trans_le hx,
    tendsto_V_eff_cubicInv_atTop ℓ k B⟩

theorem cubicInv_case3 {ℓ k B : ℝ} (hk : 0 < k) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hα : 4 / 3 < alpha_cubicInv ℓ k B) :
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < 0 ∧
      0 < V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) ∧
      0 < rII_cubicInv ℓ k B ∧ rII_cubicInv ℓ k B < rMax_cubicInv ℓ k B ∧
      rMax_cubicInv ℓ k B < rI_cubicInv ℓ k B ∧ rI_cubicInv ℓ k B < rMin_cubicInv ℓ k B ∧
      ∀ r, 0 < r →
        (V_eff_cubicInv ℓ k B r = 0 ↔ r = rI_cubicInv ℓ k B ∨ r = rII_cubicInv ℓ k B) := by
  have hα1 : 1 < alpha_cubicInv ℓ k B := by linarith
  have hu : 0 < 1 - 4 / (3 * alpha_cubicInv ℓ k B) := by
    rw [sub_pos, div_lt_one (by rw [alpha_cubicInv_apply]; positivity)]; linarith
  have hus : √(1 - 4 / (3 * alpha_cubicInv ℓ k B)) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hu.le (sub_lt_self 1 (by rw [alpha_cubicInv_apply]; positivity))
  have hII0 : 0 < rII_cubicInv ℓ k B := by
    rw [rII_cubicInv_apply]; exact mul_pos (by positivity) (by linarith)
  have hIII : rII_cubicInv ℓ k B < rI_cubicInv ℓ k B := by
    rw [rII_cubicInv_apply, rI_cubicInv_apply]
    exact mul_lt_mul_of_pos_left (by linarith [Real.sqrt_pos.mpr hu]) (by positivity)
  have hzeros : ∀ r, 0 < r →
      (V_eff_cubicInv ℓ k B r = 0 ↔ r = rI_cubicInv ℓ k B ∨ r = rII_cubicInv ℓ k B) := by
    intro r hr; set R := √(1 - 4 / (3 * alpha_cubicInv ℓ k B))
    have hR2 : R ^ 2 = 1 - 4 / (3 * alpha_cubicInv ℓ k B) := Real.sq_sqrt hu.le
    have hfac : k * r ^ 2 - ℓ ^ 2 / 2 * r + B =
        k * (r - rI_cubicInv ℓ k B) * (r - rII_cubicInv ℓ k B) := by
      rw [rI_cubicInv_apply, rII_cubicInv_apply]
      change k * r ^ 2 - ℓ ^ 2 / 2 * r + B =
        k * (r - ℓ ^ 2 / (4 * k) * (1 + R)) * (r - ℓ ^ 2 / (4 * k) * (1 - R))
      field_simp [hk.ne', hℓ.ne']; ring_nf; rw [hR2, alpha_cubicInv_apply]
      field_simp [hk.ne', hB.ne', hℓ.ne']; ring
    rw [V_eff_cubicInv_apply, show ℓ ^ 2 / (2 * r ^ 2) - k / r - B / r ^ 3 =
        -(k * r ^ 2 - ℓ ^ 2 / 2 * r + B) / r ^ 3 by field_simp [hr.ne']; ring, hfac]
    simp [hk.ne', hr.ne', sub_eq_zero]
  have hmax0 : 0 < V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) := by
    rw [(V_eff_rMax_cubicInv_eq hk hB hℓ hα1).2]; set u := 1 / alpha_cubicInv ℓ k B
    have hu_pos : 0 < u := by dsimp [u]; rw [alpha_cubicInv_apply]; positivity
    have hu_hi : u < 3 / 4 := by
      dsimp [u]; rw [one_div, inv_lt_iff_one_lt_mul₀ (by linarith)]; linarith
    have hsq : |3 * u / 2 - 1| < √((1 - u) ^ 3) := by
      rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_lt_sqrt (sq_nonneg _)
      nlinarith [mul_pos (sq_pos_of_pos hu_pos) (sub_pos.mpr hu_hi)]
    exact mul_pos (by positivity) (by
      have h32 : 3 / (2 * alpha_cubicInv ℓ k B) = 3 * u / 2 := by dsimp [u]; ring
      linarith [le_abs_self (3 * u / 2 - 1)])
  have hI_lt_min : rI_cubicInv ℓ k B < rMin_cubicInv ℓ k B := by
    by_contra! hle
    have hlt := lt_zero_of_strictMonoOn_atTop (strictMonoOn_V_eff_cubicInv_right hk hB hα1)
      (tendsto_V_eff_cubicInv_atTop ℓ k B) fun _ hx ↦ hle.trans hx
    linarith [(hzeros _ (hII0.trans hIII)).mpr (Or.inl rfl)]
  have hmax_lt_I : rMax_cubicInv ℓ k B < rI_cubicInv ℓ k B := by
    by_contra! hle
    have h1 := (strictMonoOn_V_eff_cubicInv_left hk hB hα1) ⟨hII0, hIII.le.trans hle⟩
      ⟨hII0.trans hIII, hle⟩ hIII
    rw [(hzeros _ hII0).mpr (Or.inr rfl), (hzeros _ (hII0.trans hIII)).mpr (Or.inl rfl)] at h1
    exact lt_irrefl 0 h1
  have hII_lt_max : rII_cubicInv ℓ k B < rMax_cubicInv ℓ k B := by
    by_contra! hle
    have h1 := (strictAntiOn_V_eff_cubicInv_mid hk hB hα1) ⟨hle, hIII.le.trans hI_lt_min.le⟩
      ⟨hmax_lt_I.le, hI_lt_min.le⟩ hIII
    rw [(hzeros _ hII0).mpr (Or.inr rfl), (hzeros _ (hII0.trans hIII)).mpr (Or.inl rfl)] at h1
    exact lt_irrefl 0 h1
  exact ⟨V_eff_rMin_lt_zero hk hB hα1, hmax0, hII0, hII_lt_max, hmax_lt_I, hI_lt_min, hzeros⟩

/-! ### Section 2: Cubic Turning Points, Depressed Cubic, and Errata (`L705-725`, `L770-772`) -/

/-- Numerator cubic `(707)`: `Q(r) = 2 k r² - 2 |ℰ| r³ - ℓ² r + 2 B`. -/
noncomputable def Q_cubicInv (k ℓ B ℰ r : ℝ) : ℝ :=
  2 * k * r ^ 2 - 2 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + 2 * B
theorem Q_cubicInv_def :
    Q_cubicInv = fun k ℓ B ℰ r ↦ 2 * k * r ^ 2 - 2 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + 2 * B := by rfl
@[simp, grind =] theorem Q_cubicInv_apply (k ℓ B ℰ r : ℝ) :
    Q_cubicInv k ℓ B ℰ r = 2 * k * r ^ 2 - 2 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + 2 * B := by rfl

/-- Monic `Cubic ℝ` polynomial `(709)` whose roots are `r₀, r₁, r₂`. -/
noncomputable def cubicPoly_cubicInv (k ℓ B ℰ : ℝ) : Cubic ℝ :=
  ⟨1, -k / |ℰ|, ℓ ^ 2 / (2 * |ℰ|), -B / |ℰ|⟩
theorem cubicPoly_cubicInv_def :
    cubicPoly_cubicInv = fun k ℓ B ℰ ↦ ⟨1, -k / |ℰ|, ℓ ^ 2 / (2 * |ℰ|), -B / |ℰ|⟩ := by rfl
@[simp, grind =] theorem cubicPoly_cubicInv_apply (k ℓ B ℰ : ℝ) :
    cubicPoly_cubicInv k ℓ B ℰ = ⟨1, -k / |ℰ|, ℓ ^ 2 / (2 * |ℰ|), -B / |ℰ|⟩ := by rfl

/-- Depressed cubic parameter `p` `(716)`. -/
noncomputable def depressedP_cubicInv (k ℓ ℰ : ℝ) : ℝ :=
  (3 * |ℰ| * ℓ ^ 2 - 2 * k ^ 2) / (18 * ℰ ^ 2)
theorem depressedP_cubicInv_def :
    depressedP_cubicInv = fun k ℓ ℰ ↦ (3 * |ℰ| * ℓ ^ 2 - 2 * k ^ 2) / (18 * ℰ ^ 2) := by rfl
@[simp, grind =] theorem depressedP_cubicInv_apply (k ℓ ℰ : ℝ) :
    depressedP_cubicInv k ℓ ℰ = (3 * |ℰ| * ℓ ^ 2 - 2 * k ^ 2) / (18 * ℰ ^ 2) := by rfl

/-- Depressed cubic parameter `q` `(717)`. -/
noncomputable def depressedQ_cubicInv (k ℓ B ℰ : ℝ) : ℝ :=
  (9 * k * |ℰ| * ℓ ^ 2 - 54 * B * ℰ ^ 2 - 4 * k ^ 3) / (108 * |ℰ| ^ 3)
theorem depressedQ_cubicInv_def : depressedQ_cubicInv = fun k ℓ B ℰ ↦
    (9 * k * |ℰ| * ℓ ^ 2 - 54 * B * ℰ ^ 2 - 4 * k ^ 3) / (108 * |ℰ| ^ 3) := by rfl
@[simp, grind =] theorem depressedQ_cubicInv_apply (k ℓ B ℰ : ℝ) : depressedQ_cubicInv k ℓ B ℰ =
    (9 * k * |ℰ| * ℓ ^ 2 - 54 * B * ℰ ^ 2 - 4 * k ^ 3) / (108 * |ℰ| ^ 3) := by rfl

theorem energy_sub_V_eff_cubicInv {k ℓ B ℰ r : ℝ} (hE : ℰ < 0) (hr : r ≠ 0) :
    ℰ - V_eff_cubicInv ℓ k B r = Q_cubicInv k ℓ B ℰ r / (2 * r ^ 3) := by
  rw [V_eff_cubicInv_apply, Q_cubicInv_apply, abs_of_neg hE]; field_simp [hr]; ring

theorem Q_cubicInv_eq_eval {k ℓ B ℰ r : ℝ} (hE : ℰ ≠ 0) :
    Q_cubicInv k ℓ B ℰ r = -2 * |ℰ| * (cubicPoly_cubicInv k ℓ B ℰ).toPoly.eval r := by
  rw [Q_cubicInv_apply, cubicPoly_cubicInv_apply, Cubic.eval_toPoly]
  field_simp [abs_ne_zero.mpr hE]; ring

theorem cubicPoly_cubicInv_covariants (k ℓ B : ℝ) {ℰ : ℝ} (hE : ℰ ≠ 0) :
    let P := cubicPoly_cubicInv k ℓ B ℰ
    P.deltaZero = -9 * depressedP_cubicInv k ℓ ℰ ∧
      P.deltaOne = 54 * depressedQ_cubicInv k ℓ B ℰ ∧
      depressedQ_cubicInv k ℓ B ℰ ^ 2 + depressedP_cubicInv k ℓ ℰ ^ 3 = -P.discr / 108 := by
  intro P; have ha : |ℰ| ≠ 0 := abs_ne_zero.mpr hE
  have h0 : P.deltaZero = -9 * depressedP_cubicInv k ℓ ℰ := by
    dsimp [P]; rw [cubicPoly_cubicInv_apply, Cubic.deltaZero_mk, depressedP_cubicInv_apply,
      ← sq_abs ℰ]; field_simp [ha]; ring
  have h1 : P.deltaOne = 54 * depressedQ_cubicInv k ℓ B ℰ := by
    dsimp [P]; rw [cubicPoly_cubicInv_apply, Cubic.deltaOne_mk, depressedQ_cubicInv_apply,
      ← sq_abs ℰ]; field_simp [ha]; ring
  have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
  rw [show P.a = 1 by rfl, one_pow, mul_one, h0, h1] at hsyz
  exact ⟨h0, h1, by linear_combination hsyz / 2916⟩

private lemma cubicPoly_discr_neg_of_unique_pos {k ℓ B ℰ : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hE : ℰ < 0) (huniq : ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
      V_eff_cubicInv ℓ k B r₁ = ℰ → V_eff_cubicInv ℓ k B r₂ = ℰ → r₁ = r₂)
    (hder : ∀ r, 0 < r → V_eff_cubicInv ℓ k B r = ℰ → 0 < V_eff'_cubicInv ℓ k B r) :
    (cubicPoly_cubicInv k ℓ B ℰ).discr < 0 := by
  set P := cubicPoly_cubicInv k ℓ B ℰ
  have hPa : P.a = 1 := rfl
  have ha : 0 < P.a := by rw [hPa]; norm_num
  have hle0 : ∀ z ≤ 0, P.toPoly.eval z < 0 := fun z hz ↦ by
    dsimp [P]; rw [cubicPoly_cubicInv_apply, Cubic.eval_toPoly]
    have h1 : 1 * z ^ 3 ≤ 0 := by simpa using Odd.pow_nonpos (by decide) hz
    have h2 : (-k / |ℰ|) * z ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)) (sq_nonneg _)
    have h3 : (ℓ ^ 2 / (2 * |ℰ|)) * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hz
    have h4 : -B / |ℰ| < 0 := div_neg_of_neg_of_pos (by linarith) (abs_pos.mpr hE.ne)
    linarith
  by_contra! hdisc
  rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with hΔ0 | hΔpos
  · have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
    rw [← hΔ0, hPa] at hsyz
    have hnn : 0 ≤ 27 * (1 : ℝ) ^ 2 * P.discr := mul_nonneg (by norm_num) hdisc
    have hΔ1 : P.deltaOne = 0 := by nlinarith [sq_nonneg P.deltaOne]
    have hδ0 : P.b ^ 2 - 3 * P.a * P.c = 0 := by rw [← Cubic.deltaZero_def, ← hΔ0]
    have hδ1 : 2 * P.b ^ 3 - 9 * P.a * P.b * P.c + 27 * P.a ^ 2 * P.d = 0 := by
      rw [← Cubic.deltaOne_def, hΔ1]
    rw [hPa] at hδ0 hδ1
    have haE : 0 < |ℰ| := abs_pos.mpr hE.ne
    have hrel1 : 3 * |ℰ| * ℓ ^ 2 = 2 * k ^ 2 := by
      have ht := hδ0; change (-k / |ℰ|) ^ 2 - 3 * 1 * (ℓ ^ 2 / (2 * |ℰ|)) = 0 at ht
      field_simp [haE.ne'] at ht; linarith
    have hrel2 : 27 * B * |ℰ| ^ 2 = k ^ 3 := by
      have ht := hδ1
      change 2 * (-k / |ℰ|) ^ 3 - 9 * 1 * (-k / |ℰ|) * (ℓ ^ 2 / (2 * |ℰ|)) +
        27 * 1 ^ 2 * (-B / |ℰ|) = 0 at ht
      field_simp [haE.ne'] at ht; linear_combination -ht / 2 + 3 * k * hrel1 / 2
    set x := k / (3 * |ℰ|)
    have hx : 0 < x := by dsimp [x]; positivity
    have hQx : Q_cubicInv k ℓ B ℰ x = 0 := by
      rw [Q_cubicInv_apply]; dsimp [x]; field_simp [haE.ne']
      linear_combination 2 * hrel2 - 3 * k * hrel1
    have hVx : V_eff_cubicInv ℓ k B x = ℰ := by
      have hsub := energy_sub_V_eff_cubicInv (k := k) (ℓ := ℓ) (B := B) hE hx.ne'
      rw [hQx, zero_div] at hsub; linarith
    have hV'x : V_eff'_cubicInv ℓ k B x = 0 := by
      rw [V_eff'_cubicInv_apply, div_eq_zero_iff]; left
      dsimp [x]; field_simp [haE.ne']; linear_combination hrel2 - k * hrel1
    exact absurd (hder x hx hVx) (by rw [hV'x]; exact lt_irrefl 0)
  · have hpos_root : ∀ w, P.toPoly.eval w = 0 → 0 < w ∧ V_eff_cubicInv ℓ k B w = ℰ :=
      fun w hw ↦ by
        have hwp : 0 < w := lt_of_not_ge fun hle ↦ (hle0 w hle).ne hw
        have hQ : Q_cubicInv k ℓ B ℰ w = 0 := by rw [Q_cubicInv_eq_eval hE.ne, hw, mul_zero]
        have hsub := energy_sub_V_eff_cubicInv (k := k) (ℓ := ℓ) (B := B) hE hwp.ne'
        rw [hQ, zero_div] at hsub; exact ⟨hwp, by linarith⟩
    obtain ⟨hw1p, hw1V⟩ := hpos_root P.realRoot1 (Cubic.eval_toPoly_realRoot1 ha hdisc hΔpos)
    obtain ⟨hw2p, hw2V⟩ := hpos_root P.realRoot2 (Cubic.eval_toPoly_realRoot2 ha hdisc hΔpos)
    obtain ⟨hw3p, hw3V⟩ := hpos_root P.realRoot3 (Cubic.eval_toPoly_realRoot3 ha hdisc hΔpos)
    have he12 := huniq _ _ hw1p hw2p hw1V hw2V
    have he23 := huniq _ _ hw2p hw3p hw2V hw3V
    rcases hdisc.eq_or_lt with h0 | hgt
    · have hsyz := Cubic.twentySeven_mul_sq_mul_discr P; rw [← h0, mul_zero] at hsyz
      have hcube : 0 < 4 * P.deltaZero ^ 3 := by positivity
      have hne : P.deltaOne ≠ 0 := fun hz ↦ by rw [hz] at hsyz; linarith
      rcases hne.lt_or_gt with hneg | hpos1
      · exact (Cubic.realRoot1_eq_and_lt_of_discr_eq_zero_of_deltaOne_neg ha h0.symm hneg).2.ne
          he23
      · exact (Cubic.realRoot1_lt_and_eq_of_discr_eq_zero_of_deltaOne_pos ha h0.symm hpos1).1.ne
          he12
    · exact (Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hgt).ne he12

/-- Refutation for line 705: in Case 2 (`0 < α < 1`), `V_eff` is strictly increasing with at
most one positive turning point (`discr < 0`), so no bounded orbit exists. -/
theorem erratum_cubicInv_case2_no_turning_points {k ℓ B ℰ : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : alpha_cubicInv ℓ k B < 1) (hE : ℰ < 0) :
    (cubicPoly_cubicInv k ℓ B ℰ).discr < 0 ∧ ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
      V_eff_cubicInv ℓ k B r₁ = ℰ → V_eff_cubicInv ℓ k B r₂ = ℰ → r₁ = r₂ := by
  obtain ⟨hp, hmono, _⟩ := cubicInv_case2 (ℓ := ℓ) hk hB hα
  have huniq : ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
      V_eff_cubicInv ℓ k B r₁ = ℰ → V_eff_cubicInv ℓ k B r₂ = ℰ → r₁ = r₂ :=
    fun r₁ r₂ h1 h2 e1 e2 ↦ hmono.injOn h1 h2 (e1.trans e2.symm)
  exact ⟨cubicPoly_discr_neg_of_unique_pos hk hB hE huniq fun r hr _ ↦ hp r hr, huniq⟩

/-- Refutation for line 705: in Case 1 (`1 < α < 4/3`) with `V_eff(r_max) < ℰ < 0`,
`V_eff(r_max) < 0`, `V_eff(r) < ℰ` on `(0, r_min]`, only one positive root exists, and
`discr < 0`. -/
theorem erratum_cubicInv_case1_energy_gt_vmax {k ℓ B ℰ : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα1 : 1 < alpha_cubicInv ℓ k B) (hα2 : alpha_cubicInv ℓ k B < 4 / 3)
    (hmax : V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) < ℰ) (hE : ℰ < 0) :
    V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) < 0 ∧
      (cubicPoly_cubicInv k ℓ B ℰ).discr < 0 ∧
      (∀ r ∈ Ioc 0 (rMin_cubicInv ℓ k B), V_eff_cubicInv ℓ k B r < ℰ) ∧
      ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
        V_eff_cubicInv ℓ k B r₁ = ℰ → V_eff_cubicInv ℓ k B r₂ = ℰ → r₁ = r₂ := by
  have hle_min : ∀ r ∈ Ioc 0 (rMin_cubicInv ℓ k B), V_eff_cubicInv ℓ k B r < ℰ := fun r hr ↦ by
    rcases le_or_gt r (rMax_cubicInv ℓ k B) with hrm | hrm
    · exact ((strictMonoOn_V_eff_cubicInv_left hk hB hα1).monotoneOn
        ⟨hr.1, hrm⟩ ⟨rMax_cubicInv_pos hk hB hα1, le_rfl⟩ hrm).trans_lt hmax
    · exact ((strictAntiOn_V_eff_cubicInv_mid hk hB hα1).antitoneOn
        ⟨le_rfl, (rMax_lt_rMin_cubicInv hk hB hα1).le⟩ ⟨hrm.le, hr.2⟩ hrm.le).trans_lt hmax
  have hgt_min : ∀ r, 0 < r → V_eff_cubicInv ℓ k B r = ℰ → rMin_cubicInv ℓ k B < r :=
    fun r hr he ↦ by by_contra! hle; exact (hle_min r ⟨hr, hle⟩).ne he
  have huniq : ∀ r₁ r₂, 0 < r₁ → 0 < r₂ →
      V_eff_cubicInv ℓ k B r₁ = ℰ → V_eff_cubicInv ℓ k B r₂ = ℰ → r₁ = r₂ :=
    fun r₁ r₂ h1 h2 e1 e2 ↦ (strictMonoOn_V_eff_cubicInv_right hk hB hα1).injOn
      (hgt_min r₁ h1 e1).le (hgt_min r₂ h2 e2).le (e1.trans e2.symm)
  have hder : ∀ r, 0 < r → V_eff_cubicInv ℓ k B r = ℰ → 0 < V_eff'_cubicInv ℓ k B r :=
    fun r hr he ↦ by
      have hrM := hgt_min r hr he; have hrm := (rMax_lt_rMin_cubicInv hk hB hα1).trans hrM
      rw [V_eff'_cubicInv_eq_factored hk hB hα1 hr.ne']
      exact div_pos (mul_pos (mul_pos hk (sub_pos.mpr hrM)) (sub_pos.mpr hrm)) (pow_pos hr 4)
  exact ⟨(cubicInv_case1 hk hB hα1 hα2).2.1,
    cubicPoly_discr_neg_of_unique_pos hk hB hE huniq hder, hle_min, huniq⟩

/-- Concrete Case 1 witness (`k = 1, ℓ = 2, B = 5/4, ℰ = -1/10`) with `V_eff(r_max) < ℰ < 0`. -/
theorem erratum_cubicInv_case1_witness :
    let (k, ℓ, B, ℰ) := ((1 : ℝ), (2 : ℝ), (5 / 4 : ℝ), (-1 / 10 : ℝ))
    1 < alpha_cubicInv ℓ k B ∧ alpha_cubicInv ℓ k B < 4 / 3 ∧
      V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) < ℰ ∧ ℰ < 0 ∧
      (cubicPoly_cubicInv k ℓ B ℰ).discr < 0 := by
  have hs : √((2 : ℝ) ^ 4 - 12 * 1 * (5 / 4)) = 1 := by norm_num
  have hrm : rMax_cubicInv 2 1 (5 / 4) = 3 / 2 := by rw [rMax_cubicInv_apply, hs]; norm_num
  have hVm : V_eff_cubicInv 2 1 (5 / 4) (3 / 2) = -4 / 27 := by
    rw [V_eff_cubicInv_apply]; norm_num
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩ <;>
    simp only [alpha_cubicInv_apply, cubicPoly_cubicInv_apply, Cubic.discr_mk, hrm, hVm] <;>
    norm_num

private lemma cubic_eq_of_roots {P : Cubic ℝ} (ha : P.a = 1) {r₀ r₁ r₂ : ℝ} (h01 : r₀ < r₁)
    (h12 : r₁ < r₂) (e0 : P.toPoly.eval r₀ = 0) (e1 : P.toPoly.eval r₁ = 0)
    (e2 : P.toPoly.eval r₂ = 0) :
    P.b = -(r₀ + r₁ + r₂) ∧ P.c = r₀ * r₁ + r₀ * r₂ + r₁ * r₂ ∧
      P.d = -(r₀ * r₁ * r₂) ∧ 0 < P.discr := by
  set u := P.b + (r₀ + r₁ + r₂)
  set v := P.c - (r₀ * r₁ + r₀ * r₂ + r₁ * r₂)
  set m := P.d + r₀ * r₁ * r₂
  have hd : ∀ z, u * z ^ 2 + v * z + m = P.toPoly.eval z - (z - r₀) * (z - r₁) * (z - r₂) :=
    fun z ↦ by dsimp [u, v, m]; rw [Cubic.eval_toPoly, ha]; ring
  have hq0 : u * r₀ ^ 2 + v * r₀ + m = 0 := by rw [hd, e0]; ring
  have hq1 : u * r₁ ^ 2 + v * r₁ + m = 0 := by rw [hd, e1]; ring
  have hq2 : u * r₂ ^ 2 + v * r₂ + m = 0 := by rw [hd, e2]; ring
  have hl01 : u * (r₀ + r₁) + v = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h01.ne) (by linear_combination hq0 - hq1)
  have hl12 : u * (r₁ + r₂) + v = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr h12.ne) (by linear_combination hq1 - hq2)
  have hu : u = 0 := mul_left_cancel₀ (sub_ne_zero.mpr (h01.trans h12).ne)
    (by linear_combination hl01 - hl12)
  have hv : v = 0 := by linear_combination hl01 - (r₀ + r₁) * hu
  have hm : m = 0 := by linear_combination hq0 - r₀ ^ 2 * hu - r₀ * hv
  have hb : P.b = -(r₀ + r₁ + r₂) := by linear_combination hu
  have hc : P.c = r₀ * r₁ + r₀ * r₂ + r₁ * r₂ := by linear_combination hv
  have hpd : P.d = -(r₀ * r₁ * r₂) := by linear_combination hm
  have hdisc : P.discr = ((r₀ - r₁) * (r₀ - r₂) * (r₁ - r₂)) ^ 2 := by
    rw [Cubic.discr, ha, hb, hc, hpd]; ring
  exact ⟨hb, hc, hpd, by rw [hdisc]; exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr h01.ne) (sub_ne_zero.mpr (h01.trans h12).ne)) (sub_ne_zero.mpr h12.ne))⟩

/-- Three positive roots, factorization `(707)`, and corrected Vieta identities `(770)`–`(772)`
in the bounded-energy regime `V_eff(r_min) < ℰ < min 0 (V_eff(r_max))`. -/
theorem cubicInv_roots_of_energy_mem {k ℓ B ℰ : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα : 1 < alpha_cubicInv ℓ k B)
    (hmin : V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < ℰ)
    (hmax : ℰ < min 0 (V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B))) :
    let P := cubicPoly_cubicInv k ℓ B ℰ
    let r₀ := P.realRoot1
    let r₁ := P.realRoot2
    let r₂ := P.realRoot3
    0 < P.discr ∧ 0 < P.deltaZero ∧
      0 < r₀ ∧ r₀ < rMax_cubicInv ℓ k B ∧ rMax_cubicInv ℓ k B < r₁ ∧
      r₁ < rMin_cubicInv ℓ k B ∧ rMin_cubicInv ℓ k B < r₂ ∧
      (∀ r, Q_cubicInv k ℓ B ℰ r = 2 * |ℰ| * (r - r₀) * (r - r₁) * (r₂ - r)) ∧
      (∀ r, r ≠ 0 →
        ℰ - V_eff_cubicInv ℓ k B r = |ℰ| / r ^ 3 * (r - r₀) * (r - r₁) * (r₂ - r)) ∧
      (∀ r ∈ Ioo r₁ r₂, 0 < ℰ - V_eff_cubicInv ℓ k B r ∧ 0 < Q_cubicInv k ℓ B ℰ r) ∧
      r₀ + r₁ + r₂ = k / |ℰ| ∧ r₀ * r₁ + r₀ * r₂ + r₁ * r₂ = ℓ ^ 2 / (2 * |ℰ|) ∧
      r₀ * r₁ * r₂ = B / |ℰ| := by
  intro P r₀ r₁ r₂
  have hE0 : ℰ < 0 := lt_of_lt_of_le hmax (min_le_left _ _)
  have hEmax : ℰ < V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B) :=
    lt_of_lt_of_le hmax (min_le_right _ _)
  have haE : 0 < |ℰ| := abs_pos.mpr hE0.ne
  have hm0 := rMax_cubicInv_pos hk hB hα; have hmM := rMax_lt_rMin_cubicInv hk hB hα
  set a := min (rMax_cubicInv ℓ k B / 2) (min 1 (B / (2 * |ℰ| + ℓ ^ 2)))
  have ha0 : 0 < a := lt_min (by linarith) (lt_min one_pos (div_pos hB (by positivity)))
  have ham : a < rMax_cubicInv ℓ k B := (min_le_left _ _).trans_lt (by linarith)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : (2 * |ℰ| + ℓ ^ 2) * a ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 2 * |ℰ| + ℓ ^ 2)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  have ha3 : a ^ 3 ≤ a := by nlinarith [sq_nonneg a]
  have hfa : V_eff_cubicInv ℓ k B a < ℰ := by
    have hQ : 0 < Q_cubicInv k ℓ B ℰ a := by
      rw [Q_cubicInv_apply]
      nlinarith [mul_pos (mul_pos hk (sq_pos_of_pos ha0)) (by norm_num : (0 : ℝ) < 2),
        mul_le_mul_of_nonneg_left ha3 (by positivity : 0 ≤ 2 * |ℰ|)]
    have hsub := energy_sub_V_eff_cubicInv (k := k) (ℓ := ℓ) (B := B) hE0 ha0.ne'
    linarith [hsub ▸ div_pos hQ (by positivity)]
  obtain ⟨N, hN⟩ :=
    ((tendsto_V_eff_cubicInv_atTop ℓ k B).eventually (Ioi_mem_nhds hE0)).exists_forall_of_atTop
  set b := max N (rMin_cubicInv ℓ k B + 1)
  have hMb : rMin_cubicInv ℓ k B < b := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨s₀, hs₀m, hs₀E⟩ := intermediate_value_Ioo ham.le
    (continuousOn_V_eff_pos fun _ hr ↦ (ha0.trans_le hr.1).ne') ⟨hfa, hEmax⟩
  obtain ⟨s₁, hs₁m, hs₁E⟩ := intermediate_value_Ioo' hmM.le
    (continuousOn_V_eff_pos fun _ hr ↦ (hm0.trans_le hr.1).ne') ⟨hmin, hEmax⟩
  obtain ⟨s₂, hs₂m, hs₂E⟩ := intermediate_value_Ioo hMb.le
    (continuousOn_V_eff_pos fun _ hr ↦ ((hm0.trans hmM).trans_le hr.1).ne')
    ⟨hmin, hN b (le_max_left _ _)⟩
  have heval : ∀ z, 0 < z → V_eff_cubicInv ℓ k B z = ℰ → P.toPoly.eval z = 0 := fun z hz hVz ↦ by
    have h1 := energy_sub_V_eff_cubicInv (k := k) (ℓ := ℓ) (B := B) hE0 hz.ne'
    rw [hVz, sub_self, eq_comm, div_eq_zero_iff] at h1
    have hQ : Q_cubicInv k ℓ B ℰ z = 0 := h1.resolve_right (by positivity)
    rw [Q_cubicInv_eq_eval hE0.ne] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (by simp [hE0.ne])
  have hPa : (0 : ℝ) < P.a := by dsimp [P]; rw [cubicPoly_cubicInv_apply]; norm_num
  have h01 : s₀ < s₁ := hs₀m.2.trans hs₁m.1; have h12 : s₁ < s₂ := hs₁m.2.trans hs₂m.1
  obtain ⟨hr0, hr1, hr2⟩ := Cubic.eq_realRoots_of_lt_of_eval_eq_zero hPa h01 h12
    (heval s₀ (ha0.trans hs₀m.1) hs₀E) (heval s₁ (hm0.trans hs₁m.1) hs₁E)
    (heval s₂ ((hm0.trans hmM).trans hs₂m.1) hs₂E)
  rw [hr0] at hs₀m hs₀E; rw [hr1] at hs₁m hs₁E; rw [hr2] at hs₂m hs₂E
  obtain ⟨hb, hc, hd, hdisc⟩ := cubic_eq_of_roots (rfl : P.a = 1) (hr0 ▸ hr1 ▸ h01)
    (hr1 ▸ hr2 ▸ h12) (heval _ (ha0.trans hs₀m.1) hs₀E) (heval _ (hm0.trans hs₁m.1) hs₁E)
    (heval _ ((hm0.trans hmM).trans hs₂m.1) hs₂E)
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos (by rw [show P.a = 1 by rfl]; norm_num) hdisc
  have hQeq : ∀ r, Q_cubicInv k ℓ B ℰ r = 2 * |ℰ| * (r - r₀) * (r - r₁) * (r₂ - r) := fun r ↦ by
    rw [Q_cubicInv_eq_eval hE0.ne, Cubic.eval_toPoly_eq_mul_realRoots hPa hdisc.le hΔ₀,
      show P.a = 1 by rfl]; ring
  have hEeq : ∀ r, r ≠ 0 →
      ℰ - V_eff_cubicInv ℓ k B r = |ℰ| / r ^ 3 * (r - r₀) * (r - r₁) * (r₂ - r) := fun r hr ↦ by
    rw [energy_sub_V_eff_cubicInv hE0 hr, hQeq]; ring
  have hposIoo : ∀ r ∈ Ioo r₁ r₂, 0 < ℰ - V_eff_cubicInv ℓ k B r ∧ 0 < Q_cubicInv k ℓ B ℰ r :=
    fun r hr ↦ by
      have hrp : 0 < r := ((ha0.trans hs₀m.1).trans (hs₀m.2.trans hs₁m.1)).trans hr.1
      have hQp : 0 < Q_cubicInv k ℓ B ℰ r := by
        rw [hQeq]
        exact mul_pos (mul_pos (mul_pos (by positivity)
          (sub_pos.mpr ((hs₀m.2.trans hs₁m.1).trans hr.1))) (sub_pos.mpr hr.1)) (sub_pos.mpr hr.2)
      exact ⟨(energy_sub_V_eff_cubicInv hE0 hrp.ne').symm ▸ div_pos hQp (by positivity), hQp⟩
  refine ⟨hdisc, hΔ₀, ha0.trans hs₀m.1, hs₀m.2, hs₁m.1, hs₁m.2, hs₂m.1, hQeq, hEeq, hposIoo,
    ?_, ?_, ?_⟩
  · have : P.b = -k / |ℰ| := rfl; rw [neg_div] at this; linarith
  · have : P.c = ℓ ^ 2 / (2 * |ℰ|) := rfl; linarith
  · have : P.d = -B / |ℰ| := rfl; rw [neg_div] at this; linarith

/-- Erratum for `(771)`: the second Vieta sum is `ℓ² / (2|ℰ|)`, not `ℓ² / |ℰ|`. -/
theorem erratum_cubicInv_vieta_second {k ℓ B ℰ : ℝ} (hk : 0 < k) (hB : 0 < B) (hℓ : 0 < ℓ)
    (hα : 1 < alpha_cubicInv ℓ k B) (hmin : V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < ℰ)
    (hmax : ℰ < min 0 (V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B))) :
    let P := cubicPoly_cubicInv k ℓ B ℰ
    P.realRoot1 * P.realRoot2 + P.realRoot1 * P.realRoot3 + P.realRoot2 * P.realRoot3 ≠
      ℓ ^ 2 / |ℰ| := by
  intro P; dsimp only [P]
  have hE : ℰ < 0 := lt_of_lt_of_le hmax (min_le_left _ _)
  rw [(cubicInv_roots_of_energy_mem hk hB hα hmin hmax).2.2.2.2.2.2.2.2.2.2.2.1]
  intro heq; field_simp [abs_ne_zero.mpr hE.ne] at heq; nlinarith [sq_pos_of_pos hℓ]

private lemma depressed_eval_eq {k ℓ B ℰ y : ℝ} (hE : ℰ ≠ 0) :
    (cubicPoly_cubicInv k ℓ B ℰ).toPoly.eval (k / (3 * |ℰ|) + y) =
      y ^ 3 + 3 * depressedP_cubicInv k ℓ ℰ * y + 2 * depressedQ_cubicInv k ℓ B ℰ := by
  rw [cubicPoly_cubicInv_apply, Cubic.eval_toPoly, depressedP_cubicInv_apply,
    depressedQ_cubicInv_apply, ← sq_abs ℰ]
  field_simp [abs_ne_zero.mpr hE]; ring

/-- Refutation for `(721)`–`(725)` and `(816)`–`(825)`: when `q > 0` and `q^2 + p^3 < 0`,
using `cos ψ = |q| / |p|^(3/2)` yields `P(rᵢ) = 4q ≠ 0` for all three formulas. -/
theorem erratum_cubicInv_vieta_abs_q {k ℓ B ℰ : ℝ} (hE : ℰ ≠ 0)
    (hp : depressedP_cubicInv k ℓ ℰ < 0) (hq : 0 < depressedQ_cubicInv k ℓ B ℰ)
    (hD : depressedQ_cubicInv k ℓ B ℰ ^ 2 + depressedP_cubicInv k ℓ ℰ ^ 3 < 0) :
    let p := depressedP_cubicInv k ℓ ℰ
    let q := depressedQ_cubicInv k ℓ B ℰ
    let ψ := Real.arccos (|q| / |p| ^ (3 / 2 : ℝ))
    let r0 := k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π - ψ) / 3)
    let r1 := k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π + ψ) / 3)
    let r2 := k / (3 * |ℰ|) + 2 * √|p| * Real.cos (ψ / 3)
    Q_cubicInv k ℓ B ℰ r0 ≠ 0 ∧ Q_cubicInv k ℓ B ℰ r1 ≠ 0 ∧ Q_cubicInv k ℓ B ℰ r2 ≠ 0 := by
  intro p q ψ r0 r1 r2
  have hap : 0 < |p| := abs_pos.mpr hp.ne
  have hsp : √|p| ^ 2 = |p| := Real.sq_sqrt hap.le
  have hrpow : |p| ^ (3 / 2 : ℝ) = |p| * √|p| := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hap, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hden_pos : 0 < |p| * √|p| := mul_pos hap (Real.sqrt_pos.mpr hap)
  have hq_sq : |q| ^ 2 < (|p| * √|p|) ^ 2 := by
    rw [sq_abs, mul_pow, hsp, show |p| ^ 2 * |p| = (-p) ^ 3 by rw [abs_of_neg hp]; ring]
    linarith [show (-p) ^ 3 = -(p ^ 3) by ring]
  have hratio : |q| / |p| ^ (3 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    rw [hrpow]; refine ⟨(div_nonneg (abs_nonneg _) hden_pos.le).trans' (by norm_num), ?_⟩
    rw [div_le_one hden_pos]; exact (abs_lt_of_sq_lt_sq' hq_sq hden_pos.le).2.le
  have hcosψ : Real.cos ψ = |q| / (|p| * √|p|) := by
    dsimp [ψ]; rw [← hrpow]; exact Real.cos_arccos hratio.1 hratio.2
  have heval_c : ∀ φ : ℝ, Real.cos (3 * φ) = |q| / (|p| * √|p|) →
      Q_cubicInv k ℓ B ℰ (k / (3 * |ℰ|) + 2 * √|p| * Real.cos φ) ≠ 0 := fun φ hφ ↦ by
    rw [Q_cubicInv_eq_eval hE, depressed_eval_eq hE]
    have hpe : p = -(√|p| ^ 2) := by rw [hsp, abs_of_neg hp]; ring
    have hmul : 2 * √|p| ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) = 2 * |q| := by
      rw [← Real.cos_three_mul, show √|p| ^ 3 = √|p| * √|p| ^ 2 by ring, hsp,
        mul_comm (√|p|) |p|, hφ]
      field_simp [hden_pos.ne']
    have hval : (2 * √|p| * Real.cos φ) ^ 3 + 3 * p * (2 * √|p| * Real.cos φ) + 2 * q = 4 * q := by
      calc (2 * √|p| * Real.cos φ) ^ 3 + 3 * p * (2 * √|p| * Real.cos φ) + 2 * q
          = 2 * √|p| ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) + 2 * q := by
            linear_combination 6 * √|p| * Real.cos φ * hpe
        _ = 2 * |q| + 2 * q := by rw [hmul]
        _ = 4 * q := by rw [abs_of_pos hq]; ring
    rw [hval]; exact mul_ne_zero (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hE)) (by linarith)
  have hc0 : Real.cos (3 * (ψ / 3 + 2 * π / 3)) = |q| / (|p| * √|p|) := by
    rw [show 3 * (ψ / 3 + 2 * π / 3) = ψ + 2 * π by ring, Real.cos_add_two_pi, hcosψ]
  have hc1 : Real.cos (3 * (ψ / 3 + 4 * π / 3)) = |q| / (|p| * √|p|) := by
    rw [show 3 * (ψ / 3 + 4 * π / 3) = (ψ + 2 * π) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi, hcosψ]
  have hr0_eq : r0 = k / (3 * |ℰ|) + 2 * √|p| * Real.cos (ψ / 3 + 2 * π / 3) := by
    dsimp [r0]; rw [show (π - ψ) / 3 = π - (ψ / 3 + 2 * π / 3) by ring, Real.cos_pi_sub]; ring
  have hr1_eq : r1 = k / (3 * |ℰ|) + 2 * √|p| * Real.cos (ψ / 3 + 4 * π / 3) := by
    dsimp [r1]; rw [show ψ / 3 + 4 * π / 3 = (π + ψ) / 3 + π by ring, Real.cos_add_pi]; ring
  exact ⟨hr0_eq ▸ heval_c _ hc0, hr1_eq ▸ heval_c _ hc1,
    heval_c (ψ / 3) (by rw [show 3 * (ψ / 3) = ψ by ring, hcosψ])⟩

private lemma V_eff_rMin_le_of_rMax_le {ℓ k B r : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα1 : 1 < alpha_cubicInv ℓ k B) (hrm : rMax_cubicInv ℓ k B ≤ r) :
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) ≤ V_eff_cubicInv ℓ k B r := by
  rcases le_or_gt r (rMin_cubicInv ℓ k B) with h | h
  · exact (strictAntiOn_V_eff_cubicInv_mid hk hB hα1).antitoneOn
      ⟨hrm, h⟩ ⟨(rMax_lt_rMin_cubicInv hk hB hα1).le, le_rfl⟩ h
  · exact (strictMonoOn_V_eff_cubicInv_right hk hB hα1).monotoneOn self_mem_Ici h.le h.le

/-- Physical bounded-orbit witness (`k = 1, ℓ = 2, B = 1/100, ℰ = -3/25`) where `q > 0`
and all three `(721)`–`(723)` formulas with `cos ψ = |q| / |p|^(3/2)` fail. -/
theorem erratum_cubicInv_vieta_abs_q_witness :
    let (k, ℓ, B, ℰ) := ((1 : ℝ), (2 : ℝ), (1 / 100 : ℝ), (-3 / 25 : ℝ))
    1 < alpha_cubicInv ℓ k B ∧ V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < ℰ ∧
      ℰ < min 0 (V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B)) ∧
      depressedP_cubicInv k ℓ ℰ < 0 ∧ 0 < depressedQ_cubicInv k ℓ B ℰ ∧
      depressedQ_cubicInv k ℓ B ℰ ^ 2 + depressedP_cubicInv k ℓ ℰ ^ 3 < 0 ∧
      let p := depressedP_cubicInv k ℓ ℰ
      let ψ := Real.arccos (|depressedQ_cubicInv k ℓ B ℰ| / |p| ^ (3 / 2 : ℝ))
      Q_cubicInv k ℓ B ℰ (k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π - ψ) / 3)) ≠ 0 ∧
      Q_cubicInv k ℓ B ℰ (k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π + ψ) / 3)) ≠ 0 ∧
      Q_cubicInv k ℓ B ℰ (k / (3 * |ℰ|) + 2 * √|p| * Real.cos (ψ / 3)) ≠ 0 := by
  have hα : (4 / 3 : ℝ) < alpha_cubicInv 2 1 (1 / 100) := by rw [alpha_cubicInv_apply]; norm_num
  have hα1 : (1 : ℝ) < alpha_cubicInv 2 1 (1 / 100) := by linarith
  have hcase3 := cubicInv_case3 (ℓ := 2) (k := 1) (B := 1 / 100) one_pos (by norm_num) two_pos hα
  have hrm4 : rMax_cubicInv 2 1 (1 / 100) ≤ 4 := by
    rw [rMax_cubicInv_apply]; linarith [Real.sqrt_nonneg ((2 : ℝ) ^ 4 - 12 * 1 * (1 / 100))]
  have hmin4 := V_eff_rMin_le_of_rMax_le one_pos (by norm_num) hα1 hrm4
  have hV4 : V_eff_cubicInv 2 1 (1 / 100) 4 < -3 / 25 := by rw [V_eff_cubicInv_apply]; norm_num
  have hp : depressedP_cubicInv 1 2 (-3 / 25) < 0 := by rw [depressedP_cubicInv_apply]; norm_num
  have hq : 0 < depressedQ_cubicInv 1 2 (1 / 100) (-3 / 25) := by
    rw [depressedQ_cubicInv_apply]; norm_num
  have hD : depressedQ_cubicInv 1 2 (1 / 100) (-3 / 25) ^ 2 +
      depressedP_cubicInv 1 2 (-3 / 25) ^ 3 < 0 := by
    rw [depressedQ_cubicInv_apply, depressedP_cubicInv_apply]; norm_num
  exact ⟨hα1, hmin4.trans_lt hV4, lt_min (by norm_num) (by linarith [hcase3.2.1]), hp, hq, hD,
    erratum_cubicInv_vieta_abs_q (by norm_num) hp hq hD⟩

/-- Sharp repair for `(721)`–`(725)`: replacing `|q|` by `-q` in `cos θ = -q / |p|^(3/2)`
equals `Cubic.vietaRatio` and reproduces the exact sorted roots `r₀ < r₁ < r₂` for all `q`. -/
theorem cubicInv_vieta_repaired {k ℓ B ℰ : ℝ} (hE : ℰ ≠ 0)
    (hdisc : 0 < (cubicPoly_cubicInv k ℓ B ℰ).discr) :
    let P := cubicPoly_cubicInv k ℓ B ℰ
    let p := depressedP_cubicInv k ℓ ℰ
    let q := depressedQ_cubicInv k ℓ B ℰ
    let θ := Real.arccos (-q / |p| ^ (3 / 2 : ℝ))
    p < 0 ∧ q ^ 2 + p ^ 3 < 0 ∧ -q / |p| ^ (3 / 2 : ℝ) = P.vietaRatio ∧ θ / 3 = P.vietaAngle ∧
      P.realRoot1 = k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π - θ) / 3) ∧
      P.realRoot2 = k / (3 * |ℰ|) - 2 * √|p| * Real.cos ((π + θ) / 3) ∧
      P.realRoot3 = k / (3 * |ℰ|) + 2 * √|p| * Real.cos (θ / 3) := by
  intro P p q θ
  obtain ⟨h0, h1, hD⟩ := cubicPoly_cubicInv_covariants k ℓ B hE
  have hΔ₀ := Cubic.deltaZero_pos_of_discr_pos
    (by dsimp [P]; rw [cubicPoly_cubicInv_apply]; norm_num) hdisc
  have hp : p < 0 := by dsimp [p]; linarith [h0]
  have hDq : q ^ 2 + p ^ 3 < 0 := by dsimp [p, q]; rw [hD]; linarith
  have hap : 0 < |p| := abs_pos.mpr hp.ne
  have hsp : P.deltaZero = 9 * |p| := by rw [h0, abs_of_neg hp]; ring
  have hsq : √P.deltaZero = 3 * √|p| := by
    rw [hsp, Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrpow : |p| ^ (3 / 2 : ℝ) = |p| * √|p| := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hap, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrat : -q / |p| ^ (3 / 2 : ℝ) = P.vietaRatio := by
    rw [Cubic.vietaRatio_def, h1, hsq, hrpow,
      show 2 * (3 * √|p|) ^ 3 = 54 * (√|p| ^ 2 * √|p|) by ring, Real.sq_sqrt hap.le]
    field_simp [hap.ne', (Real.sqrt_pos.mpr hap).ne']; ring
  have hang : θ / 3 = P.vietaAngle := by dsimp [θ]; rw [Cubic.vietaAngle_def, hrat]
  have hPa : P.a = 1 := rfl; have hPb : P.b = -k / |ℰ| := rfl
  refine ⟨hp, hDq, hrat, hang, ?_, ?_, ?_⟩
  · rw [Cubic.realRoot1_def, hPa, hPb, hsq, ← hang,
      show θ / 3 + 2 * π / 3 = π - (π - θ) / 3 by ring, Real.cos_pi_sub]
    field_simp [abs_ne_zero.mpr hE]; ring
  · rw [Cubic.realRoot2_def, hPa, hPb, hsq, ← hang,
      show θ / 3 + 4 * π / 3 = (π + θ) / 3 + π by ring, Real.cos_add_pi]
    field_simp [abs_ne_zero.mpr hE]; ring
  · rw [Cubic.realRoot3_def, hPa, hPb, hsq, ← hang]
    field_simp [abs_ne_zero.mpr hE]


end

end Papers.arxiv_2305_04229
