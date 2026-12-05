module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_02881.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous 1-D/2-D Steady States and Flux Globalization for Rotating Shallow Water MHD

Continuous steady states, equilibrium matrix factorizations, and flux globalization for 1-D and
2-D magnetic rotating shallow water (MRSW) equations in Chertock, Kurganov, Redle, and Zeitlin
(`arXiv:2312.02881v1`), formalized under standard Lean axioms.

## Main declarations and source correspondence

- `main-v.tex` (`arXiv:2312.02881v1`): `\label{sec21}` (lines
  381–459: `contEquilEnergy1D`, `IsSteadyLinearSystem1D`, `equilProfileU1D`, `equilProfileA1D`,
  `globalR1D`, `globalFlux1D`) and `\label{sec31}` (lines 745–818: `contEquilEnergy2DX`,
  `contEquilEnergy2DY`, `globalFlux2DX`, `globalFlux2DY`, `IsQuasi1DSteadyX`, `IsQuasi1DSteadyY`).
- Source discrepancies: `(2.12)` (`\label{2.8}`) and `(3.7)` (`\label{3.7}`) print $Q \bm U_\xi
  - \bm S$
  rather than $Q \bm U_\xi + \bm S$; see `exists_lakeAtRest_printedEq28_discrepancy`,
  `exists_lakeAtRest_printedEq37_discrepancy`, and `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2312_02881

private theorem continuous_vec5 {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₀ : Continuous f₀)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄)
    (i : Fin 5) : Continuous (fun ξ ↦ vec5 (f₀ ξ) (f₁ ξ) (f₂ ξ) (f₃ ξ) (f₄ ξ) i) := by
  match i with
  | 0 => simp only [vec5_zero]; exact h₀ | 1 => simp only [vec5_one]; exact h₁
  | 2 => simp only [vec5_two]; exact h₂ | 3 => simp only [vec5_three]; exact h₃
  | 4 => simp only [vec5_four]; exact h₄
private theorem continuous_powellVec {U : ℝ → Fin 5 → ℝ} {d : ℝ → ℝ}
    (hU : ∀ j, Continuous (fun ξ ↦ U ξ j)) (hU0 : ∀ ξ, U ξ 0 ≠ 0) (hd : Continuous d)
    (i : Fin 5) : Continuous (fun ξ ↦ vec5 0 (-(U ξ 3 / U ξ 0) * d ξ)
      (-(U ξ 4 / U ξ 0) * d ξ) (-(U ξ 1 / U ξ 0) * d ξ) (-(U ξ 2 / U ξ 0) * d ξ) i) :=
  continuous_vec5 continuous_const (((hU 3).div (hU 0) hU0).neg.mul hd)
    (((hU 4).div (hU 0) hU0).neg.mul hd) (((hU 1).div (hU 0) hU0).neg.mul hd)
    (((hU 2).div (hU 0) hU0).neg.mul hd) i
private theorem continuous_mrswState {h u v a b : ℝ → ℝ} (hh : Continuous h) (hu : Continuous u)
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b) (j : Fin 5) :
    Continuous (fun ξ ↦ mrswState (h ξ) (u ξ) (v ξ) (a ξ) (b ξ) j) := by
  match j with
  | 0 => simp only [mrswState_zero]; exact hh | 1 => simp only [mrswState_one]; exact hh.mul hu
  | 2 => simp only [mrswState_two]; exact hh.mul hv
  | 3 => simp only [mrswState_three]; exact hh.mul ha
  | 4 => simp only [mrswState_four]; exact hh.mul hb
private theorem continuous_deriv_mul {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g)) :
    Continuous (deriv fun s ↦ f s * g s) := by
  rw [show (deriv fun s ↦ f s * g s) = fun s ↦ deriv f s * g s + f s * deriv g s from
    funext fun s ↦ ((hf s).hasDerivAt.fun_mul (hg s).hasDerivAt).deriv]
  exact (hdf.mul hg.continuous).add (hf.continuous.mul hdg)
private theorem hasDerivAt_sq {f : ℝ → ℝ} {df x : ℝ} (hf : HasDerivAt f df x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * df) x := by
  rw [show 2 * f x * df = 2 * f x ^ (2 - 1) * df by ring]; exact hf.fun_pow 2
private theorem hasDerivAt_fluxCross {h p₁ q₁ p₂ q₂ : ℝ → ℝ} {dh dp₁ dq₁ dp₂ dq₂ x : ℝ}
    (hh : HasDerivAt h dh x) (hp₁ : HasDerivAt p₁ dp₁ x) (hq₁ : HasDerivAt q₁ dq₁ x)
    (hp₂ : HasDerivAt p₂ dp₂ x) (hq₂ : HasDerivAt q₂ dq₂ x) (hh0 : h x ≠ 0) :
    HasDerivAt (fun s ↦ (h s * p₁ s) * (h s * q₁ s) / h s - (h s * p₂ s) * (h s * q₂ s) / h s)
      ((dh * p₁ x + h x * dp₁) * q₁ x + h x * p₁ x * dq₁ -
        ((dh * p₂ x + h x * dp₂) * q₂ x + h x * p₂ x * dq₂)) x := by
  refine (((hh.fun_mul hp₁).fun_mul hq₁).fun_sub
    ((hh.fun_mul hp₂).fun_mul hq₂)).congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt.eventually_ne hh0] with s hs; field_simp [hs]
private theorem hasDerivAt_fluxDiag (g : ℝ) {h w m : ℝ → ℝ} {dh dw dm x : ℝ}
    (hh : HasDerivAt h dh x) (hw : HasDerivAt w dw x) (hm : HasDerivAt m dm x) (hh0 : h x ≠ 0) :
    HasDerivAt (fun s ↦ (h s * w s) ^ 2 / h s + g / 2 * h s ^ 2 - (h s * m s) ^ 2 / h s)
      (dh * w x ^ 2 + h x * (2 * w x * dw) + g / 2 * (2 * h x * dh) -
        (dh * m x ^ 2 + h x * (2 * m x * dm))) x := by
  refine (((hh.fun_mul (hasDerivAt_sq hw)).fun_add
    ((hasDerivAt_sq hh).const_mul (g / 2))).fun_sub
    (hh.fun_mul (hasDerivAt_sq hm))).congr_of_eventuallyEq ?_
  filter_upwards [hh.continuousAt.eventually_ne hh0] with s hs; field_simp [hs]
private theorem eq_add_const_of_hasDerivAt {g p : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hp : ∀ η, HasDerivAt p (deriv g η) η) (hp0 : p 0 = 0) (y : ℝ) : g y = p y + g 0 := by
  have hd : Differentiable ℝ (fun η ↦ g η - p η) := hg.sub fun η ↦ (hp η).differentiableAt
  have hz : ∀ η, deriv (fun s ↦ g s - p s) η = 0 := fun η ↦ by
    rw [((hg η).hasDerivAt.fun_sub (hp η)).deriv, sub_self]
  have hc : g y - p y = g 0 - p 0 := is_const_of_deriv_eq_zero hd hz y 0
  linarith

/-! ### Continuous 1-D Equilibrium Energy, Linear System, and Beta-Plane Profiles -/
/-- Continuous 1-D equilibrium energy $E(y) = v^2 / 2 + g (h + Z) - b^2 / 2 +
\int_{\widehat{y}}^y f(\eta) u(\eta)\, \mathrm{d}\eta$. -/
noncomputable def contEquilEnergy1D (g yHat : ℝ) (f Z v h u b : ℝ → ℝ) (y : ℝ) : ℝ :=
  v y ^ 2 / 2 + g * (h y + Z y) - b y ^ 2 / 2 + ∫ η in yHat..y, f η * u η
theorem contEquilEnergy1D_def (g yHat : ℝ) (f Z v h u b : ℝ → ℝ) :
    contEquilEnergy1D g yHat f Z v h u b = fun y ↦
      v y ^ 2 / 2 + g * (h y + Z y) - b y ^ 2 / 2 + ∫ η in yHat..y, f η * u η := by rfl
@[simp, grind =] theorem contEquilEnergy1D_apply (g yHat : ℝ) (f Z v h u b : ℝ → ℝ) (y : ℝ) :
    contEquilEnergy1D g yHat f Z v h u b y =
      v y ^ 2 / 2 + g * (h y + Z y) - b y ^ 2 / 2 + ∫ η in yHat..y, f η * u η := by rfl
/-- Exact derivative of `contEquilEnergy1D` via the Fundamental Theorem of Calculus. -/
theorem hasDerivAt_contEquilEnergy1D (g yHat : ℝ) {f Z v h u b : ℝ → ℝ} {dv dh dZ db y : ℝ}
    (hv : HasDerivAt v dv y) (hh : HasDerivAt h dh y) (hZ : HasDerivAt Z dZ y)
    (hb : HasDerivAt b db y) (hf_cont : Continuous f) (hu_cont : Continuous u) :
    HasDerivAt (contEquilEnergy1D g yHat f Z v h u b)
      (v y * dv + g * (dh + dZ) - b y * db + f y * u y) y := by
  have hint := ((hf_cont.mul hu_cont).integral_hasStrictDerivAt yHat y).hasDerivAt
  have hmain := (((hasDerivAt_sq hv).div_const 2).fun_add
    ((hh.fun_add hZ).const_mul g)).fun_sub ((hasDerivAt_sq hb).div_const 2) |>.fun_add hint
  rw [show v y * dv + g * (dh + dZ) - b y * db + f y * u y =
    (2 * v y * dv) / 2 + g * (dh + dZ) - (2 * b y * db) / 2 + f y * u y by ring]; exact hmain
/-- Coupled $2 \times 2$ linear system for steady meridional derivatives $(u_y, a_y)$. -/
def IsSteadyLinearSystem1D (hv hb f uy ay : ℝ) : Prop :=
  hv * uy - hb * ay - f * hv = 0 ∧ hv * ay - hb * uy = 0
@[simp, grind =] theorem isSteadyLinearSystem1D_iff (hv hb f uy ay : ℝ) :
    IsSteadyLinearSystem1D hv hb f uy ay ↔
      hv * uy - hb * ay - f * hv = 0 ∧ hv * ay - hb * uy = 0 := by rfl
/-- Unique closed-form solution of `IsSteadyLinearSystem1D` when $(h v)^2 - (h b)^2 \neq 0$. -/
theorem isSteadyLinearSystem1D_iff_solved {hv hb f uy ay : ℝ} (hdet : hv ^ 2 - hb ^ 2 ≠ 0) :
    IsSteadyLinearSystem1D hv hb f uy ay ↔
      uy = f * hv ^ 2 / (hv ^ 2 - hb ^ 2) ∧ ay = f * hv * hb / (hv ^ 2 - hb ^ 2) := by
  constructor
  · rintro ⟨h1, h2⟩
    have huy : (hv ^ 2 - hb ^ 2) * uy = f * hv ^ 2 := by linear_combination hv * h1 + hb * h2
    have hay : (hv ^ 2 - hb ^ 2) * ay = f * hv * hb := by linear_combination hb * h1 + hv * h2
    exact ⟨eq_div_of_mul_eq hdet (by linarith), eq_div_of_mul_eq hdet (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; refine ⟨?_, ?_⟩ <;> field_simp [hdet] <;> ring
/-- Nonexistence for `IsSteadyLinearSystem1D` when $(h v)^2 = (h b)^2 \neq 0$ and $f \neq 0$. -/
theorem not_exists_isSteadyLinearSystem1D_of_sq_eq {hv hb f : ℝ}
    (hsq : hv ^ 2 = hb ^ 2) (hhv : hv ≠ 0) (hf : f ≠ 0) :
    ¬ ∃ uy ay, IsSteadyLinearSystem1D hv hb f uy ay := by
  rintro ⟨uy, ay, h1, h2⟩
  exact mul_ne_zero hf (pow_ne_zero 2 hhv) (by linear_combination -(hv * h1 + hb * h2) + uy * hsq)
/-- Specialization of `not_exists_isSteadyLinearSystem1D_of_sq_eq` to $h v = h b \neq 0$. -/
theorem not_exists_isSteadyLinearSystem1D_of_eq {hv hb f : ℝ}
    (heq : hv = hb) (hhv : hv ≠ 0) (hf : f ≠ 0) :
    ¬ ∃ uy ay, IsSteadyLinearSystem1D hv hb f uy ay :=
  not_exists_isSteadyLinearSystem1D_of_sq_eq (by rw [heq]) hhv hf
/-- Lake-at-rest satisfiability of `IsSteadyLinearSystem1D` when $h v = 0$ and $h b = 0$. -/
theorem isSteadyLinearSystem1D_zero_zero (f uy ay : ℝ) :
    IsSteadyLinearSystem1D 0 0 f uy ay := by simp
/-- Closed-form steady zonal velocity profile under beta-plane Coriolis forcing. -/
noncomputable def equilProfileU1D (hv hb fc β uc y : ℝ) : ℝ :=
  hv ^ 2 / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + uc
theorem equilProfileU1D_def (hv hb fc β uc : ℝ) : equilProfileU1D hv hb fc β uc = fun y ↦
    hv ^ 2 / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + uc := by rfl
@[simp, grind =] theorem equilProfileU1D_apply (hv hb fc β uc y : ℝ) :
    equilProfileU1D hv hb fc β uc y =
      hv ^ 2 / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + uc := by rfl
/-- Closed-form steady zonal magnetic profile under beta-plane Coriolis forcing. -/
noncomputable def equilProfileA1D (hv hb fc β ac y : ℝ) : ℝ :=
  (hv * hb) / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + ac
theorem equilProfileA1D_def (hv hb fc β ac : ℝ) : equilProfileA1D hv hb fc β ac = fun y ↦
    (hv * hb) / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + ac := by rfl
@[simp, grind =] theorem equilProfileA1D_apply (hv hb fc β ac y : ℝ) :
    equilProfileA1D hv hb fc β ac y =
      (hv * hb) / (hv ^ 2 - hb ^ 2) * (fc * y + β / 2 * y ^ 2) + ac := by rfl
private theorem hasDerivAt_coriolisPrimitive (fc β y : ℝ) :
    HasDerivAt (fun η ↦ fc * η + β / 2 * η ^ 2) (fc + β * y) y := by
  have h := ((hasDerivAt_id y).const_mul fc).fun_add
    ((hasDerivAt_sq (hasDerivAt_id y)).const_mul (β / 2))
  rw [show fc + β * y = fc * 1 + β / 2 * (2 * id y * 1) by simp; ring]; exact h
/-- Exact derivative of the steady velocity profile `equilProfileU1D`. -/
theorem hasDerivAt_equilProfileU1D (hv hb fc β uc y : ℝ) :
    HasDerivAt (equilProfileU1D hv hb fc β uc)
      (coriolisBetaPlane fc β y * hv ^ 2 / (hv ^ 2 - hb ^ 2)) y := by
  have h := ((hasDerivAt_coriolisPrimitive fc β y).const_mul
    (hv ^ 2 / (hv ^ 2 - hb ^ 2))).add_const uc
  rw [coriolisBetaPlane_apply, show (fc + β * y) * hv ^ 2 / (hv ^ 2 - hb ^ 2) =
    hv ^ 2 / (hv ^ 2 - hb ^ 2) * (fc + β * y) by ring]; exact h
/-- Exact derivative of the steady magnetic profile `equilProfileA1D`. -/
theorem hasDerivAt_equilProfileA1D (hv hb fc β ac y : ℝ) :
    HasDerivAt (equilProfileA1D hv hb fc β ac)
      (coriolisBetaPlane fc β y * hv * hb / (hv ^ 2 - hb ^ 2)) y := by
  have h := ((hasDerivAt_coriolisPrimitive fc β y).const_mul
    ((hv * hb) / (hv ^ 2 - hb ^ 2))).add_const ac
  rw [coriolisBetaPlane_apply, show (fc + β * y) * hv * hb / (hv ^ 2 - hb ^ 2) =
    (hv * hb) / (hv ^ 2 - hb ^ 2) * (fc + β * y) by ring]; exact h
/-- ODE integration equivalence on $\mathbb{R}$ for `IsSteadyLinearSystem1D` under
`coriolisBetaPlane` when $(h v)^2 - (h b)^2 \neq 0$. -/
theorem forall_isSteadyLinearSystem1D_coriolisBetaPlane_iff {hv hb fc β : ℝ} {u a : ℝ → ℝ}
    (hdet : hv ^ 2 - hb ^ 2 ≠ 0) (hu : Differentiable ℝ u) (ha : Differentiable ℝ a) :
    (∀ y, IsSteadyLinearSystem1D hv hb (coriolisBetaPlane fc β y) (deriv u y) (deriv a y)) ↔
      ∃ uc ac, (∀ y, u y = equilProfileU1D hv hb fc β uc y) ∧
        (∀ y, a y = equilProfileA1D hv hb fc β ac y) := by
  constructor
  · intro hsys; refine ⟨u 0, a 0, fun y ↦ ?_, fun y ↦ ?_⟩
    · have hp : ∀ η, HasDerivAt (equilProfileU1D hv hb fc β 0) (deriv u η) η := fun η ↦ by
        rw [((isSteadyLinearSystem1D_iff_solved hdet).mp (hsys η)).1]
        exact hasDerivAt_equilProfileU1D hv hb fc β 0 η
      have h0 := eq_add_const_of_hasDerivAt hu hp (by simp) y
      rw [equilProfileU1D_apply] at h0 ⊢; linarith
    · have hp : ∀ η, HasDerivAt (equilProfileA1D hv hb fc β 0) (deriv a η) η := fun η ↦ by
        rw [((isSteadyLinearSystem1D_iff_solved hdet).mp (hsys η)).2]
        exact hasDerivAt_equilProfileA1D hv hb fc β 0 η
      have h0 := eq_add_const_of_hasDerivAt ha hp (by simp) y
      rw [equilProfileA1D_apply] at h0 ⊢; linarith
  · rintro ⟨uc, ac, hu_eq, ha_eq⟩ y; refine (isSteadyLinearSystem1D_iff_solved hdet).mpr ⟨?_, ?_⟩
    · rw [funext hu_eq]; exact (hasDerivAt_equilProfileU1D hv hb fc β uc y).deriv
    · rw [funext ha_eq]; exact (hasDerivAt_equilProfileA1D hv hb fc β ac y).deriv

/-! ### 1-D Flux Globalization, Equilibrium Factorization, and Source-Sign Analysis -/
/-- Global 1-D nonconservative and geometric/Coriolis source integral vector $\bm R(\bm U)$. -/
noncomputable def globalR1D (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ) (y : ℝ) : Fin 5 → ℝ :=
  vec5 0 (-∫ ξ in yHat..y, (magA (U ξ) * deriv (fun s ↦ U s 4) ξ - f ξ * U ξ 2))
    (-∫ ξ in yHat..y,
      (magB (U ξ) * deriv (fun s ↦ U s 4) ξ + f ξ * U ξ 1 + g * U ξ 0 * deriv Z ξ))
    (-∫ ξ in yHat..y, velU (U ξ) * deriv (fun s ↦ U s 4) ξ)
    (-∫ ξ in yHat..y, velV (U ξ) * deriv (fun s ↦ U s 4) ξ)
theorem globalR1D_def (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ) (y : ℝ) :
    globalR1D g yHat f Z U y = vec5 0
      (-∫ ξ in yHat..y, (magA (U ξ) * deriv (fun s ↦ U s 4) ξ - f ξ * U ξ 2))
      (-∫ ξ in yHat..y,
        (magB (U ξ) * deriv (fun s ↦ U s 4) ξ + f ξ * U ξ 1 + g * U ξ 0 * deriv Z ξ))
      (-∫ ξ in yHat..y, velU (U ξ) * deriv (fun s ↦ U s 4) ξ)
      (-∫ ξ in yHat..y, velV (U ξ) * deriv (fun s ↦ U s 4) ξ) := by rfl
/-- Componentwise identity `globalR1D` $= \int_{\widehat{y}}^y (Q \bm U_\xi + \bm S)$. -/
theorem globalR1D_eq_integral_powell_add_source (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ)
    (y : ℝ) (i : Fin 5) : globalR1D g yHat f Z U y i = ∫ ξ in yHat..y,
      ((powellMatrix1D (U ξ)).mulVec (fun j ↦ deriv (fun s ↦ U s j) ξ) +
        source1D g (f ξ) (deriv Z ξ) (U ξ)) i := by
  match i with
  | 0 => simp [globalR1D_def] | 3 | 4 => simp [globalR1D_def, ← intervalIntegral.integral_neg]
  | 1 => simp only [globalR1D_def, vec5_one]; rw [← intervalIntegral.integral_neg]; congr 1
         ext ξ; simp; ring
  | 2 => simp only [globalR1D_def, vec5_two]; rw [← intervalIntegral.integral_neg]; congr 1
         ext ξ; simp; ring
/-- Globalized 1-D flux vector $\bm K(\bm U) = \bm F(\bm U) - \bm R(\bm U)$. -/
noncomputable def globalFlux1D (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ) (y : ℝ) :
    Fin 5 → ℝ := flux1D g (U y) - globalR1D g yHat f Z U y
theorem globalFlux1D_def (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ) (y : ℝ) :
    globalFlux1D g yHat f Z U y = flux1D g (U y) - globalR1D g yHat f Z U y := by rfl
@[simp, grind =] theorem globalFlux1D_apply (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ)
    (y : ℝ) (i : Fin 5) :
    globalFlux1D g yHat f Z U y i = flux1D g (U y) i - globalR1D g yHat f Z U y i := by rfl
private theorem hasDerivAt_globalR1D (g yHat : ℝ) {f Z : ℝ → ℝ} {U : ℝ → Fin 5 → ℝ} (y : ℝ)
    (i : Fin 5) (hU_cont : ∀ j, Continuous (fun ξ ↦ U ξ j)) (hU0 : ∀ ξ, U ξ 0 ≠ 0)
    (hdU4 : Continuous (deriv (fun s ↦ U s 4))) (hf : Continuous f) (hdZ : Continuous (deriv Z)) :
    HasDerivAt (fun η ↦ globalR1D g yHat f Z U η i)
      (((powellMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ U η j) y) +
        source1D g (f y) (deriv Z y) (U y)) i) y := by
  have hQ : Continuous (fun ξ ↦
      (powellMatrix1D (U ξ)).mulVec (fun j ↦ deriv (fun s ↦ U s j) ξ) i) := by
    simp_rw [powellMatrix1D_mulVec]; exact continuous_powellVec hU_cont hU0 hdU4 i
  have hS : Continuous (fun ξ ↦ source1D g (f ξ) (deriv Z ξ) (U ξ) i) := by
    simp_rw [source1D_def]; exact continuous_vec5 continuous_const (hf.mul (hU_cont 2))
      ((hf.neg.mul (hU_cont 1)).sub ((continuous_const.mul (hU_cont 0)).mul hdZ))
      continuous_const continuous_const i
  simp_rw [globalR1D_eq_integral_powell_add_source]
  exact ((hQ.add hS).integral_hasStrictDerivAt yHat y).hasDerivAt
/-- Fundamental Theorem of Calculus differentiation of `globalR1D`. -/
theorem deriv_globalR1D (g yHat : ℝ) {f Z : ℝ → ℝ} {U : ℝ → Fin 5 → ℝ} (y : ℝ) (i : Fin 5)
    (hU_cont : ∀ j, Continuous (fun ξ ↦ U ξ j)) (hU0 : ∀ ξ, U ξ 0 ≠ 0)
    (hdU4 : Continuous (deriv (fun s ↦ U s 4))) (hf : Continuous f) (hdZ : Continuous (deriv Z)) :
    deriv (fun η ↦ globalR1D g yHat f Z U η i) y =
      ((powellMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ U η j) y) +
        source1D g (f y) (deriv Z y) (U y)) i :=
  (hasDerivAt_globalR1D g yHat y i hU_cont hU0 hdU4 hf hdZ).deriv
/-- Equivalence of $\bm U_t + \bm K(\bm U)_y = \bm 0$ and $\bm U_t + \bm F(\bm U)_y =
Q(\bm U) \bm U_y + \bm S(\bm U)$. -/
theorem quasiConservative1D_iff_powellSource (g yHat : ℝ) {f Z : ℝ → ℝ} {U : ℝ → Fin 5 → ℝ}
    {dUt : Fin 5 → ℝ} {y : ℝ} (hF : ∀ i, DifferentiableAt ℝ (fun η ↦ flux1D g (U η) i) y)
    (hU_cont : ∀ j, Continuous (fun ξ ↦ U ξ j)) (hU0 : ∀ ξ, U ξ 0 ≠ 0)
    (hdU4 : Continuous (deriv (fun s ↦ U s 4))) (hf : Continuous f) (hdZ : Continuous (deriv Z)) :
    (∀ i, dUt i + deriv (fun η ↦ globalFlux1D g yHat f Z U η i) y = 0) ↔
      ∀ i, dUt i + deriv (fun η ↦ flux1D g (U η) i) y =
        ((powellMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ U η j) y) +
          source1D g (f y) (deriv Z y) (U y)) i := by
  refine forall_congr' fun i ↦ ?_; simp only [globalFlux1D_apply]
  rw [((hF i).hasDerivAt.fun_sub (hasDerivAt_globalR1D g yHat y i hU_cont hU0 hdU4 hf hdZ)).deriv]
  constructor <;> intro h <;> linarith
/-- Literal compact 1-D integral using $Q(\bm U) \bm U_\xi - \bm S(\bm U)$ as printed. -/
noncomputable def printedGlobalR1D (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ) (y : ℝ) :
    Fin 5 → ℝ := fun i ↦ ∫ ξ in yHat..y,
  ((powellMatrix1D (U ξ)).mulVec (fun j ↦ deriv (fun s ↦ U s j) ξ) -
    source1D g (f ξ) (deriv Z ξ) (U ξ)) i
@[simp, grind =] theorem printedGlobalR1D_apply (g yHat : ℝ) (f Z : ℝ → ℝ) (U : ℝ → Fin 5 → ℝ)
    (y : ℝ) (i : Fin 5) : printedGlobalR1D g yHat f Z U y i = ∫ ξ in yHat..y,
      ((powellMatrix1D (U ξ)).mulVec (fun j ↦ deriv (fun s ↦ U s j) ξ) -
        source1D g (f ξ) (deriv Z ξ) (U ξ)) i := by rfl
/-- Exact agreement of `printedGlobalR1D` and `globalR1D` whenever the source vector vanishes. -/
theorem printedGlobalR1D_eq_globalR1D_of_source_zero (g yHat : ℝ) {f Z : ℝ → ℝ}
    {U : ℝ → Fin 5 → ℝ} (y : ℝ) (hS : ∀ ξ, source1D g (f ξ) (deriv Z ξ) (U ξ) = 0) :
    printedGlobalR1D g yHat f Z U y = globalR1D g yHat f Z U y := by
  ext i; rw [printedGlobalR1D_apply, globalR1D_eq_integral_powell_add_source]
  congr 1; ext ξ; simp [hS ξ]
private theorem lakeAtRest1D_props :
    (∀ i, deriv (fun η ↦
      globalFlux1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η i) 1 = 0) ∧
    deriv (fun η ↦ (flux1D 1 (mrswState (2 - η) 0 0 0 0) -
      printedGlobalR1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η) 2) 1 = -2 := by
  have hF : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / 2 * (2 - s) ^ 2) (-1) 1 := by
    have h := (hasDerivAt_sq ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_sub (hasDerivAt_id 1)))
      |>.const_mul ((1 : ℝ) / 2)
    rw [show (-1 : ℝ) = (1 : ℝ) / 2 * (2 * ((2 : ℝ) - id 1) * (0 - 1)) by simp; norm_num]; exact h
  have hI : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (2 - t)) 1 1 := by
    have hc : Continuous (fun t : ℝ ↦ (2 : ℝ) - t) :=
      (continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).sub continuous_id
    have hi := (hc.integral_hasStrictDerivAt (0 : ℝ) 1).hasDerivAt; norm_num at hi; exact hi
  refine ⟨fun i ↦ ?_, ?_⟩
  · match i with
    | 0 | 1 | 3 | 4 => simp [globalR1D_def]
    | 2 => rw [show (fun η ↦ globalFlux1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η 2) =
        fun η ↦ (1 : ℝ) / 2 * (2 - η) ^ 2 - -∫ ξ in (0 : ℝ)..η, (2 - ξ) by
          ext η; simp [globalR1D_def], (hF.fun_sub hI.fun_neg).deriv]; norm_num
  · rw [show (fun η ↦ (flux1D 1 (mrswState (2 - η) 0 0 0 0) -
      printedGlobalR1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η) 2) =
        fun η ↦ (1 : ℝ) / 2 * (2 - η) ^ 2 - ∫ ξ in (0 : ℝ)..η, (2 - ξ) by ext η; simp,
      (hF.fun_sub hI).deriv]; norm_num
/-- Smooth positive lake-at-rest witness ($h(y) = 2 - y$, $Z(y) = y$, $y_0 = 1$) where
`globalFlux1D` has zero derivative while $\bm F - \bm R_{\mathrm{printed}}$ gives $-2$. -/
theorem exists_lakeAtRest_printedEq28_discrepancy :
    ∃ (h Z : ℝ → ℝ) (y₀ : ℝ), Differentiable ℝ h ∧ Differentiable ℝ Z ∧ 0 < h y₀ ∧
      (∀ y, h y + Z y = 2) ∧ (∀ i, deriv (fun η ↦
        globalFlux1D 1 0 0 Z (fun s ↦ mrswState (h s) 0 0 0 0) η i) y₀ = 0) ∧
      deriv (fun η ↦ (flux1D 1 (mrswState (h η) 0 0 0 0) -
        printedGlobalR1D 1 0 0 Z (fun s ↦ mrswState (h s) 0 0 0 0) η) 2) y₀ = -2 :=
  ⟨fun y ↦ 2 - y, id, 1, (differentiable_const (2 : ℝ)).sub differentiable_id, differentiable_id,
    by norm_num, fun y ↦ by simp, lakeAtRest1D_props.1, lakeAtRest1D_props.2⟩
/-- Exact `HasDerivAt` formula for `flux1D g (mrswState ...)` at points where $h(y) \neq 0$. -/
theorem hasDerivAt_flux1D_mrswState (g : ℝ) {h u v a b : ℝ → ℝ} {dh du dv da db y : ℝ}
    (hh : HasDerivAt h dh y) (hu : HasDerivAt u du y) (hv : HasDerivAt v dv y)
    (ha : HasDerivAt a da y) (hb : HasDerivAt b db y) (hh0 : h y ≠ 0) (i : Fin 5) :
    HasDerivAt (fun η ↦ flux1D g (mrswState (h η) (u η) (v η) (a η) (b η)) i)
      (vec5 (dh * v y + h y * dv) ((dh * u y + h y * du) * v y + h y * u y * dv -
        ((dh * a y + h y * da) * b y + h y * a y * db))
        (dh * v y ^ 2 + h y * (2 * v y * dv) + g / 2 * (2 * h y * dh) -
          (dh * b y ^ 2 + h y * (2 * b y * db)))
        ((dh * a y + h y * da) * v y + h y * a y * dv -
          ((dh * u y + h y * du) * b y + h y * u y * db)) 0 i) y := by
  match i with
  | 0 => simp only [flux1D_zero, mrswState_two, vec5_zero]; exact hh.fun_mul hv
  | 1 => simp only [flux1D_one, mrswState_zero, mrswState_one, mrswState_two, mrswState_three,
      mrswState_four, vec5_one]; exact hasDerivAt_fluxCross hh hu hv ha hb hh0
  | 2 => simp only [flux1D_two, mrswState_zero, mrswState_two, mrswState_four, vec5_two]
         exact hasDerivAt_fluxDiag g hh hv hb hh0
  | 3 => simp only [flux1D_three, mrswState_zero, mrswState_one, mrswState_two, mrswState_three,
      mrswState_four, vec5_three]; exact hasDerivAt_fluxCross hh ha hv hu hb hh0
  | 4 => simp only [flux1D_four, vec5_four]; exact hasDerivAt_const y (0 : ℝ)
/-- Pointwise 1-D equilibrium matrix identity $\bm F_y - (Q \bm U_y + \bm S) = M \bm E_y -
f h v\, \bm e_2$. -/
theorem flux1D_deriv_sub_eq_equilMatrix1D (g yHat : ℝ) {f Z h u v a b : ℝ → ℝ} {y : ℝ}
    (hh : DifferentiableAt ℝ h y) (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) (hZ : DifferentiableAt ℝ Z y)
    (hh0 : h y ≠ 0) (hf_cont : Continuous f) (hu_cont : Continuous u) (i : Fin 5) :
    let U := fun η ↦ mrswState (h η) (u η) (v η) (a η) (b η)
    let Evec := fun η ↦ equilVec1D (h η * v η) (u η)
      (contEquilEnergy1D g yHat f Z v h u b η) (a η) (h η * b η)
    deriv (fun η ↦ flux1D g (U η) i) y -
      ((powellMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ U η j) y) +
        source1D g (f y) (deriv Z y) (U y)) i =
      ((equilMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ Evec η j) y) -
        (f y * U y 2) • e2Vec1D) i := by
  intro U Evec
  have hF := (hasDerivAt_flux1D_mrswState g hh.hasDerivAt hu.hasDerivAt hv.hasDerivAt
    ha.hasDerivAt hb.hasDerivAt hh0 i).deriv
  have hdhv := (hh.hasDerivAt.fun_mul hv.hasDerivAt).deriv
  have hdhb := (hh.hasDerivAt.fun_mul hb.hasDerivAt).deriv
  have hdE := (hasDerivAt_contEquilEnergy1D g yHat hv.hasDerivAt hh.hasDerivAt hZ.hasDerivAt
    hb.hasDerivAt hf_cont hu_cont).deriv
  rw [hF]; dsimp only [U, Evec]
  match i with
  | 0 => simp [hdhv] | 4 => simp [hdhb] | 1 | 3 => simp [hdhv, hdhb]; field_simp [hh0]; ring
  | 2 => simp [-contEquilEnergy1D_apply, hdhv, hdhb, hdE]; field_simp [hh0]; ring
/-- Exact 1-D globalized flux derivative factorization $\bm K(\bm U)_y = M(\bm U) \bm E_y -
f h v\, \bm e_2$. -/
theorem globalFlux1D_deriv_eq_equilMatrix (g yHat : ℝ) {f Z h u v a b : ℝ → ℝ} (y : ℝ)
    (hh : Differentiable ℝ h) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hZ : Differentiable ℝ Z)
    (hdh : Continuous (deriv h)) (hdb : Continuous (deriv b)) (hdZ : Continuous (deriv Z))
    (hf : Continuous f) (hh0 : ∀ η, h η ≠ 0) (i : Fin 5) :
    let U := fun η ↦ mrswState (h η) (u η) (v η) (a η) (b η)
    let Evec := fun η ↦ equilVec1D (h η * v η) (u η)
      (contEquilEnergy1D g yHat f Z v h u b η) (a η) (h η * b η)
    deriv (fun η ↦ globalFlux1D g yHat f Z U η i) y =
      ((equilMatrix1D (U y)).mulVec (fun j ↦ deriv (fun η ↦ Evec η j) y) -
        (f y * U y 2) • e2Vec1D) i := by
  intro U Evec
  have hU_cont := continuous_mrswState hh.continuous hu.continuous hv.continuous ha.continuous
    hb.continuous
  have hdU4 : Continuous (deriv fun s ↦ U s 4) := by
    simp only [U, mrswState_four]; exact continuous_deriv_mul hh hb hdh hdb
  have hF := (hasDerivAt_flux1D_mrswState g (hh y).hasDerivAt (hu y).hasDerivAt
    (hv y).hasDerivAt (ha y).hasDerivAt (hb y).hasDerivAt (hh0 y) i).differentiableAt.hasDerivAt
  have hR := hasDerivAt_globalR1D g yHat y i hU_cont
    (fun ξ ↦ by simp only [mrswState_zero]; exact hh0 ξ) hdU4 hf hdZ
  simp only [globalFlux1D_apply]; rw [(hF.fun_sub hR).deriv]
  exact flux1D_deriv_sub_eq_equilMatrix1D g yHat (hh y) (hu y) (hv y) (ha y) (hb y) (hZ y)
    (hh0 y) hf hu.continuous i
/-- Equivalence of $M(\bm U) \bm E_y - f h v\, \bm e_2 = \bm 0$ at constant $(h v, E, h b)$ with
`IsSteadyLinearSystem1D`. -/
theorem equilMatrix1D_steady_iff_isSteadyLinearSystem1D (U : Fin 5 → ℝ) (f uy ay : ℝ) :
    (equilMatrix1D U).mulVec (equilVec1D 0 uy 0 ay 0) - (f * U 2) • e2Vec1D = 0 ↔
      IsSteadyLinearSystem1D (U 2) (U 4) f uy ay := by
  rw [funext_iff]; constructor
  · intro h; have h1 := h 1; have h3 := h 3; simp at h1 h3; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ i; match i with | 0 | 2 | 4 => simp | 1 | 3 => simp; linarith

/-! ### 2-D Flux Globalization, Nullspace Annihilation, and Quasi-1-D Steady States -/
/-- Continuous 2-D $x$-directional equilibrium energy $E^x(x, y)$. -/
noncomputable def contEquilEnergy2DX (g xHat : ℝ) (f : ℝ → ℝ) (Z h u v a : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  u p ^ 2 / 2 + g * (h p + Z p) - a p ^ 2 / 2 - ∫ ξ in xHat..p.1, f p.2 * v (ξ, p.2)
theorem contEquilEnergy2DX_def (g xHat : ℝ) (f : ℝ → ℝ) (Z h u v a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    contEquilEnergy2DX g xHat f Z h u v a p =
      u p ^ 2 / 2 + g * (h p + Z p) - a p ^ 2 / 2 - ∫ ξ in xHat..p.1, f p.2 * v (ξ, p.2) := by rfl
@[simp, grind =] theorem contEquilEnergy2DX_apply (g xHat : ℝ) (f : ℝ → ℝ)
    (Z h u v a : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : contEquilEnergy2DX g xHat f Z h u v a p =
      u p ^ 2 / 2 + g * (h p + Z p) - a p ^ 2 / 2 - ∫ ξ in xHat..p.1, f p.2 * v (ξ, p.2) := by rfl
/-- Continuous 2-D $y$-directional equilibrium energy $E^y(x, y)$. -/
noncomputable def contEquilEnergy2DY (g yHat : ℝ) (f : ℝ → ℝ) (Z h u v b : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  v p ^ 2 / 2 + g * (h p + Z p) - b p ^ 2 / 2 + ∫ η in yHat..p.2, f η * u (p.1, η)
theorem contEquilEnergy2DY_def (g yHat : ℝ) (f : ℝ → ℝ) (Z h u v b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    contEquilEnergy2DY g yHat f Z h u v b p =
      v p ^ 2 / 2 + g * (h p + Z p) - b p ^ 2 / 2 + ∫ η in yHat..p.2, f η * u (p.1, η) := by rfl
@[simp, grind =] theorem contEquilEnergy2DY_apply (g yHat : ℝ) (f : ℝ → ℝ)
    (Z h u v b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : contEquilEnergy2DY g yHat f Z h u v b p =
      v p ^ 2 / 2 + g * (h p + Z p) - b p ^ 2 / 2 + ∫ η in yHat..p.2, f η * u (p.1, η) := by rfl
/-- Global 2-D $x$-directional nonconservative and source integral vector $\bm R^x(\bm U)$. -/
noncomputable def globalR2DX (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ :=
  vec5 0 (-∫ ξ in xHat..p.1, (magA (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ -
      f p.2 * U (ξ, p.2) 2 + g * U (ξ, p.2) 0 * deriv (fun s ↦ Z (s, p.2)) ξ))
    (-∫ ξ in xHat..p.1, magB (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ)
    (-∫ ξ in xHat..p.1, velU (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ)
    (-∫ ξ in xHat..p.1, velV (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ)
theorem globalR2DX_def (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (U : ℝ × ℝ → Fin 5 → ℝ)
    (p : ℝ × ℝ) : globalR2DX g xHat f Z U p = vec5 0
      (-∫ ξ in xHat..p.1, (magA (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ -
        f p.2 * U (ξ, p.2) 2 + g * U (ξ, p.2) 0 * deriv (fun s ↦ Z (s, p.2)) ξ))
      (-∫ ξ in xHat..p.1, magB (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ)
      (-∫ ξ in xHat..p.1, velU (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ)
      (-∫ ξ in xHat..p.1, velV (U (ξ, p.2)) * deriv (fun s ↦ U (s, p.2) 3) ξ) := by rfl
/-- Componentwise identity `globalR2DX` $= \int_{\widehat{x}}^x (Q^x \bm U_\xi + \bm S^x)$. -/
theorem globalR2DX_eq_integral_powell_add_source (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    globalR2DX g xHat f Z U p i = ∫ ξ in xHat..p.1,
      ((powellMatrix2DX (U (ξ, p.2))).mulVec (fun j ↦ deriv (fun s ↦ U (s, p.2) j) ξ) +
        source2DX g (f p.2) (deriv (fun s ↦ Z (s, p.2)) ξ) (U (ξ, p.2))) i := by
  match i with
  | 0 => simp [globalR2DX_def]
  | 2 | 3 | 4 => simp [globalR2DX_def, ← intervalIntegral.integral_neg]
  | 1 => simp only [globalR2DX_def, vec5_one]; rw [← intervalIntegral.integral_neg]; congr 1
         ext ξ; simp; ring
/-- Global 2-D $y$-directional nonconservative and source integral vector $\bm R^y(\bm U)$. -/
noncomputable def globalR2DY (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ :=
  vec5 0 (-∫ η in yHat..p.2, magA (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η)
    (-∫ η in yHat..p.2, (magB (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η +
      f η * U (p.1, η) 1 + g * U (p.1, η) 0 * deriv (fun s ↦ Z (p.1, s)) η))
    (-∫ η in yHat..p.2, velU (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η)
    (-∫ η in yHat..p.2, velV (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η)
theorem globalR2DY_def (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ) (U : ℝ × ℝ → Fin 5 → ℝ)
    (p : ℝ × ℝ) : globalR2DY g yHat f Z U p = vec5 0
      (-∫ η in yHat..p.2, magA (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η)
      (-∫ η in yHat..p.2, (magB (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η +
        f η * U (p.1, η) 1 + g * U (p.1, η) 0 * deriv (fun s ↦ Z (p.1, s)) η))
      (-∫ η in yHat..p.2, velU (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η)
      (-∫ η in yHat..p.2, velV (U (p.1, η)) * deriv (fun s ↦ U (p.1, s) 4) η) := by rfl
/-- Componentwise identity `globalR2DY` $= \int_{\widehat{y}}^y (Q^y \bm U_\eta + \bm S^y)$. -/
theorem globalR2DY_eq_integral_powell_add_source (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    globalR2DY g yHat f Z U p i = ∫ η in yHat..p.2,
      ((powellMatrix2DY (U (p.1, η))).mulVec (fun j ↦ deriv (fun s ↦ U (p.1, s) j) η) +
        source2DY g (f η) (deriv (fun s ↦ Z (p.1, s)) η) (U (p.1, η))) i := by
  match i with
  | 0 => simp [globalR2DY_def]
  | 1 | 3 | 4 => simp [globalR2DY_def, ← intervalIntegral.integral_neg]
  | 2 => simp only [globalR2DY_def, vec5_two]; rw [← intervalIntegral.integral_neg]; congr 1
         ext η; simp; ring
/-- Globalized 2-D $x$-directional flux $\bm K^x(\bm U) = \bm F^x(\bm U) - \bm R^x(\bm U)$. -/
noncomputable def globalFlux2DX (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ := flux2DX g (U p) - globalR2DX g xHat f Z U p
theorem globalFlux2DX_def (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) :
    globalFlux2DX g xHat f Z U p = flux2DX g (U p) - globalR2DX g xHat f Z U p := by rfl
@[simp, grind =] theorem globalFlux2DX_apply (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    globalFlux2DX g xHat f Z U p i = flux2DX g (U p) i - globalR2DX g xHat f Z U p i := by rfl
/-- Globalized 2-D $y$-directional flux $\bm K^y(\bm U) = \bm F^y(\bm U) - \bm R^y(\bm U)$. -/
noncomputable def globalFlux2DY (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ := flux2DY g (U p) - globalR2DY g yHat f Z U p
theorem globalFlux2DY_def (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) :
    globalFlux2DY g yHat f Z U p = flux2DY g (U p) - globalR2DY g yHat f Z U p := by rfl
@[simp, grind =] theorem globalFlux2DY_apply (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    globalFlux2DY g yHat f Z U p i = flux2DY g (U p) i - globalR2DY g yHat f Z U p i := by rfl
private theorem hasDerivAt_flux2DX_mrswState (g : ℝ) {h u v a b : ℝ → ℝ} {dh du dv da db x : ℝ}
    (hh : HasDerivAt h dh x) (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x)
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hh0 : h x ≠ 0) (i : Fin 5) :
    HasDerivAt (fun ξ ↦ flux2DX g (mrswState (h ξ) (u ξ) (v ξ) (a ξ) (b ξ)) i)
      (vec5 (dh * u x + h x * du) (dh * u x ^ 2 + h x * (2 * u x * du) + g / 2 * (2 * h x * dh) -
        (dh * a x ^ 2 + h x * (2 * a x * da)))
        ((dh * u x + h x * du) * v x + h x * u x * dv -
          ((dh * a x + h x * da) * b x + h x * a x * db)) 0
        ((dh * b x + h x * db) * u x + h x * b x * du -
          ((dh * a x + h x * da) * v x + h x * a x * dv)) i) x := by
  match i with
  | 0 => simp only [flux2DX_zero, mrswState_one, vec5_zero]; exact hh.fun_mul hu
  | 1 => simp only [flux2DX_one, mrswState_zero, mrswState_one, mrswState_three, vec5_one]
         exact hasDerivAt_fluxDiag g hh hu ha hh0
  | 2 => simp only [flux2DX_two, mrswState_zero, mrswState_one, mrswState_two, mrswState_three,
      mrswState_four, vec5_two]; exact hasDerivAt_fluxCross hh hu hv ha hb hh0
  | 3 => simp only [flux2DX_three, vec5_three]; exact hasDerivAt_const x (0 : ℝ)
  | 4 => simp only [flux2DX_four, mrswState_zero, mrswState_one, mrswState_two, mrswState_three,
      mrswState_four, vec5_four]; exact hasDerivAt_fluxCross hh hb hu ha hv hh0
/-- Exact 2-D $x$-directional globalized flux factorization $\bm K^x(\bm U)_x = M^x \bm E^x_x$. -/
theorem globalFlux2DX_deriv_eq_equilMatrix (g xHat : ℝ) {f : ℝ → ℝ} {Z h u v a b : ℝ × ℝ → ℝ}
    (x y : ℝ) (hh : Differentiable ℝ fun ξ ↦ h (ξ, y)) (hu : Differentiable ℝ fun ξ ↦ u (ξ, y))
    (hv : Differentiable ℝ fun ξ ↦ v (ξ, y)) (ha : Differentiable ℝ fun ξ ↦ a (ξ, y))
    (hb : Differentiable ℝ fun ξ ↦ b (ξ, y)) (hZ : Differentiable ℝ fun ξ ↦ Z (ξ, y))
    (hdh : Continuous (deriv fun ξ ↦ h (ξ, y))) (hda : Continuous (deriv fun ξ ↦ a (ξ, y)))
    (hdZ : Continuous (deriv fun ξ ↦ Z (ξ, y))) (hh0 : ∀ ξ, h (ξ, y) ≠ 0) (i : Fin 5) :
    let U := fun p ↦ mrswState (h p) (u p) (v p) (a p) (b p)
    let ExVec := fun p ↦ equilVec2DX (h p * u p)
      (contEquilEnergy2DX g xHat f Z h u v a p) (v p) (h p * a p) (b p)
    deriv (fun ξ ↦ globalFlux2DX g xHat f Z U (ξ, y) i) x =
      ((equilMatrix2DX (U (x, y))).mulVec (fun j ↦ deriv (fun ξ ↦ ExVec (ξ, y) j) x)) i := by
  intro U ExVec
  have hU_cont := continuous_mrswState hh.continuous hu.continuous hv.continuous ha.continuous
    hb.continuous
  have hdU3 : Continuous (deriv fun s ↦ U (s, y) 3) := by
    simp only [U, mrswState_three]; exact continuous_deriv_mul hh ha hdh hda
  have hQ : Continuous (fun ξ ↦
      (powellMatrix2DX (U (ξ, y))).mulVec (fun j ↦ deriv (fun s ↦ U (s, y) j) ξ) i) := by
    simp_rw [powellMatrix2DX_mulVec]
    exact continuous_powellVec hU_cont (fun ξ ↦ by simp only [mrswState_zero]; exact hh0 ξ) hdU3 i
  have hS : Continuous (fun ξ ↦ source2DX g (f y) (deriv (fun s ↦ Z (s, y)) ξ) (U (ξ, y)) i) := by
    simp_rw [source2DX_def]; exact continuous_vec5 continuous_const
      ((continuous_const.mul (hU_cont 2)).sub ((continuous_const.mul (hU_cont 0)).mul hdZ))
      continuous_const continuous_const continuous_const i
  have hF := hasDerivAt_flux2DX_mrswState g (hh x).hasDerivAt (hu x).hasDerivAt
    (hv x).hasDerivAt (ha x).hasDerivAt (hb x).hasDerivAt (hh0 x) i
  have hR : HasDerivAt (fun ξ ↦ globalR2DX g xHat f Z U (ξ, y) i)
      (((powellMatrix2DX (U (x, y))).mulVec (fun j ↦ deriv (fun s ↦ U (s, y) j) x) +
        source2DX g (f y) (deriv (fun s ↦ Z (s, y)) x) (U (x, y))) i) x := by
    simp_rw [globalR2DX_eq_integral_powell_add_source]
    exact ((hQ.add hS).integral_hasStrictDerivAt xHat x).hasDerivAt
  have hdhu := ((hh x).hasDerivAt.fun_mul (hu x).hasDerivAt).deriv
  have hdha := ((hh x).hasDerivAt.fun_mul (ha x).hasDerivAt).deriv
  have hdEx : deriv (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) x =
      u (x, y) * deriv (fun ξ ↦ u (ξ, y)) x +
        g * (deriv (fun ξ ↦ h (ξ, y)) x + deriv (fun ξ ↦ Z (ξ, y)) x) -
        a (x, y) * deriv (fun ξ ↦ a (ξ, y)) x - f y * v (x, y) := by
    have h1 := hasDerivAt_contEquilEnergy1D g xHat (hu x).hasDerivAt (hh x).hasDerivAt
      (hZ x).hasDerivAt (ha x).hasDerivAt (continuous_const : Continuous fun _ : ℝ ↦ -f y)
      hv.continuous
    rw [show (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) =
      contEquilEnergy1D g xHat (fun _ ↦ -f y) (fun ξ ↦ Z (ξ, y)) (fun ξ ↦ u (ξ, y))
        (fun ξ ↦ h (ξ, y)) (fun ξ ↦ v (ξ, y)) (fun ξ ↦ a (ξ, y)) by
          ext ξ; simp [intervalIntegral.integral_neg]; ring, h1.deriv]; ring
  simp only [globalFlux2DX_apply]; rw [(hF.fun_sub hR).deriv]; dsimp only [U, ExVec]
  match i with
  | 0 => simp [hdhu] | 3 => simp [hdha]
  | 1 => simp [-contEquilEnergy2DX_apply, hdhu, hdha, hdEx]; field_simp [hh0 x]; ring
  | 2 | 4 => simp [hdhu, hdha]; field_simp [hh0 x]; ring
/-- Exact 2-D $y$-directional globalized flux factorization $\bm K^y(\bm U)_y = M^y \bm E^y_y$. -/
theorem globalFlux2DY_deriv_eq_equilMatrix (g yHat : ℝ) {f : ℝ → ℝ} {Z h u v a b : ℝ × ℝ → ℝ}
    (x y : ℝ) (hh : Differentiable ℝ fun η ↦ h (x, η)) (hu : Differentiable ℝ fun η ↦ u (x, η))
    (hv : Differentiable ℝ fun η ↦ v (x, η)) (ha : Differentiable ℝ fun η ↦ a (x, η))
    (hb : Differentiable ℝ fun η ↦ b (x, η)) (hZ : Differentiable ℝ fun η ↦ Z (x, η))
    (hdh : Continuous (deriv fun η ↦ h (x, η))) (hdb : Continuous (deriv fun η ↦ b (x, η)))
    (hdZ : Continuous (deriv fun η ↦ Z (x, η))) (hf : Continuous f) (hh0 : ∀ η, h (x, η) ≠ 0)
    (i : Fin 5) :
    let U := fun p ↦ mrswState (h p) (u p) (v p) (a p) (b p)
    let EyVec := fun p ↦ equilVec2DY (h p * v p) (u p)
      (contEquilEnergy2DY g yHat f Z h u v b p) (a p) (h p * b p)
    deriv (fun η ↦ globalFlux2DY g yHat f Z U (x, η) i) y =
      ((equilMatrix2DY (U (x, y))).mulVec (fun j ↦ deriv (fun η ↦ EyVec (x, η) j) y)) i := by
  intro U EyVec
  have hm (k : Fin 5) (f' : ℝ → ℝ) (hf' : Continuous f') (hR : ∀ η,
      globalR2DY g yHat f Z U (x, η) k =
        globalR1D g yHat f' (fun s ↦ Z (x, s)) (fun s ↦ U (x, s)) η k) :
      deriv (fun η ↦ globalFlux2DY g yHat f Z U (x, η) k) y =
        ((equilMatrix1D (U (x, y))).mulVec (fun j ↦ deriv (fun η ↦ equilVec1D
          (h (x, η) * v (x, η)) (u (x, η)) (contEquilEnergy1D g yHat f' (fun s ↦ Z (x, s))
            (fun s ↦ v (x, s)) (fun s ↦ h (x, s)) (fun s ↦ u (x, s)) (fun s ↦ b (x, s)) η)
          (a (x, η)) (h (x, η) * b (x, η)) j) y) - (f' y * U (x, y) 2) • e2Vec1D) k := by
    have h1 := globalFlux1D_deriv_eq_equilMatrix g yHat y hh hu hv ha hb hZ hdh hdb hdZ hf' hh0 k
    rw [show (fun η ↦ globalFlux2DY g yHat f Z U (x, η) k) =
      fun η ↦ globalFlux1D g yHat f' (fun s ↦ Z (x, s)) (fun s ↦ U (x, s)) η k by
        ext η; simp [hR η]]; dsimp only [U] at h1 ⊢; exact h1
  match i with
  | 0 => rw [hm 0 f hf fun _ ↦ by simp [globalR2DY_def, globalR1D_def]]; dsimp only [EyVec]; simp
  | 1 => rw [hm 1 0 continuous_const fun _ ↦ by simp [globalR2DY_def, globalR1D_def]]
         dsimp only [EyVec]; simp
  | 2 => rw [hm 2 f hf fun _ ↦ by simp [globalR2DY_def, globalR1D_def]]; dsimp only [EyVec]; simp
  | 3 => rw [hm 3 f hf fun _ ↦ by simp [globalR2DY_def, globalR1D_def]]; dsimp only [EyVec]; simp
  | 4 => rw [hm 4 f hf fun _ ↦ by simp [globalR2DY_def, globalR1D_def]]; dsimp only [EyVec]; simp
/-- Tangential nullspace property of $M^y(\bm U)$ when $h v = 0$ and $h b = 0$. -/
theorem equilMatrix2DY_mulVec_tangential_eq_zero {U : Fin 5 → ℝ}
    (hhv : U 2 = 0) (hhb : U 4 = 0) (du da : ℝ) :
    (equilMatrix2DY U).mulVec (vec5 0 du 0 da 0) = 0 := by
  ext i; match i with | 0 | 1 | 2 | 3 | 4 => simp [hhv, hhb]
/-- Tangential nullspace property of $M^x(\bm U)$ when $h u = 0$ and $h a = 0$. -/
theorem equilMatrix2DX_mulVec_tangential_eq_zero {U : Fin 5 → ℝ}
    (hhu : U 1 = 0) (hha : U 3 = 0) (dv db : ℝ) :
    (equilMatrix2DX U).mulVec (vec5 0 0 dv 0 db) = 0 := by
  ext i; match i with | 0 | 1 | 2 | 3 | 4 => simp [hhu, hha]
/-- First quasi-1-D steady-state family aligned with zonal flow: $(h u)_x \equiv 0$, $v \equiv 0$,
$(h a)_x \equiv 0$, $b \equiv 0$, $E^x_x \equiv 0$, and $E^y_y \equiv 0$. -/
def IsQuasi1DSteadyX (g xHat yHat : ℝ) (f : ℝ → ℝ) (Z h u v a b : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y, deriv (fun ξ ↦ h (ξ, y) * u (ξ, y)) x = 0) ∧ (∀ p, v p = 0) ∧
  (∀ x y, deriv (fun ξ ↦ h (ξ, y) * a (ξ, y)) x = 0) ∧ (∀ p, b p = 0) ∧
  (∀ x y, deriv (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) x = 0) ∧
  (∀ x y, deriv (fun η ↦ contEquilEnergy2DY g yHat f Z h u v b (x, η)) y = 0)
@[simp, grind =] theorem isQuasi1DSteadyX_iff (g xHat yHat : ℝ) (f : ℝ → ℝ)
    (Z h u v a b : ℝ × ℝ → ℝ) : IsQuasi1DSteadyX g xHat yHat f Z h u v a b ↔
      (∀ x y, deriv (fun ξ ↦ h (ξ, y) * u (ξ, y)) x = 0) ∧ (∀ p, v p = 0) ∧
      (∀ x y, deriv (fun ξ ↦ h (ξ, y) * a (ξ, y)) x = 0) ∧ (∀ p, b p = 0) ∧
      (∀ x y, deriv (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) x = 0) ∧
      (∀ x y, deriv (fun η ↦ contEquilEnergy2DY g yHat f Z h u v b (x, η)) y = 0) := by rfl
/-- Second quasi-1-D steady-state family aligned with meridional flow: $u \equiv 0$,
$(h v)_y \equiv 0$, $a \equiv 0$, $(h b)_y \equiv 0$, $E^x_x \equiv 0$, and $E^y_y \equiv 0$. -/
def IsQuasi1DSteadyY (g xHat yHat : ℝ) (f : ℝ → ℝ) (Z h u v a b : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, u p = 0) ∧ (∀ x y, deriv (fun η ↦ h (x, η) * v (x, η)) y = 0) ∧
  (∀ p, a p = 0) ∧ (∀ x y, deriv (fun η ↦ h (x, η) * b (x, η)) y = 0) ∧
  (∀ x y, deriv (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) x = 0) ∧
  (∀ x y, deriv (fun η ↦ contEquilEnergy2DY g yHat f Z h u v b (x, η)) y = 0)
@[simp, grind =] theorem isQuasi1DSteadyY_iff (g xHat yHat : ℝ) (f : ℝ → ℝ)
    (Z h u v a b : ℝ × ℝ → ℝ) : IsQuasi1DSteadyY g xHat yHat f Z h u v a b ↔
      (∀ p, u p = 0) ∧ (∀ x y, deriv (fun η ↦ h (x, η) * v (x, η)) y = 0) ∧
      (∀ p, a p = 0) ∧ (∀ x y, deriv (fun η ↦ h (x, η) * b (x, η)) y = 0) ∧
      (∀ x y, deriv (fun ξ ↦ contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) x = 0) ∧
      (∀ x y, deriv (fun η ↦ contEquilEnergy2DY g yHat f Z h u v b (x, η)) y = 0) := by rfl
/-- Exact vanishing of both $\bm K^x(\bm U)_x$ and $\bm K^y(\bm U)_y$ on `IsQuasi1DSteadyX`. -/
theorem globalFlux2D_deriv_eq_zero_of_isQuasi1DSteadyX (g xHat yHat : ℝ) {f : ℝ → ℝ}
    {Z h u v a b : ℝ × ℝ → ℝ} (hsteady : IsQuasi1DSteadyX g xHat yHat f Z h u v a b) (x y : ℝ)
    (hh_x : Differentiable ℝ fun ξ ↦ h (ξ, y)) (hu_x : Differentiable ℝ fun ξ ↦ u (ξ, y))
    (ha_x : Differentiable ℝ fun ξ ↦ a (ξ, y)) (hZ_x : Differentiable ℝ fun ξ ↦ Z (ξ, y))
    (hdh_x : Continuous (deriv fun ξ ↦ h (ξ, y))) (hda_x : Continuous (deriv fun ξ ↦ a (ξ, y)))
    (hdZ_x : Continuous (deriv fun ξ ↦ Z (ξ, y))) (hh_y : Differentiable ℝ fun η ↦ h (x, η))
    (hu_y : Differentiable ℝ fun η ↦ u (x, η)) (ha_y : Differentiable ℝ fun η ↦ a (x, η))
    (hZ_y : Differentiable ℝ fun η ↦ Z (x, η)) (hdh_y : Continuous (deriv fun η ↦ h (x, η)))
    (hdZ_y : Continuous (deriv fun η ↦ Z (x, η))) (hf : Continuous f) (hh0 : ∀ p, h p ≠ 0)
    (i : Fin 5) :
    let U := fun p ↦ mrswState (h p) (u p) (v p) (a p) (b p)
    deriv (fun ξ ↦ globalFlux2DX g xHat f Z U (ξ, y) i) x = 0 ∧
      deriv (fun η ↦ globalFlux2DY g yHat f Z U (x, η) i) y = 0 := by
  intro U; rcases hsteady with ⟨hhu_x, hv0, hha_x, hb0, hEx_x, hEy_y⟩
  have hdb_y : Continuous (deriv fun η ↦ b (x, η)) := by
    rw [show (fun η ↦ b (x, η)) = fun _ ↦ (0 : ℝ) from funext fun η ↦ hb0 (x, η)]
    simp [continuous_const]
  refine ⟨?_, ?_⟩
  · rw [globalFlux2DX_deriv_eq_equilMatrix g xHat x y hh_x hu_x (by simp [hv0]) ha_x
      (by simp [hb0]) hZ_x hdh_x hda_x hdZ_x (fun ξ ↦ hh0 (ξ, y)) i]
    have hdEx : (fun j ↦ deriv (fun ξ ↦ equilVec2DX (h (ξ, y) * u (ξ, y))
        (contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) (v (ξ, y)) (h (ξ, y) * a (ξ, y))
        (b (ξ, y)) j) x) = 0 := by
      ext j; match j with
      | 0 => simp only [equilVec2DX_zero, Pi.zero_apply]; exact hhu_x x y
      | 1 => simp only [equilVec2DX_one, Pi.zero_apply]; exact hEx_x x y
      | 2 => simp [hv0] | 4 => simp [hb0]
      | 3 => simp only [equilVec2DX_three, Pi.zero_apply]; exact hha_x x y
    rw [hdEx, Matrix.mulVec_zero, Pi.zero_apply]
  · rw [globalFlux2DY_deriv_eq_equilMatrix g yHat x y hh_y hu_y (by simp [hv0]) ha_y
      (by simp [hb0]) hZ_y hdh_y hdb_y hdZ_y hf (fun η ↦ hh0 (x, η)) i]
    have hdEy : (fun j ↦ deriv (fun η ↦ equilVec2DY (h (x, η) * v (x, η)) (u (x, η))
        (contEquilEnergy2DY g yHat f Z h u v b (x, η)) (a (x, η)) (h (x, η) * b (x, η)) j) y) =
        vec5 0 (deriv (fun η ↦ u (x, η)) y) 0 (deriv (fun η ↦ a (x, η)) y) 0 := by
      ext j; match j with
      | 0 => simp [hv0] | 1 | 3 => simp | 4 => simp [hb0]
      | 2 => simp only [equilVec2DY_apply, equilVec1D_two, vec5_two]; exact hEy_y x y
    rw [hdEy, equilMatrix2DY_mulVec_tangential_eq_zero (by simp [hv0]) (by simp [hb0]),
      Pi.zero_apply]
/-- Exact vanishing of both $\bm K^x(\bm U)_x$ and $\bm K^y(\bm U)_y$ on `IsQuasi1DSteadyY`. -/
theorem globalFlux2D_deriv_eq_zero_of_isQuasi1DSteadyY (g xHat yHat : ℝ) {f : ℝ → ℝ}
    {Z h u v a b : ℝ × ℝ → ℝ} (hsteady : IsQuasi1DSteadyY g xHat yHat f Z h u v a b) (x y : ℝ)
    (hh_x : Differentiable ℝ fun ξ ↦ h (ξ, y)) (hv_x : Differentiable ℝ fun ξ ↦ v (ξ, y))
    (hb_x : Differentiable ℝ fun ξ ↦ b (ξ, y)) (hZ_x : Differentiable ℝ fun ξ ↦ Z (ξ, y))
    (hdh_x : Continuous (deriv fun ξ ↦ h (ξ, y))) (hdZ_x : Continuous (deriv fun ξ ↦ Z (ξ, y)))
    (hh_y : Differentiable ℝ fun η ↦ h (x, η)) (hv_y : Differentiable ℝ fun η ↦ v (x, η))
    (hb_y : Differentiable ℝ fun η ↦ b (x, η)) (hZ_y : Differentiable ℝ fun η ↦ Z (x, η))
    (hdh_y : Continuous (deriv fun η ↦ h (x, η))) (hdb_y : Continuous (deriv fun η ↦ b (x, η)))
    (hdZ_y : Continuous (deriv fun η ↦ Z (x, η))) (hf : Continuous f) (hh0 : ∀ p, h p ≠ 0)
    (i : Fin 5) :
    let U := fun p ↦ mrswState (h p) (u p) (v p) (a p) (b p)
    deriv (fun ξ ↦ globalFlux2DX g xHat f Z U (ξ, y) i) x = 0 ∧
      deriv (fun η ↦ globalFlux2DY g yHat f Z U (x, η) i) y = 0 := by
  intro U; rcases hsteady with ⟨hu0, hhv_y, ha0, hhb_y, hEx_x, hEy_y⟩
  have hda_x : Continuous (deriv fun ξ ↦ a (ξ, y)) := by
    rw [show (fun ξ ↦ a (ξ, y)) = fun _ ↦ (0 : ℝ) from funext fun η ↦ ha0 (η, y)]
    simp [continuous_const]
  refine ⟨?_, ?_⟩
  · rw [globalFlux2DX_deriv_eq_equilMatrix g xHat x y hh_x (by simp [hu0]) hv_x (by simp [ha0])
      hb_x hZ_x hdh_x hda_x hdZ_x (fun ξ ↦ hh0 (ξ, y)) i]
    have hdEx : (fun j ↦ deriv (fun ξ ↦ equilVec2DX (h (ξ, y) * u (ξ, y))
        (contEquilEnergy2DX g xHat f Z h u v a (ξ, y)) (v (ξ, y)) (h (ξ, y) * a (ξ, y))
        (b (ξ, y)) j) x) =
        vec5 0 0 (deriv (fun ξ ↦ v (ξ, y)) x) 0 (deriv (fun ξ ↦ b (ξ, y)) x) := by
      ext j; match j with
      | 0 => simp [hu0] | 1 => simp only [equilVec2DX_one, vec5_one]; exact hEx_x x y
      | 2 | 4 => simp | 3 => simp [ha0]
    rw [hdEx, equilMatrix2DX_mulVec_tangential_eq_zero (by simp [hu0]) (by simp [ha0]),
      Pi.zero_apply]
  · rw [globalFlux2DY_deriv_eq_equilMatrix g yHat x y hh_y (by simp [hu0]) hv_y (by simp [ha0])
      hb_y hZ_y hdh_y hdb_y hdZ_y hf (fun η ↦ hh0 (x, η)) i]
    have hdEy : (fun j ↦ deriv (fun η ↦ equilVec2DY (h (x, η) * v (x, η)) (u (x, η))
        (contEquilEnergy2DY g yHat f Z h u v b (x, η)) (a (x, η)) (h (x, η) * b (x, η)) j) y) =
        0 := by
      ext j; match j with
      | 0 => simp only [equilVec2DY_apply, equilVec1D_zero, Pi.zero_apply]; exact hhv_y x y
      | 1 => simp [hu0] | 3 => simp [ha0]
      | 2 => simp only [equilVec2DY_apply, equilVec1D_two, Pi.zero_apply]; exact hEy_y x y
      | 4 => simp only [equilVec2DY_apply, equilVec1D_four, Pi.zero_apply]; exact hhb_y x y
    rw [hdEy, Matrix.mulVec_zero, Pi.zero_apply]
/-- Literal compact 2-D $x$-integral using $Q^x \bm U_\xi - \bm S^x$ as printed. -/
noncomputable def printedGlobalR2DX (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ := fun i ↦ ∫ ξ in xHat..p.1,
  ((powellMatrix2DX (U (ξ, p.2))).mulVec (fun j ↦ deriv (fun s ↦ U (s, p.2) j) ξ) -
    source2DX g (f p.2) (deriv (fun s ↦ Z (s, p.2)) ξ) (U (ξ, p.2))) i
@[simp, grind =] theorem printedGlobalR2DX_apply (g xHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    printedGlobalR2DX g xHat f Z U p i = ∫ ξ in xHat..p.1,
      ((powellMatrix2DX (U (ξ, p.2))).mulVec (fun j ↦ deriv (fun s ↦ U (s, p.2) j) ξ) -
        source2DX g (f p.2) (deriv (fun s ↦ Z (s, p.2)) ξ) (U (ξ, p.2))) i := by rfl
/-- Literal compact 2-D $y$-integral using $Q^y \bm U_\eta - \bm S^y$ as printed. -/
noncomputable def printedGlobalR2DY (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) : Fin 5 → ℝ := fun i ↦ ∫ η in yHat..p.2,
  ((powellMatrix2DY (U (p.1, η))).mulVec (fun j ↦ deriv (fun s ↦ U (p.1, s) j) η) -
    source2DY g (f η) (deriv (fun s ↦ Z (p.1, s)) η) (U (p.1, η))) i
@[simp, grind =] theorem printedGlobalR2DY_apply (g yHat : ℝ) (f : ℝ → ℝ) (Z : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → Fin 5 → ℝ) (p : ℝ × ℝ) (i : Fin 5) :
    printedGlobalR2DY g yHat f Z U p i = ∫ η in yHat..p.2,
      ((powellMatrix2DY (U (p.1, η))).mulVec (fun j ↦ deriv (fun s ↦ U (p.1, s) j) η) -
        source2DY g (f η) (deriv (fun s ↦ Z (p.1, s)) η) (U (p.1, η))) i := by rfl
/-- Smooth positive 2-D lake-at-rest witness ($h(x, y) = 2 - x y$, $Z(x, y) = x y$ at $(1, 1)$)
where `globalFlux2DX` and `globalFlux2DY` have zero directional derivatives while the printed
$-S^x, -S^y$ formulas yield $-2 \neq 0$. -/
theorem exists_lakeAtRest_printedEq37_discrepancy :
    ∃ (h Z : ℝ × ℝ → ℝ) (x₀ y₀ : ℝ), 0 < h (x₀, y₀) ∧ (∀ p, h p + Z p = 2) ∧
      (∀ i, deriv (fun ξ ↦
        globalFlux2DX 1 0 0 Z (fun p ↦ mrswState (h p) 0 0 0 0) (ξ, y₀) i) x₀ = 0) ∧
      (∀ i, deriv (fun η ↦
        globalFlux2DY 1 0 0 Z (fun p ↦ mrswState (h p) 0 0 0 0) (x₀, η) i) y₀ = 0) ∧
      deriv (fun ξ ↦ (flux2DX 1 (mrswState (h (ξ, y₀)) 0 0 0 0) -
        printedGlobalR2DX 1 0 0 Z (fun p ↦ mrswState (h p) 0 0 0 0) (ξ, y₀)) 1) x₀ = -2 ∧
      deriv (fun η ↦ (flux2DY 1 (mrswState (h (x₀, η)) 0 0 0 0) -
        printedGlobalR2DY 1 0 0 Z (fun p ↦ mrswState (h p) 0 0 0 0) (x₀, η)) 2) y₀ = -2 := by
  let h : ℝ × ℝ → ℝ := fun p ↦ 2 - p.1 * p.2; let Z : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  let U : ℝ × ℝ → Fin 5 → ℝ := fun p ↦ mrswState (h p) 0 0 0 0
  refine ⟨h, Z, 1, 1, by norm_num [h], fun p ↦ by simp [h, Z], fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · match i with
    | 0 | 2 | 3 | 4 => simp [globalR2DX_def, h, Z]
    | 1 => rw [show (fun ξ ↦ globalFlux2DX 1 0 0 Z U (ξ, 1) 1) =
        fun ξ ↦ globalFlux1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) ξ 2 by
          ext ξ; simp [globalR2DX_def, globalR1D_def, U, h, Z]]; exact lakeAtRest1D_props.1 2
  · rw [show (fun η ↦ globalFlux2DY 1 0 0 Z U (1, η) i) =
      fun η ↦ globalFlux1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η i by
        ext η; simp [globalR2DY_def, globalR1D_def, U, h, Z]]; exact lakeAtRest1D_props.1 i
  · rw [show (fun ξ ↦ (flux2DX 1 (U (ξ, 1)) - printedGlobalR2DX 1 0 0 Z U (ξ, 1)) 1) =
      fun ξ ↦ (flux1D 1 (mrswState (2 - ξ) 0 0 0 0) -
        printedGlobalR1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) ξ) 2 by ext ξ; simp [U, h, Z]]
    exact lakeAtRest1D_props.2
  · rw [show (fun η ↦ (flux2DY 1 (U (1, η)) - printedGlobalR2DY 1 0 0 Z U (1, η)) 2) =
      fun η ↦ (flux1D 1 (mrswState (2 - η) 0 0 0 0) -
        printedGlobalR1D 1 0 0 id (fun s ↦ mrswState (2 - s) 0 0 0 0) η) 2 by ext η; simp [U, h, Z]]
    exact lakeAtRest1D_props.2

end Papers.arxiv_2312_02881
