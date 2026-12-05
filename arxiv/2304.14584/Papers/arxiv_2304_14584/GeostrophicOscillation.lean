module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Antwan D. Clark, "Analysing the
   impact of bottom friction on shallow water waves over idealised bottom topographies",
   arXiv:2304.14584 (v1), https://arxiv.org/abs/2304.14584, DOI:
   https://doi.org/10.1080/03091929.2023.2204430. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14584.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inertial Geostrophic Oscillatory Behaviour

Section 3.1, Appendix B, and Appendix C of Chang Liu and Antwan D. Clark (`arXiv:2304.14584v1`),
proved under standard Lean axioms:
* Initial Conditions I–IV: `condI_u₀`, `condI_v₀`, `condI_h₀`, `condII_u₀`, `condIII_h₀`,
  `condIV_h₀`, with API `condI_u₀_def`, `condI_v₀_def`, `condI_h₀_def`, `condII_u₀_def`,
  `condIII_h₀_def`, `condIV_h₀_def`, `condI_u₀_apply`, `condI_v₀_apply`, `condI_h₀_apply`,
  `condII_u₀_apply`, `condIII_h₀_apply`, `condIV_h₀_apply`, and partial checks
  `condI_ic_partials`, `condII_ic_partials`, `condIII_ic_partials`, `condIV_ic_partials`.
* Reduced ODE matrix and exponential: `geoMatrix`, `geoMatrix_def`, `geoForcing`,
  `geoForcing_def`, `geoExactMatrixExp`, `geoExactMatrixExp_def`, `geoExactMatrixExp_zero`,
  `hasDerivAt_geoExactMatrixExp_apply`, and `exp_geoMatrix_eq`.
* Lemma 2 (`admSeq_succ_eq`, `lemma2_partialDeriv_coeff_sin`) and Theorem 2
  (`thm2_admSeq_summable`, `thm2_adm_order_n_sin`, `thm2_explicit_solution_sin`).
* Corollary 1 with sharp `C_∞` repair and counterexample: `geoLimitU`, `geoLimitU_def`,
  `geoLimitV`, `geoLimitV_def`, `geoGrowthRate`, `geoGrowthRate_def`, `geoTransientOffset`,
  `geoTransientOffset_def`, `geoTransientOffset_eq`, `cor1_linear_growing`,
  `cor1_growthRate_zero_fBar`, and `cor1_printed_offset_counterexample`.
* Condition I–IV instantiations (`GeoOscSolution`, `geoOscSolution_iff`, `thm2_condI`,
  `thm2_condII`, `thm2_condIII`, `thm2_condIV`, `GeoLinearGrowth`, `geoLinearGrowth_iff`,
  `cor1_condI`, `cor1_condII`, `cor1_condIII`, `cor1_condIV`) and non-vacuity witness
  (`thm2_cor1_nonvacuous`).
-/

public section

namespace Papers.arxiv_2304_14584

open Filter MeasureTheory
open scoped Matrix Topology

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
private lemma vec3_eval {α : Type*} (a b c : α) :
    ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩
private lemma dx_affine_fn (a b c : ℝ) : dx (fun x y ↦ a + b * x + c * y) = fun _ _ ↦ b :=
  funext fun x ↦ funext (dx_affine a b c x)
private lemma dy_affine_fn (a b c : ℝ) : dy (fun x y ↦ a + b * x + c * y) = fun _ _ ↦ c :=
  funext fun x ↦ funext (dy_affine a b c x)
/-! ### 1. Initial conditions I–IV (`eq:IC_cond_I`–`eq:IC_cond_IV`) -/
/-- Condition I initial x-velocity `u₀(x, y) = -h̃y / (F² fBar)` (`eq:IC_cond_I`). -/
noncomputable def condI_u₀ (F fBar hy : ℝ) : ℝ → ℝ → ℝ := fun _ _ ↦ -hy / (F ^ 2 * fBar)
/-- Condition I initial y-velocity `v₀(x, y) = h̃x / (F² fBar)` (`eq:IC_cond_I`). -/
noncomputable def condI_v₀ (F fBar hx : ℝ) : ℝ → ℝ → ℝ := fun _ _ ↦ hx / (F ^ 2 * fBar)
/-- Condition I and II initial free-surface height `h₀(x, y) = h̃x x + h̃y y` (`eq:IC_cond_I`). -/
def condI_h₀ (hx hy : ℝ) : ℝ → ℝ → ℝ := fun x y ↦ hx * x + hy * y
/-- Condition II–IV initial velocity `u₀ = v₀ = 0` (`eq:IC_cond_II`–`eq:IC_cond_IV`). -/
def condII_u₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- Condition III initial free-surface height `h₀(x, y) = h̃x x` (`eq:IC_cond_III`). -/
def condIII_h₀ (hx : ℝ) : ℝ → ℝ → ℝ := fun x _ ↦ hx * x
/-- Condition IV initial free-surface height `h₀(x, y) = h̃y y` (`eq:IC_cond_IV`). -/
def condIV_h₀ (hy : ℝ) : ℝ → ℝ → ℝ := fun _ y ↦ hy * y

/-- Unfolding equation for `condI_u₀`. -/
theorem condI_u₀_def (F fBar hy : ℝ) : condI_u₀ F fBar hy = fun _ _ ↦ -hy / (F ^ 2 * fBar) := by rfl
/-- Unfolding equation for `condI_v₀`. -/
theorem condI_v₀_def (F fBar hx : ℝ) : condI_v₀ F fBar hx = fun _ _ ↦ hx / (F ^ 2 * fBar) := by rfl
/-- Unfolding equation for `condI_h₀`. -/
theorem condI_h₀_def (hx hy : ℝ) : condI_h₀ hx hy = fun x y ↦ hx * x + hy * y := by rfl
/-- Unfolding equation for `condII_u₀`. -/
theorem condII_u₀_def : condII_u₀ = fun _ _ ↦ 0 := by rfl
/-- Unfolding equation for `condIII_h₀`. -/
theorem condIII_h₀_def (hx : ℝ) : condIII_h₀ hx = fun x _ ↦ hx * x := by rfl
/-- Unfolding equation for `condIV_h₀`. -/
theorem condIV_h₀_def (hy : ℝ) : condIV_h₀ hy = fun _ y ↦ hy * y := by rfl
@[simp] theorem condI_u₀_apply (F fBar hy x y : ℝ) :
    condI_u₀ F fBar hy x y = -hy / (F ^ 2 * fBar) := by rfl
@[simp] theorem condI_v₀_apply (F fBar hx x y : ℝ) :
    condI_v₀ F fBar hx x y = hx / (F ^ 2 * fBar) := by rfl
@[simp] theorem condI_h₀_apply (hx hy x y : ℝ) : condI_h₀ hx hy x y = hx * x + hy * y := by rfl
@[simp] theorem condII_u₀_apply (x y : ℝ) : condII_u₀ x y = 0 := by rfl
@[simp] theorem condIII_h₀_apply (hx x y : ℝ) : condIII_h₀ hx x y = hx * x := by rfl
@[simp] theorem condIV_h₀_apply (hy x y : ℝ) : condIV_h₀ hy x y = hy * y := by rfl

private lemma affine_ic_props (a b c : ℝ) :
    ContDiff ℝ 2 (Function.uncurry fun x y : ℝ ↦ a + b * x + c * y) ∧
    (∀ x y, dx (dx (fun s t ↦ a + b * s + c * t)) x y = 0) ∧
    (∀ x y, dy (dy (fun s t ↦ a + b * s + c * t)) x y = 0) ∧
    (∀ x y, dx (dy (fun s t ↦ a + b * s + c * t)) x y = 0) :=
  ⟨contDiff_affine a b c, fun x y ↦ by rw [dx_affine_fn, dx_const],
    fun x y ↦ by rw [dy_affine_fn, dy_const], fun x y ↦ by rw [dy_affine_fn, dx_const]⟩
private lemma cond0uv_ic_partials {h₀ : ℝ → ℝ → ℝ} (b c : ℝ)
    (hh : h₀ = fun x y ↦ 0 + b * x + c * y) :
    ContDiff ℝ 1 (Function.uncurry condII_u₀) ∧ ContDiff ℝ 2 (Function.uncurry h₀) ∧
    (∀ x y, dx condII_u₀ x y = 0 ∧ dx (dx h₀) x y = 0) ∧
    (∀ x y, dy condII_u₀ x y = 0 ∧ dy (dy h₀) x y = 0) ∧ (∀ x y, dx (dy h₀) x y = 0) := by
  subst hh; rw [condII_u₀_def]; obtain ⟨hc, hxx, hyy, hxy⟩ := affine_ic_props 0 b c
  exact ⟨contDiff_const, hc, fun x y ↦ ⟨dx_const _ x y, hxx x y⟩,
    fun x y ↦ ⟨dy_const _ x y, hyy x y⟩, hxy⟩

/-- Condition I initial fields (`eq:IC_cond_I`) satisfy Lemma 2's partial conditions. -/
theorem condI_ic_partials (F fBar hx hy : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (condI_u₀ F fBar hy)) ∧
    ContDiff ℝ 1 (Function.uncurry (condI_v₀ F fBar hx)) ∧
    ContDiff ℝ 2 (Function.uncurry (condI_h₀ hx hy)) ∧
    (∀ x y, dx (condI_u₀ F fBar hy) x y = 0 ∧ dx (condI_v₀ F fBar hx) x y = 0 ∧
      dx (dx (condI_h₀ hx hy)) x y = 0) ∧
    (∀ x y, dy (condI_u₀ F fBar hy) x y = 0 ∧ dy (condI_v₀ F fBar hx) x y = 0 ∧
      dy (dy (condI_h₀ hx hy)) x y = 0) ∧ (∀ x y, dx (dy (condI_h₀ hx hy)) x y = 0) := by
  obtain ⟨hc, hxx, hyy, hxy⟩ := affine_ic_props 0 hx hy
  rw [condI_u₀_def, condI_v₀_def, condI_h₀_def,
    show (fun x y ↦ hx * x + hy * y) = fun x y ↦ 0 + hx * x + hy * y by simp only [zero_add]]
  exact ⟨contDiff_const, contDiff_const, hc, fun x y ↦ ⟨dx_const _ x y, dx_const _ x y, hxx x y⟩,
    fun x y ↦ ⟨dy_const _ x y, dy_const _ x y, hyy x y⟩, hxy⟩
/-- Condition II initial fields (`eq:IC_cond_II`) satisfy Lemma 2's partial conditions. -/
theorem condII_ic_partials (hx hy : ℝ) :
    ContDiff ℝ 1 (Function.uncurry condII_u₀) ∧ ContDiff ℝ 2 (Function.uncurry (condI_h₀ hx hy)) ∧
    (∀ x y, dx condII_u₀ x y = 0 ∧ dx (dx (condI_h₀ hx hy)) x y = 0) ∧
    (∀ x y, dy condII_u₀ x y = 0 ∧ dy (dy (condI_h₀ hx hy)) x y = 0) ∧
    (∀ x y, dx (dy (condI_h₀ hx hy)) x y = 0) :=
  cond0uv_ic_partials hx hy (by rw [condI_h₀_def]; ext x y; ring)
/-- Condition III initial fields (`eq:IC_cond_III`) satisfy Lemma 2's partial conditions. -/
theorem condIII_ic_partials (hx : ℝ) :
    ContDiff ℝ 1 (Function.uncurry condII_u₀) ∧ ContDiff ℝ 2 (Function.uncurry (condIII_h₀ hx)) ∧
    (∀ x y, dx condII_u₀ x y = 0 ∧ dx (dx (condIII_h₀ hx)) x y = 0) ∧
    (∀ x y, dy condII_u₀ x y = 0 ∧ dy (dy (condIII_h₀ hx)) x y = 0) ∧
    (∀ x y, dx (dy (condIII_h₀ hx)) x y = 0) :=
  cond0uv_ic_partials hx 0 (by rw [condIII_h₀_def]; ext x y; ring)
/-- Condition IV initial fields (`eq:IC_cond_IV`) satisfy Lemma 2's partial conditions. -/
theorem condIV_ic_partials (hy : ℝ) :
    ContDiff ℝ 1 (Function.uncurry condII_u₀) ∧ ContDiff ℝ 2 (Function.uncurry (condIV_h₀ hy)) ∧
    (∀ x y, dx condII_u₀ x y = 0 ∧ dx (dx (condIV_h₀ hy)) x y = 0) ∧
    (∀ x y, dy condII_u₀ x y = 0 ∧ dy (dy (condIV_h₀ hy)) x y = 0) ∧
    (∀ x y, dx (dy (condIV_h₀ hy)) x y = 0) :=
  cond0uv_ic_partials 0 hy (by rw [condIV_h₀_def]; ext x y; ring)

/-! ### 2. Reduced matrix ODE system and explicit matrix exponential -/

/-- Coefficient matrix `A` of the reduced geostrophic ODE system (`eq:ODE_sin`). -/
def geoMatrix (fBar tauBar hx hy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-tauBar, fBar, 0], ![-fBar, -tauBar, 0], ![-hx, -hy, 0]]
/-- Constant forcing vector `H = -(1 / F²) [h̃x, h̃y, 0]ᵀ` of `eq:ODE_sin`. -/
noncomputable def geoForcing (F hx hy : ℝ) : Fin 3 → ℝ :=
  ![-(1 / F ^ 2) * hx, -(1 / F ^ 2) * hy, 0]
/-- Explicit closed-form matrix exponential `exp (t • A)` from Theorem 2 (`thm:ADM_order_n_sin`). -/
noncomputable def geoExactMatrixExp (fBar tauBar hx hy t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ec := Real.exp (-tauBar * t) * Real.cos (fBar * t)
  let es := Real.exp (-tauBar * t) * Real.sin (fBar * t); let d := fBar ^ 2 + tauBar ^ 2
  Matrix.of ![![ec, es, 0], ![-es, ec, 0],
    ![((-fBar * hy + hx * tauBar) * ec + (-fBar * hx - hy * tauBar) * es + fBar * hy -
        hx * tauBar) / d, ((fBar * hx + hy * tauBar) * ec + (-fBar * hy + hx * tauBar) * es -
        fBar * hx - hy * tauBar) / d, 1]]

/-- Unfolding equation for `geoMatrix`. -/
theorem geoMatrix_def (fBar tauBar hx hy : ℝ) : geoMatrix fBar tauBar hx hy =
    Matrix.of ![![-tauBar, fBar, 0], ![-fBar, -tauBar, 0], ![-hx, -hy, 0]] := by rfl
/-- Unfolding equation for `geoForcing`. -/
theorem geoForcing_def (F hx hy : ℝ) :
    geoForcing F hx hy = ![-(1 / F ^ 2) * hx, -(1 / F ^ 2) * hy, 0] := by rfl
/-- Unfolding equation for `geoExactMatrixExp`. -/
theorem geoExactMatrixExp_def (fBar tauBar hx hy t : ℝ) : geoExactMatrixExp fBar tauBar hx hy t =
    let ec := Real.exp (-tauBar * t) * Real.cos (fBar * t)
    let es := Real.exp (-tauBar * t) * Real.sin (fBar * t); let d := fBar ^ 2 + tauBar ^ 2
    Matrix.of ![![ec, es, 0], ![-es, ec, 0],
      ![((-fBar * hy + hx * tauBar) * ec + (-fBar * hx - hy * tauBar) * es + fBar * hy -
          hx * tauBar) / d, ((fBar * hx + hy * tauBar) * ec + (-fBar * hy + hx * tauBar) * es -
          fBar * hx - hy * tauBar) / d, 1]] := by rfl

private lemma geoMatrix_mulVec (fBar tauBar hx hy : ℝ) (v : Fin 3 → ℝ) :
    (geoMatrix fBar tauBar hx hy *ᵥ v) 0 = -tauBar * v 0 + fBar * v 1 ∧
    (geoMatrix fBar tauBar hx hy *ᵥ v) 1 = -fBar * v 0 - tauBar * v 1 ∧
    (geoMatrix fBar tauBar hx hy *ᵥ v) 2 = -hx * v 0 - hy * v 1 := by
  simp only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, geoMatrix_def, Matrix.of_apply,
    vec3_eval]
  exact ⟨by ring, by ring, by ring⟩
private lemma geoMatrix_mul (fBar tauBar hx hy : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    (geoMatrix fBar tauBar hx hy * M) 0 j = -tauBar * M 0 j + fBar * M 1 j ∧
    (geoMatrix fBar tauBar hx hy * M) 1 j = -fBar * M 0 j - tauBar * M 1 j ∧
    (geoMatrix fBar tauBar hx hy * M) 2 j = -hx * M 0 j - hy * M 1 j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, geoMatrix_def, Matrix.of_apply, vec3_eval]
  exact ⟨by ring, by ring, by ring⟩

@[simp] theorem geoExactMatrixExp_zero (fBar tauBar hx hy : ℝ) :
    geoExactMatrixExp fBar tauBar hx hy 0 = 1 := by
  ext i j; revert i j; refine fin3_forall ?_ ?_ ?_ <;>
    (intro j; revert j; refine fin3_forall ?_ ?_ ?_) <;> simp [geoExactMatrixExp_def, vec3_eval]

/-- Each entry of `geoExactMatrixExp` satisfies the linear matrix ODE `M'(t) = A * M(t)`. -/
theorem hasDerivAt_geoExactMatrixExp_apply {fBar tauBar : ℝ} (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    (hx hy t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u ↦ geoExactMatrixExp fBar tauBar hx hy u i j)
      ((geoMatrix fBar tauBar hx hy * geoExactMatrixExp fBar tauBar hx hy t) i j) t := by
  have he := ((hasDerivAt_id' t).const_mul (-tauBar)).exp
  have hec := he.fun_mul ((hasDerivAt_id' t).const_mul fBar).cos
  have hes := he.fun_mul ((hasDerivAt_id' t).const_mul fBar).sin
  have hM := geoMatrix_mul fBar tauBar hx hy (geoExactMatrixExp fBar tauBar hx hy t)
  revert j; refine fin3_forall ?_ ?_ ?_ <;> (revert i; refine fin3_forall ?_ ?_ ?_ <;>
    (simp only [hM]; simp only [geoExactMatrixExp_def, Matrix.of_apply, vec3_eval])) <;> first
      | exact hec.congr_deriv (by ring) | exact hes.congr_deriv (by ring)
      | exact hes.fun_neg.congr_deriv (by ring) | exact (hasDerivAt_const t _).congr_deriv (by ring)
      | exact (((((hec.const_mul _).fun_add (hes.const_mul _)).fun_add
          (hasDerivAt_const t _)).fun_sub (hasDerivAt_const t _)).div_const _).congr_deriv
          (by field_simp [hfτ]; ring)

private lemma matrix_exp_mul_exp_neg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- Explicit closed-form evaluation of `NormedSpace.exp (t • geoMatrix fBar tauBar hx hy)`
assuming `fBar² + tauBar² ≠ 0` (Theorem 2). -/
theorem exp_geoMatrix_eq {fBar tauBar : ℝ} (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0) (hx hy t : ℝ) :
    NormedSpace.exp (t • geoMatrix fBar tauBar hx hy) =
      geoExactMatrixExp fBar tauBar hx hy t := by
  let A := geoMatrix fBar tauBar hx hy; let M := geoExactMatrixExp fBar tauBar hx hy
  have hprod : NormedSpace.exp (-(t • A)) * M t = 1 := by
    ext i j; let g u := (NormedSpace.exp (u • (-A)) * M u) i j
    have hg u : HasDerivAt g 0 u := by
      rw [show g = fun u ↦ ∑ k : Fin 3, NormedSpace.exp (u • (-A)) i k * M u k j from
        funext fun u ↦ by simp [g, Matrix.mul_apply]]
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply (-A) u i k).fun_mul
          (hasDerivAt_geoExactMatrixExp_apply hfτ hx hy u k j)).congr_deriv (by
        simp only [A, Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.add_apply,
          Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_add_cancel, Matrix.zero_apply])
    simpa [g, M, smul_neg] using
      is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) t 0
  calc NormedSpace.exp (t • A)
      = NormedSpace.exp (t • A) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp (-(t • A)) * M t) := by rw [hprod]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A))) * M t :=
      (Matrix.mul_assoc _ _ _).symm
    _ = M t := by rw [matrix_exp_mul_exp_neg (t • A), one_mul]

/-! ### 3. Lemma 2 and explicit Adomian component representation -/

private lemma ic_eq_const_affine {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0) :
    (∀ x y, u₀ x y = u₀ 0 0) ∧ (∀ x y, v₀ x y = v₀ 0 0) ∧
    (∀ x y, h₀ x y = h₀ 0 0 + dx h₀ 0 0 * x + dy h₀ 0 0 * y) := by
  obtain ⟨a, b, c, habc⟩ := eq_affine_of_second_partials_eq_zero hh₀ hhxx hhyy hhxy
  have hh : h₀ = fun x y ↦ a + b * x + c * y := funext fun x ↦ funext (habc x)
  exact ⟨eq_const_of_dx_dy_eq_zero hu₀ hux huy, eq_const_of_dx_dy_eq_zero hv₀ hvx hvy,
    fun x y ↦ by rw [hh, dx_affine, dy_affine]; ring⟩
private lemma adomianPoly_deriv_eq_const {f g : ℕ → ℝ → ℝ → ℝ → ℝ} {n : ℕ} {s x y : ℝ}
    (hf : ∀ r ≤ n, ∀ a b, f r a b s = f r 0 0 s) :
    adomianPoly g (fun k a b r ↦ dx (fun x' y' ↦ f k x' y' r) a b) n x y s = 0 ∧
    adomianPoly g (fun k a b r ↦ dy (fun x' y' ↦ f k x' y' r) a b) n x y s = 0 := by
  rw [adomianPoly_apply, adomianPoly_apply]
  refine ⟨Finset.sum_eq_zero fun j _ ↦ ?_, Finset.sum_eq_zero fun j _ ↦ ?_⟩ <;>
  · rw [show (fun x' y' ↦ f (n - j) x' y' s) = fun _ _ ↦ f (n - j) 0 0 s from funext fun a ↦
      funext (hf _ (Nat.sub_le n j) a)]; first | rw [dx_const, mul_zero] | rw [dy_const, mul_zero]
private lemma dx_dy_adomianPoly_affine {f hSeq : ℕ → ℝ → ℝ → ℝ → ℝ} {n : ℕ}
    {s hInit hx hy x y : ℝ} (hf : ∀ r ≤ n, ∀ a b, f r a b s = f r 0 0 s)
    (hh : ∀ r, 1 ≤ r → r ≤ n → ∀ a b, hSeq r a b s = hSeq r 0 0 s)
    (hh0 : ∀ a b, hSeq 0 a b s = hInit + hx * a + hy * b) :
    dx (fun a b ↦ adomianPoly f hSeq n a b s) x y = f n 0 0 s * hx ∧
    dy (fun a b ↦ adomianPoly f hSeq n a b s) x y = f n 0 0 s * hy := by
  set c := (∑ j ∈ Finset.range n, f j 0 0 s * hSeq (n - j) 0 0 s) + f n 0 0 s * hInit
  rw [show (fun a b ↦ adomianPoly f hSeq n a b s) = fun a b ↦ c + (f n 0 0 s * hx) * a +
      (f n 0 0 s * hy) * b by
    ext a b; rw [adomianPoly_apply, Finset.sum_range_succ, Nat.sub_self, hf n le_rfl a b, hh0 a b,
      Finset.sum_congr rfl fun j hj ↦ ?_]; · dsimp only [c]; ring
    have hlt := Finset.mem_range.mp hj
    rw [hf j hlt.le a b, hh (n - j) (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) a b]]
  exact ⟨dx_affine _ _ _ x y, dy_affine _ _ _ x y⟩
private lemma neg_integral_linear_pow {m : ℕ} {t c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s, f s = s ^ (m + 1) / ((m + 1).factorial : ℝ) * (-c)) :
    -∫ s in (0 : ℝ)..t, f s = t ^ (m + 2) / ((m + 2).factorial : ℝ) * c := by
  rw [show f = fun s ↦ (-c / ((m + 1).factorial : ℝ)) * s ^ (m + 1) from funext fun s ↦ by
      rw [hf s]; ring, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ (m + 1)]; push_cast; field_simp

/-- Exact power-series formula for all higher-order Adomian components `n = k + 1 ≥ 1` under
flat topography `D = 0` and Lemma 2's initial conditions (`PartialDerivIC_x_Cond_sin`–
`PartialDerivIC_mixedxy_Cond_sin`, `main.tex:303-315`). -/
theorem admSeq_succ_eq {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0) :
    ∀ k : ℕ, ∀ x y t : ℝ,
      let A := geoMatrix fBar tauBar (dx h₀ 0 0) (dy h₀ 0 0)
      let w₀ := A *ᵥ ![u₀ 0 0, v₀ 0 0, h₀ 0 0] + geoForcing F (dx h₀ 0 0) (dy h₀ 0 0)
      uSeq (k + 1) x y t = (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w₀) 0 ∧
      vSeq (k + 1) x y t = (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w₀) 1 ∧
      hSeq (k + 1) x y t = (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w₀) 2 := by
  obtain ⟨hu_eq, hv_eq, hh_eq⟩ := ic_eq_const_affine hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  set hx := dx h₀ 0 0; set hy := dy h₀ 0 0; set A := geoMatrix fBar tauBar hx hy
  set w₀ := A *ᵥ ![u₀ 0 0, v₀ 0 0, h₀ 0 0] + geoForcing F hx hy
  have hrec := (isADMSeq_iff F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq).mp hadm
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro x y t
  have hc r (hr : r ≤ k) s a b : uSeq r a b s = uSeq r 0 0 s ∧ vSeq r a b s = vSeq r 0 0 s ∧
      (1 ≤ r → hSeq r a b s = hSeq r 0 0 s) := by cases r with
    | zero => exact ⟨by rw [(hrec.1 a b s).1, (hrec.1 0 0 s).1, hu_eq a b],
        by rw [(hrec.1 a b s).2.1, (hrec.1 0 0 s).2.1, hv_eq a b], fun h ↦ by omega⟩
    | succ r' => have h := ih r' (by omega); exact ⟨(h a b s).1.trans (h 0 0 s).1.symm,
        (h a b s).2.1.trans (h 0 0 s).2.1.symm, fun _ ↦ (h a b s).2.2.trans (h 0 0 s).2.2.symm⟩
  have hh0 s a b : hSeq 0 a b s = h₀ 0 0 + hx * a + hy * b := by rw [(hrec.1 a b s).2.2, hh_eq]
  have hazu g s :=
    adomianPoly_deriv_eq_const (g := g) (x := x) (y := y) fun r hr a b ↦ (hc r hr s a b).1
  have hazv g s :=
    adomianPoly_deriv_eq_const (g := g) (x := x) (y := y) fun r hr a b ↦ (hc r hr s a b).2.1
  obtain ⟨hu_s, hv_s, hh_s⟩ := hrec.2 k x y t
  simp_rw [fun s ↦ (hazu uSeq s).1, fun s ↦ (hazu vSeq s).2, fun s ↦ (hazv uSeq s).1,
    fun s ↦ (hazv vSeq s).2, fun s ↦ (dx_dy_adomianPoly_affine (f := uSeq) (x := x) (y := y)
      (fun r hr a b ↦ (hc r hr s a b).1) (fun r h1 h2 a b ↦ (hc r h2 s a b).2.2 h1) (hh0 s)).1,
    fun s ↦ (dx_dy_adomianPoly_affine (f := vSeq) (x := x) (y := y)
      (fun r hr a b ↦ (hc r hr s a b).2.1) (fun r h1 h2 a b ↦ (hc r h2 s a b).2.2 h1) (hh0 s)).2,
    mul_zero, dx_const, dy_const] at hu_s hv_s hh_s
  cases k with
  | zero =>
    simp_rw [show ∀ s, (fun a b ↦ hSeq 0 a b s) = fun a b ↦ h₀ 0 0 + hx * a + hy * b from
        fun s ↦ funext fun a ↦ funext (hh0 s a), dx_affine, dy_affine, fun a b s ↦
      (hrec.1 a b s).1, fun a b s ↦ (hrec.1 a b s).2.1, hu_eq, hv_eq,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hu_s hv_s hh_s
    dsimp only [A]; rw [hu_s, hv_s, hh_s, pow_zero, Matrix.one_mulVec, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]; simp only [Pi.add_apply, geoMatrix_mulVec, geoForcing_def, vec3_eval]
    exact ⟨by ring, by ring, by ring⟩
  | succ m =>
    have hm1 := ih m (Nat.lt_succ_self m)
    have hA : (A ^ (m + 1) *ᵥ w₀) 0 = -tauBar * (A ^ m *ᵥ w₀) 0 + fBar * (A ^ m *ᵥ w₀) 1 ∧
        (A ^ (m + 1) *ᵥ w₀) 1 = -fBar * (A ^ m *ᵥ w₀) 0 - tauBar * (A ^ m *ᵥ w₀) 1 ∧
        (A ^ (m + 1) *ᵥ w₀) 2 = -hx * (A ^ m *ᵥ w₀) 0 - hy * (A ^ m *ᵥ w₀) 1 := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; exact geoMatrix_mulVec _ _ _ _ _
    simp_rw [show ∀ s, (fun a b ↦ hSeq (m + 1) a b s) = fun _ _ ↦ (s ^ (m + 1) /
        ((m + 1).factorial : ℝ)) * (A ^ m *ᵥ w₀) 2 from fun s ↦ funext fun a ↦ funext fun b ↦
        (hm1 a b s).2.2, fun a b s ↦ (hm1 a b s).1, fun a b s ↦ (hm1 a b s).2.1, dx_const,
      dy_const] at hu_s hv_s hh_s
    exact ⟨by rw [hu_s]; exact neg_integral_linear_pow fun s ↦ by rw [hA.1]; ring,
      by rw [hv_s]; exact neg_integral_linear_pow fun s ↦ by rw [hA.2.1]; ring,
      by rw [hh_s]; exact neg_integral_linear_pow fun s ↦ by rw [hA.2.2]; ring⟩

/-- **Lemma 2 (`ADM:PartialDerivativeCoeffLemma_sin`)**: Under flat topography `D = 0` and
`PartialDerivIC_x_Cond_sin`–`PartialDerivIC_mixedxy_Cond_sin`, all higher-order Adomian components
`n ≥ 1` have vanishing spatial partials (`PartialDeriv_x_Cond_sin`, `PartialDeriv_y_Cond_sin`).
-/
theorem lemma2_partialDeriv_coeff_sin {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0)
    {n : ℕ} (hn : 1 ≤ n) (x y t : ℝ) :
    (dx (fun a b ↦ uSeq n a b t) x y = 0 ∧ dx (fun a b ↦ vSeq n a b t) x y = 0 ∧
      dx (fun a b ↦ hSeq n a b t) x y = 0) ∧
    (dy (fun a b ↦ uSeq n a b t) x y = 0 ∧ dy (fun a b ↦ vSeq n a b t) x y = 0 ∧
      dy (fun a b ↦ hSeq n a b t) x y = 0) := by
  cases n with | zero => omega | succ k =>
  have hs := admSeq_succ_eq hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy k
  rw [funext fun a ↦ funext fun b ↦ (hs a b t).1.trans (hs 0 0 t).1.symm,
    funext fun a ↦ funext fun b ↦ (hs a b t).2.1.trans (hs 0 0 t).2.1.symm,
    funext fun a ↦ funext fun b ↦ (hs a b t).2.2.trans (hs 0 0 t).2.2.symm]
  simp only [dx_const, dy_const, and_self]

/-! ### 4. Convergence, Theorem 2, and explicit closed-form solution -/

private lemma abs_pow_mulVec_le (A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) (k : ℕ)
    (i : Fin 3) :
    |(A ^ k *ᵥ w) i| ≤ (∑ r : Fin 3, ∑ c : Fin 3, |A r c|) ^ k * ∑ j : Fin 3, |w j| := by
  induction k generalizing i with
  | zero => simpa using Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ i)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ Finset.univ).trans ?_; simp only [abs_mul]
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun r _ ↦
      Finset.sum_nonneg fun c _ ↦ abs_nonneg (A r c)) (Finset.mem_univ i)) (by positivity)
private lemma summable_seriesTerm (A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) (i : Fin 3)
    (t : ℝ) : Summable fun k ↦ (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w) i := by
  let M := ∑ r : Fin 3, ∑ c : Fin 3, |A r c|; let W := ∑ j : Fin 3, |w j|
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * M)).mul_left
    (|t| * W)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, show |t| * W *
      ((|t| * M) ^ k / (k.factorial : ℝ)) = |t| * (|t| ^ k / (k.factorial : ℝ)) *
      (M ^ k * W) by rw [mul_pow]; ring, pow_succ', mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by exact_mod_cast Nat.factorial_le k.le_succ)) (abs_nonneg _))
    (abs_pow_mulVec_le A w k i) (abs_nonneg _) (by positivity)
private lemma hasDerivAt_seriesTerm (A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ)
    (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑' k : ℕ, (s ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w) i)
      (w i + (A *ᵥ (fun j ↦ ∑' k : ℕ,
        (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w) j)) i) t := by
  let R := |t| + 1; let M := ∑ r : Fin 3, ∑ c : Fin 3, |A r c|; let W := ∑ j : Fin 3, |w j|
  have hu := (Real.summable_pow_div_factorial (R * M)).mul_right W
  have hg' k y (hy : y ∈ Set.Ioo (-R) R) : ‖(y ^ k / (k.factorial : ℝ)) * (A ^ k *ᵥ w) i‖ ≤
      ((R * M) ^ k / (k.factorial : ℝ)) * W := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, show (R * M) ^ k /
        (k.factorial : ℝ) * W = R ^ k / (k.factorial : ℝ) * (M ^ k * W) by rw [mul_pow]; ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) k) (by positivity)) (abs_pow_mulVec_le A w k i)
      (abs_nonneg _) (by positivity)
  have ht : t ∈ Set.Ioo (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ ↦ (((hasDerivAt_pow (k + 1) y).div_const ((k + 1).factorial : ℝ)).mul_const
      ((A ^ k *ᵥ w) i)).congr_deriv (by rw [Nat.factorial_succ]; push_cast; field_simp))
    hg' ⟨neg_lt_zero.mpr (by positivity), by positivity⟩ (by simp) ht
  rw [(Summable.of_norm_bounded hu fun k ↦ hg' k t ht).tsum_eq_zero_add] at hd
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Matrix.one_mulVec, one_mul] at hd
  refine hd.congr_deriv ?_; congr 1; rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  have hs j := (summable_seriesTerm A w j t).mul_left (A i j); simp_rw [← tsum_mul_left]
  rw [← (hs 0).tsum_add (hs 1), ← ((hs 0).add (hs 1)).tsum_add (hs 2)]
  exact tsum_congr fun k ↦ by rw [pow_succ' A k, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]; ring

/-- Convergence of all three ADM series under flat topography `D = 0` and Lemma 2's initial
conditions (`PartialDerivIC_x_Cond_sin`–`PartialDerivIC_mixedxy_Cond_sin`). -/
theorem thm2_admSeq_summable {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0) (x y t : ℝ) :
    Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
    Summable (fun n ↦ hSeq n x y t) := by
  have hs := admSeq_succ_eq hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  let A := geoMatrix fBar tauBar (dx h₀ 0 0) (dy h₀ 0 0)
  let w₀ := A *ᵥ ![u₀ 0 0, v₀ 0 0, h₀ 0 0] + geoForcing F (dx h₀ 0 0) (dy h₀ 0 0)
  have hm {f : ℕ → ℝ} (i) (hf : ∀ k, f (k + 1) = (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      (A ^ k *ᵥ w₀) i) : Summable f :=
    (summable_nat_add_iff 1).mp (by simpa only [hf] using summable_seriesTerm A w₀ i t)
  exact ⟨hm 0 fun k ↦ (hs k x y t).1, hm 1 fun k ↦ (hs k x y t).2.1, hm 2 fun k ↦ (hs k x y t).2.2⟩

private lemma ode_variation_of_constants (A : Matrix (Fin 3) (Fin 3) ℝ) (H : Fin 3 → ℝ)
    {ψ : ℝ → Fin 3 → ℝ} (hψ : ∀ t i, HasDerivAt (fun s ↦ ψ s i) ((A *ᵥ ψ t + H) i) t) (t : ℝ) :
    ψ t = NormedSpace.exp (t • A) *ᵥ ψ 0 +
      fun i ↦ ∫ ξ in (0 : ℝ)..t, (NormedSpace.exp ((t - ξ) • A) *ᵥ H) i := by
  let z : ℝ → Fin 3 → ℝ := fun s ↦ NormedSpace.exp (-(s • A)) *ᵥ ψ s
  have hzd s i : HasDerivAt (fun r ↦ z r i) ((NormedSpace.exp (-(s • A)) *ᵥ H) i) s := by
    rw [show (fun r ↦ z r i) = fun r ↦ ∑ j : Fin 3, NormedSpace.exp (r • (-A)) i j * ψ r j from
      funext fun r ↦ by simp [z, Matrix.mulVec_apply_eq_sum, smul_neg]]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (Matrix.hasDerivAt_exp_smul_const_apply (-A) s i j).fun_mul (hψ s j)).congr_deriv (by
      simp only [Finset.sum_add_distrib, Matrix.mul_neg, Matrix.neg_apply, neg_mul, smul_neg,
        Finset.sum_neg_distrib, Pi.add_apply, mul_add, ← Matrix.mulVec_apply_eq_sum,
        ← Matrix.mulVec_mulVec, neg_add_cancel_left])
  have hcont i : Continuous fun s : ℝ ↦ (NormedSpace.exp (-(s • A)) *ᵥ H) i := by
    have h0 j : Continuous fun s : ℝ ↦ NormedSpace.exp (-(s • A)) i j * H j :=
      (continuous_iff_continuousAt.mpr fun s ↦ by simpa only [smul_neg] using
        (Matrix.hasDerivAt_exp_smul_const_apply (-A) s i j).continuousAt).mul continuous_const
    simp_rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]; exact ((h0 0).add (h0 1)).add (h0 2)
  have hint : NormedSpace.exp (t • A) *ᵥ (z t - z 0) =
      fun i ↦ ∫ ξ in (0 : ℝ)..t, (NormedSpace.exp ((t - ξ) • A) *ᵥ H) i := by
    ext i; rw [Matrix.mulVec_apply_eq_sum]; simp only [Pi.sub_apply,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hzd s _)
        ((hcont _).intervalIntegrable 0 t), ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_finsetSum fun j _ ↦
        ((hcont j).const_mul _).intervalIntegrable (μ := volume) 0 t]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [← Matrix.mulVec_apply_eq_sum, Matrix.mulVec_mulVec, ← neg_smul,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-ξ)),
      ← add_smul, ← sub_eq_add_neg]
  rw [← hint, Matrix.mulVec_sub]; simp [z, Matrix.mulVec_mulVec, matrix_exp_mul_exp_neg]

/-- **Theorem 2 (`thm:ADM_order_n_sin`)**: Under flat topography `D = 0` and
`PartialDerivIC_x_Cond_sin`–`PartialDerivIC_mixedxy_Cond_sin`, the ADM series `(u, v, h)` converges
everywhere, satisfies `PartialCondition_u_sin`–`ParticalCondition_h_sinB`, reduces to
`(ũ₀(t), ṽ₀(t), h̃₀(t) + h̃x x + h̃y y)` (`uLinearCondition_sin`–`hLinearCondition_sin`), solves
the reduced ODE system (`eq:ODE_sin`) and the shallow-water equations (`eq:SWE_non_dimen`), and
satisfies the variation-of-constants formula (`eq:solution_decaying_inertial_geostrophic`). -/
theorem thm2_adm_order_n_sin {F fBar tauBar : ℝ} {u₀ v₀ h₀ : ℝ → ℝ → ℝ}
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    let uTilde₀ : ℝ → ℝ := fun t ↦ u 0 0 t; let vTilde₀ : ℝ → ℝ := fun t ↦ v 0 0 t
    let hTilde₀ : ℝ → ℝ := fun t ↦ h 0 0 t; let hx : ℝ := dx h₀ 0 0; let hy : ℝ := dy h₀ 0 0
    let ψ : ℝ → Fin 3 → ℝ := fun t ↦ ![uTilde₀ t, vTilde₀ t, hTilde₀ t]
    let A := geoMatrix fBar tauBar hx hy; let H := geoForcing F hx hy
    (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧
    (∀ x y t,
      (dx (fun a b ↦ u a b t) x y = 0 ∧ dy (fun a b ↦ u a b t) x y = 0) ∧
      (dx (fun a b ↦ v a b t) x y = 0 ∧ dy (fun a b ↦ v a b t) x y = 0) ∧
      (dx (fun a b ↦ h a b t) x y = dx (fun a b ↦ h a b 0) x y ∧
        dy (fun a b ↦ h a b t) x y = dy (fun a b ↦ h a b 0) x y) ∧
      (dx (dx (fun a b ↦ h a b t)) x y = 0 ∧ dx (dy (fun a b ↦ h a b t)) x y = 0 ∧
        dy (dy (fun a b ↦ h a b t)) x y = 0)) ∧
    (∀ x y t, u x y t = uTilde₀ t ∧ v x y t = vTilde₀ t ∧ h x y t = hTilde₀ t + hx * x + hy * y) ∧
    ((∀ t, HasDerivAt uTilde₀ (-tauBar * uTilde₀ t + fBar * vTilde₀ t - (1 / F ^ 2) * hx) t ∧
        HasDerivAt vTilde₀ (-fBar * uTilde₀ t - tauBar * vTilde₀ t - (1 / F ^ 2) * hy) t ∧
        HasDerivAt hTilde₀ (-hx * uTilde₀ t - hy * vTilde₀ t) t) ∧
      IsSWESolution F fBar tauBar (fun _ _ ↦ 0) u v h) ∧
    (∀ t, ψ t = NormedSpace.exp (t • A) *ᵥ ψ 0 +
      fun i ↦ ∫ ξ in (0 : ℝ)..t, (NormedSpace.exp ((t - ξ) • A) *ᵥ H) i) := by
  intro u v h uTilde₀ vTilde₀ hTilde₀ hx hy ψ A H
  have hsum := thm2_admSeq_summable hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  have hrec := (isADMSeq_iff F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq).mp hadm
  obtain ⟨hu_eq, hv_eq, hh_eq⟩ := ic_eq_const_affine hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  have hsucc := admSeq_succ_eq hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  set w₀ : Fin 3 → ℝ := A *ᵥ ![u₀ 0 0, v₀ 0 0, h₀ 0 0] + H
  let ser i t := ∑' k : ℕ, (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * (A ^ k *ᵥ w₀) i
  have hser x y t : u x y t = u₀ 0 0 + ser 0 t ∧ v x y t = v₀ 0 0 + ser 1 t ∧
      h x y t = h₀ 0 0 + ser 2 t + hx * x + hy * y :=
    ⟨by dsimp [u, ser]; rw [(hsum x y t).1.tsum_eq_zero_add, (hrec.1 x y t).1, hu_eq x y,
        tsum_congr fun k ↦ (hsucc k x y t).1],
     by dsimp [v, ser]; rw [(hsum x y t).2.1.tsum_eq_zero_add, (hrec.1 x y t).2.1, hv_eq x y,
        tsum_congr fun k ↦ (hsucc k x y t).2.1],
     by dsimp [h, ser]; rw [(hsum x y t).2.2.tsum_eq_zero_add, (hrec.1 x y t).2.2, hh_eq x y,
        tsum_congr fun k ↦ (hsucc k x y t).2.2]; ring⟩
  have hred x y t : u x y t = uTilde₀ t ∧ v x y t = vTilde₀ t ∧
      h x y t = hTilde₀ t + hx * x + hy * y :=
    ⟨(hser x y t).1.trans (hser 0 0 t).1.symm, (hser x y t).2.1.trans (hser 0 0 t).2.1.symm,
      by dsimp [hTilde₀]; rw [(hser x y t).2.2, (hser 0 0 t).2.2]; ring⟩
  have huf t := funext fun a ↦ funext fun b ↦ (hred a b t).1
  have hvf t := funext fun a ↦ funext fun b ↦ (hred a b t).2.1
  have hhf t := funext fun a ↦ funext fun b ↦ (hred a b t).2.2
  have hψ_eq s i : ψ s i = ![u₀ 0 0, v₀ 0 0, h₀ 0 0] i + ser i s := by
    revert i; refine fin3_forall ?_ ?_ ?_ <;> simp only [ψ, uTilde₀, vTilde₀, hTilde₀,
      (hser 0 0 s).1, (hser 0 0 s).2.1, (hser 0 0 s).2.2, vec3_eval, mul_zero, add_zero]
  have hψ_deriv t i : HasDerivAt (fun s ↦ ψ s i) ((A *ᵥ ψ t + H) i) t := by
    have ha := (hasDerivAt_const t (![u₀ 0 0, v₀ 0 0, h₀ 0 0] i)).fun_add
      (hasDerivAt_seriesTerm A w₀ i t)
    rw [show (fun s ↦ ![u₀ 0 0, v₀ 0 0, h₀ 0 0] i + ser i s) = fun s ↦ ψ s i from funext
      fun s ↦ (hψ_eq s i).symm, show (fun j ↦ ser j t) = ψ t - ![u₀ 0 0, v₀ 0 0, h₀ 0 0] from
      funext fun j ↦ by simp [hψ_eq t j], Matrix.mulVec_sub] at ha
    exact ha.congr_deriv (by simp only [w₀, Pi.add_apply, Pi.sub_apply]; ring)
  have hode t : HasDerivAt uTilde₀ (-tauBar * uTilde₀ t + fBar * vTilde₀ t - (1 / F ^ 2) * hx) t ∧
      HasDerivAt vTilde₀ (-fBar * uTilde₀ t - tauBar * vTilde₀ t - (1 / F ^ 2) * hy) t ∧
      HasDerivAt hTilde₀ (-hx * uTilde₀ t - hy * vTilde₀ t) t := by
    have hAψ := geoMatrix_mulVec fBar tauBar hx hy (ψ t)
    refine ⟨(hψ_deriv t 0).congr_deriv ?_, (hψ_deriv t 1).congr_deriv ?_,
      (hψ_deriv t 2).congr_deriv ?_⟩ <;>
    · simp only [A, H, Pi.add_apply, hAψ, geoForcing_def, ψ, vec3_eval]; ring
  refine ⟨hsum, fun x y t ↦ ?_, hred, ⟨hode, ?_⟩, ode_variation_of_constants A H hψ_deriv⟩
  · rw [huf t, hvf t, hhf t, hhf 0]; simp only [dx_affine_fn, dy_affine_fn, dx_const, dy_const,
      and_self]
  · rw [isSWESolution_iff, isSWESolutionOn_iff]
    refine ⟨fun x y t _ ↦ ⟨by rw [huf t]; exact differentiableAt_const _,
      by rw [hvf t]; exact differentiableAt_const _, by rw [hhf t]; exact
        (contDiff_affine (hTilde₀ t) hx hy (n := 1)).differentiable (by simp) (x, y),
      differentiableAt_const _⟩, fun x y t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [funext fun s ↦ (hred x y s).1, huf t, dx_const, dy_const, hhf t, dx_affine,
        (hred x y t).2.1]; exact (hode t).1.congr_deriv (by ring)
    · rw [funext fun s ↦ (hred x y s).2.1, hvf t, dx_const, dy_const, hhf t, dy_affine,
        (hred x y t).1]; exact (hode t).2.1.congr_deriv (by ring)
    · have hmh {f : ℝ → ℝ → ℝ → ℝ} (c : ℝ) (hf : ∀ a b, f a b t = c) : (fun a b ↦ f a b t *
          (0 + h a b t)) = fun a b ↦ c * hTilde₀ t + (c * hx) * a + (c * hy) * b := by
        ext a b; rw [hf, (hred a b t).2.2]; ring
      rw [show (fun s ↦ h x y s) = fun s ↦ hTilde₀ s + (hx * x + hy * y) from funext fun s ↦ by
          rw [(hred x y s).2.2]; ring, hmh _ fun a b ↦ (hred a b t).1,
        hmh _ fun a b ↦ (hred a b t).2.1, dx_affine, dy_affine]
      exact ((hode t).2.2.add_const (hx * x + hy * y)).congr_deriv (by ring)

/-! ### 5. Corollary 1: asymptotic limits, sharp `C_∞` repair, and counterexample -/

/-- Asymptotic x-velocity `u_∞ = (-fBar h̃y - tauBar h̃x) / (F² (fBar² + tauBar²))`
(`eq:inertial_geostrophic_inf_time_u`). -/
noncomputable def geoLimitU (F fBar tauBar hx hy : ℝ) : ℝ :=
  (-fBar * hy - tauBar * hx) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2))
/-- Asymptotic y-velocity `v_∞ = (fBar h̃x - tauBar h̃y) / (F² (fBar² + tauBar²))`
(`eq:inertial_geostrophic_inf_time_v`). -/
noncomputable def geoLimitV (F fBar tauBar hx hy : ℝ) : ℝ :=
  (fBar * hx - tauBar * hy) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2))
/-- Linear height growth rate `α = tauBar (h̃x² + h̃y²) / (F² (fBar² + tauBar²))`
(`eq:inertial_geostrophic_inf_time_h`). -/
noncomputable def geoGrowthRate (F fBar tauBar hx hy : ℝ) : ℝ :=
  tauBar * (hx ^ 2 + hy ^ 2) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2))
/-- Sharp transient offset `C_∞` from integrating `-h̃x (ũ₀ - u_∞) - h̃y (ṽ₀ - v_∞)` over
`[0, ∞)` (omitted in `eq:inertial_geostrophic_inf_time_h` of Corollary 1, `main.tex:494,1250`). -/
noncomputable def geoTransientOffset (F fBar tauBar hx hy uInit vInit : ℝ) : ℝ :=
  ((fBar * hy - hx * tauBar) / (fBar ^ 2 + tauBar ^ 2)) *
    (uInit - geoLimitU F fBar tauBar hx hy) +
  ((-fBar * hx - hy * tauBar) / (fBar ^ 2 + tauBar ^ 2)) *
    (vInit - geoLimitV F fBar tauBar hx hy)

/-- Unfolding equation for `geoLimitU`. -/
theorem geoLimitU_def (F fBar tauBar hx hy : ℝ) : geoLimitU F fBar tauBar hx hy =
    (-fBar * hy - tauBar * hx) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2)) := by rfl
/-- Unfolding equation for `geoLimitV`. -/
theorem geoLimitV_def (F fBar tauBar hx hy : ℝ) : geoLimitV F fBar tauBar hx hy =
    (fBar * hx - tauBar * hy) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2)) := by rfl
/-- Unfolding equation for `geoGrowthRate`. -/
theorem geoGrowthRate_def (F fBar tauBar hx hy : ℝ) : geoGrowthRate F fBar tauBar hx hy =
    tauBar * (hx ^ 2 + hy ^ 2) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2)) := by rfl
/-- Unfolding equation for `geoTransientOffset`. -/
theorem geoTransientOffset_def (F fBar tauBar hx hy uInit vInit : ℝ) :
    geoTransientOffset F fBar tauBar hx hy uInit vInit =
      (fBar * hy - hx * tauBar) / (fBar ^ 2 + tauBar ^ 2) *
        (uInit - geoLimitU F fBar tauBar hx hy) + (-fBar * hx - hy * tauBar) /
        (fBar ^ 2 + tauBar ^ 2) * (vInit - geoLimitV F fBar tauBar hx hy) := by rfl

/-- Explicit expansion of the sharp transient offset `C_∞` (`cor:linear_growing`). -/
theorem geoTransientOffset_eq (F fBar tauBar hx hy uInit vInit : ℝ) :
    geoTransientOffset F fBar tauBar hx hy uInit vInit =
      ((fBar * hy - hx * tauBar) * uInit - (fBar * hx + hy * tauBar) * vInit) /
        (fBar ^ 2 + tauBar ^ 2) +
      (fBar ^ 2 - tauBar ^ 2) * (hx ^ 2 + hy ^ 2) / (F ^ 2 * (fBar ^ 2 + tauBar ^ 2) ^ 2) := by
  simp only [geoTransientOffset_def, geoLimitU_def, geoLimitV_def]
  by_cases hd : fBar ^ 2 + tauBar ^ 2 = 0; · simp [hd]
  by_cases hF : F = 0 <;> [simp [hF]; field_simp [hd, hF]] <;> ring

private lemma geoLimit_relations {F fBar tauBar : ℝ} (hF : F ≠ 0)
    (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0) (hx hy : ℝ) :
    -(1 / F ^ 2) * hx = tauBar * geoLimitU F fBar tauBar hx hy -
      fBar * geoLimitV F fBar tauBar hx hy ∧
    -(1 / F ^ 2) * hy = fBar * geoLimitU F fBar tauBar hx hy +
      tauBar * geoLimitV F fBar tauBar hx hy ∧
    -hx * geoLimitU F fBar tauBar hx hy - hy * geoLimitV F fBar tauBar hx hy =
      geoGrowthRate F fBar tauBar hx hy := by
  simp only [geoLimitU_def, geoLimitV_def, geoGrowthRate_def]
  exact ⟨by field_simp [hfτ, hF]; ring, by field_simp [hfτ, hF]; ring,
    by field_simp [hfτ, hF]; ring⟩

/-- Explicit closed-form evaluation of the Theorem 2 solution `(u, v, h)` using
`geoExactMatrixExp` when `F ≠ 0` and `fBar² + tauBar² ≠ 0`
(`eq:solution_decaying_inertial_geostrophic`). -/
theorem thm2_explicit_solution_sin {F fBar tauBar : ℝ} (hF : F ≠ 0)
    (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    {u₀ v₀ h₀ : ℝ → ℝ → ℝ} {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq)
    (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀)) (hv₀ : ContDiff ℝ 1 (Function.uncurry v₀))
    (hh₀ : ContDiff ℝ 2 (Function.uncurry h₀)) (hux : ∀ x y, dx u₀ x y = 0)
    (hvx : ∀ x y, dx v₀ x y = 0) (hhxx : ∀ x y, dx (dx h₀) x y = 0)
    (huy : ∀ x y, dy u₀ x y = 0) (hvy : ∀ x y, dy v₀ x y = 0)
    (hhyy : ∀ x y, dy (dy h₀) x y = 0) (hhxy : ∀ x y, dx (dy h₀) x y = 0) (x y t : ℝ) :
    let u : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, uSeq n x y t
    let v : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, vSeq n x y t
    let h : ℝ → ℝ → ℝ → ℝ := fun x y t ↦ ∑' n, hSeq n x y t
    let hx : ℝ := dx h₀ 0 0; let hy : ℝ := dy h₀ 0 0
    let M := geoExactMatrixExp fBar tauBar hx hy t
    let uInf := geoLimitU F fBar tauBar hx hy; let vInf := geoLimitV F fBar tauBar hx hy
    let alpha := geoGrowthRate F fBar tauBar hx hy
    u x y t = uInf + M 0 0 * (u₀ 0 0 - uInf) + M 0 1 * (v₀ 0 0 - vInf) ∧
    v x y t = vInf + M 1 0 * (u₀ 0 0 - uInf) + M 1 1 * (v₀ 0 0 - vInf) ∧
    h x y t = h₀ 0 0 + alpha * t + M 2 0 * (u₀ 0 0 - uInf) + M 2 1 * (v₀ 0 0 - vInf) +
      hx * x + hy * y := by
  intro u v h hx hy M uInf vInf alpha
  obtain ⟨_, _, hred, _, hvoc⟩ :=
    thm2_adm_order_n_sin hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  have hsucc := admSeq_succ_eq hadm hu₀ hv₀ hh₀ hux hvx hhxx huy hvy hhyy hhxy
  have hrec := (isADMSeq_iff F fBar tauBar (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq).mp hadm
  set A := geoMatrix fBar tauBar hx hy; set H := geoForcing F hx hy
  let Mf := geoExactMatrixExp fBar tauBar hx hy; let du0 := u₀ 0 0 - uInf; let dv0 := v₀ 0 0 - vInf
  let rhs : ℝ → Fin 3 → ℝ := fun s ↦ ![uInf + Mf s 0 0 * du0 + Mf s 0 1 * dv0,
    vInf + Mf s 1 0 * du0 + Mf s 1 1 * dv0, h₀ 0 0 + alpha * s + Mf s 2 0 * du0 + Mf s 2 1 * dv0]
  have hlim := geoLimit_relations hF hfτ hx hy
  have hrhs_ode s i : HasDerivAt (fun r ↦ rhs r i) ((A *ᵥ rhs s + H) i) s := by
    have hAr := geoMatrix_mulVec fBar tauBar hx hy (rhs s)
    have hM0 := geoMatrix_mul fBar tauBar hx hy (Mf s) 0
    have hM1 := geoMatrix_mul fBar tauBar hx hy (Mf s) 1
    have hd := hasDerivAt_geoExactMatrixExp_apply hfτ hx hy s
    dsimp only [A, H] at hAr hM0 hM1 ⊢; revert i
    refine fin3_forall ((((hasDerivAt_const s uInf).fun_add ((hd 0 0).mul_const du0)).fun_add
        ((hd 0 1).mul_const dv0)).congr_deriv ?_)
      ((((hasDerivAt_const s vInf).fun_add ((hd 1 0).mul_const du0)).fun_add
        ((hd 1 1).mul_const dv0)).congr_deriv ?_)
      (((((hasDerivAt_const s (h₀ 0 0)).fun_add ((hasDerivAt_id' s).const_mul alpha)).fun_add
        ((hd 2 0).mul_const du0)).fun_add ((hd 2 1).mul_const dv0)).congr_deriv ?_) <;>
    · simp only [Pi.add_apply, hAr, geoForcing_def]; simp only [hM0, hM1, rhs, vec3_eval, Mf]
      first
      | (rw [hlim.1]; ring)
      | (rw [hlim.2.1]; ring)
      | (dsimp only [alpha]; rw [← hlim.2.2]; ring)
  have hz0 (g : ℕ → ℝ → ℝ → ℝ → ℝ) (hg : ∀ k, g (k + 1) 0 0 0 = 0) :
      ∑' n, g n 0 0 0 = g 0 0 0 0 := tsum_eq_single 0 fun | 0, h => absurd rfl h | _ + 1, _ => hg _
  have h0_eq : ![u 0 0 0, v 0 0 0, h 0 0 0] = rhs 0 := by
    ext i; dsimp only [rhs, Mf, du0, dv0, u, v, h]; revert i; refine fin3_forall
      (by rw [hz0 uSeq fun k ↦ by simp [(hsucc k 0 0 0).1], (hrec.1 0 0 0).1]; simp)
      (by rw [hz0 vSeq fun k ↦ by simp [(hsucc k 0 0 0).2.1], (hrec.1 0 0 0).2.1]; simp)
      (by rw [hz0 hSeq fun k ↦ by simp [(hsucc k 0 0 0).2.2], (hrec.1 0 0 0).2.2]; simp)
  have heq : ![u 0 0 t, v 0 0 t, h 0 0 t] = rhs t := (hvoc t).trans <| by
    dsimp only; rw [h0_eq]; exact (ode_variation_of_constants A H hrhs_ode t).symm
  refine ⟨(hred x y t).1.trans (by simpa [rhs, Mf, du0, dv0, vec3_eval] using congrFun heq 0),
    (hred x y t).2.1.trans (by simpa [rhs, Mf, du0, dv0, vec3_eval] using congrFun heq 1),
    (hred x y t).2.2.trans (congrArg (· + hx * x + hy * y)
      (by simpa [rhs, Mf, du0, dv0, vec3_eval] using congrFun heq 2))⟩

private lemma tendsto_exp_neg_mul_trig {tauBar : ℝ} (htau : 0 < tauBar) {g : ℝ → ℝ}
    (hg : ∀ t, |g t| ≤ 1) : Tendsto (fun t ↦ Real.exp (-tauBar * t) * g t) atTop (𝓝 0) :=
  squeeze_zero_norm (fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                                exact mul_le_of_le_one_right (Real.exp_pos _).le (hg t))
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr htau)))
private lemma tendsto_trig_combo {tauBar : ℝ} (htau : 0 < tauBar) (fBar a b c d : ℝ) :
    Tendsto (fun t ↦ (a * (Real.exp (-tauBar * t) * Real.cos (fBar * t)) +
      b * (Real.exp (-tauBar * t) * Real.sin (fBar * t)) + c) / d) atTop (𝓝 (c / d)) := by
  simpa using ((((tendsto_exp_neg_mul_trig htau fun t ↦ Real.abs_cos_le_one (fBar * t)).const_mul
    a).add ((tendsto_exp_neg_mul_trig htau fun t ↦ Real.abs_sin_le_one (fBar * t)).const_mul
    b)).add_const c).div_const d

private lemma cor1_linear_growing_aux {F fBar tauBar : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0) (uInit vInit hInit hx hy : ℝ)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      (fun x y ↦ hInit + hx * x + hy * y) uSeq vSeq hSeq) (x y : ℝ) :
    Tendsto (fun t ↦ ∑' n, uSeq n x y t) atTop (𝓝 (geoLimitU F fBar tauBar hx hy)) ∧
    Tendsto (fun t ↦ ∑' n, vSeq n x y t) atTop (𝓝 (geoLimitV F fBar tauBar hx hy)) ∧
    Tendsto (fun t ↦ dt (fun x y t ↦ ∑' n, hSeq n x y t) x y t) atTop
      (𝓝 (geoGrowthRate F fBar tauBar hx hy)) ∧
    Tendsto (fun t ↦ (∑' n, hSeq n x y t) - (geoGrowthRate F fBar tauBar hx hy * t + hInit +
      geoTransientOffset F fBar tauBar hx hy uInit vInit + hx * x + hy * y)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (∑' n, hSeq n x y t) / t) atTop (𝓝 (geoGrowthRate F fBar tauBar hx hy)) := by
  let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
  let h := fun x y t ↦ ∑' n, hSeq n x y t
  let uInf := geoLimitU F fBar tauBar hx hy; let vInf := geoLimitV F fBar tauBar hx hy
  let alpha := geoGrowthRate F fBar tauBar hx hy
  let cInf := geoTransientOffset F fBar tauBar hx hy uInit vInit
  obtain ⟨hc, hxx, hyy, hxy⟩ := affine_ic_props hInit hx hy
  obtain ⟨_, _, hred, ⟨hode, _⟩, _⟩ := thm2_adm_order_n_sin hadm contDiff_const contDiff_const
    hc (dx_const uInit) (dx_const vInit) hxx (dy_const uInit) (dy_const vInit) hyy hxy
  have hexp t := thm2_explicit_solution_sin hF hfτ hadm contDiff_const contDiff_const hc
    (dx_const uInit) (dx_const vInit) hxx (dy_const uInit) (dy_const vInit) hyy hxy x y t
  simp only [dx_affine, dy_affine, mul_zero, add_zero] at hexp hred hode
  have hu_lim : Tendsto (fun t ↦ u x y t) atTop (𝓝 uInf) := by
    simpa only [div_one] using (tendsto_trig_combo htau fBar (uInit - uInf) (vInit - vInf) uInf
      1).congr fun t ↦ by
        dsimp only [u, uInf, vInf]; rw [(hexp t).1]; simp [geoExactMatrixExp_def]; ring
  have hv_lim : Tendsto (fun t ↦ v x y t) atTop (𝓝 vInf) := by
    simpa only [div_one] using (tendsto_trig_combo htau fBar (vInit - vInf) (-(uInit - uInf))
      vInf 1).congr fun t ↦ by
        dsimp only [v, uInf, vInf]; rw [(hexp t).2.1]; simp [geoExactMatrixExp_def]; ring
  have hdt_lim : Tendsto (fun t ↦ dt h x y t) atTop (𝓝 alpha) := by
    have hdt t : dt h x y t = -hx * u x y t - hy * v x y t := by
      rw [dt_apply, show (fun s ↦ h x y s) = fun s ↦ (∑' n, hSeq n 0 0 s) + (hx * x + hy * y)
        from funext fun s ↦ by dsimp only [h]; rw [(hred x y s).2.2]; ring]
      exact (((hode t).2.2.add_const _).congr_deriv (by
        dsimp only [u, v]; rw [(hred x y t).1, (hred x y t).2.1])).deriv
    simp_rw [hdt]; dsimp only [alpha]; rw [← (geoLimit_relations hF hfτ hx hy).2.2]
    exact (hu_lim.const_mul (-hx)).sub (hv_lim.const_mul hy)
  have hdiff_lim : Tendsto (fun t ↦ h x y t - (alpha * t + hInit + cInf + hx * x + hy * y))
      atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_trig_combo htau fBar
      ((-fBar * hy + hx * tauBar) * (uInit - uInf) + (fBar * hx + hy * tauBar) * (vInit - vInf))
      ((-fBar * hx - hy * tauBar) * (uInit - uInf) + (-fBar * hy + hx * tauBar) * (vInit - vInf))
      0 (fBar ^ 2 + tauBar ^ 2)).congr fun t ↦ by
      dsimp only [h, alpha, cInf, geoTransientOffset, uInf, vInf]; rw [(hexp t).2.2]
      simp only [geoExactMatrixExp_def, Matrix.of_apply, vec3_eval]; field_simp [hfτ]; ring
  have hdiv_lim : Tendsto (fun t ↦ h x y t / t) atTop (𝓝 alpha) := by
    let C := hInit + cInf + hx * x + hy * y; rw [show alpha = alpha + (0 + C) * 0 by simp]
    exact (tendsto_const_nhds.add ((hdiff_lim.add_const C).mul tendsto_inv_atTop_zero)).congr'
      (by filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht; field_simp [ht]; ring)
  exact ⟨hu_lim, hv_lim, hdt_lim, hdiff_lim, hdiv_lim⟩

/-- **Corollary 1 (`cor:linear_growing`, repaired with sharp transient offset `C_∞`)**: For
`F ≠ 0` and `0 < tauBar` (including `fBar = 0`, `main.tex:505`), the velocity converges to
`(u_∞, v_∞)`, `∂_t h → α`, `h(x, y, t) / t → α`, and
`h(x, y, t) - (α t + h̃₀(0) + C_∞ + h̃x x + h̃y y) → 0` as `t → ∞`
(`eq:inertial_geostrophic_inf_time_u`–`eq:inertial_geostrophic_inf_time_h`). -/
theorem cor1_linear_growing {F fBar tauBar : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    (uInit vInit hInit hx hy : ℝ) {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      (fun x y ↦ hInit + hx * x + hy * y) uSeq vSeq hSeq) (x y : ℝ) :
    let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
    let h := fun x y t ↦ ∑' n, hSeq n x y t; let uInf := geoLimitU F fBar tauBar hx hy
    let vInf := geoLimitV F fBar tauBar hx hy; let alpha := geoGrowthRate F fBar tauBar hx hy
    let cInf := geoTransientOffset F fBar tauBar hx hy uInit vInit
    Tendsto (fun t ↦ u x y t) atTop (𝓝 uInf) ∧ Tendsto (fun t ↦ v x y t) atTop (𝓝 vInf) ∧
    Tendsto (fun t ↦ dt h x y t) atTop (𝓝 alpha) ∧
    Tendsto (fun t ↦ h x y t - (alpha * t + hInit + cInf + hx * x + hy * y)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ h x y t / t) atTop (𝓝 alpha) :=
  cor1_linear_growing_aux hF htau (by positivity) uInit vInit hInit hx hy hadm x y

/-- When `fBar = 0` with `F ≠ 0` and `tauBar ≠ 0`, the linear height growth rate reduces to
`(h̃x² + h̃y²) / (F² tauBar)`, proportional to `1 / tauBar` (`main.tex:505`). -/
theorem cor1_growthRate_zero_fBar {F tauBar : ℝ} (hF : F ≠ 0) (htau : tauBar ≠ 0)
    (hx hy : ℝ) :
    geoGrowthRate F 0 tauBar hx hy = (hx ^ 2 + hy ^ 2) / (F ^ 2 * tauBar) := by
  rw [geoGrowthRate_def]
  field_simp [hF, htau]
  ring

/-- Counterexample refuting the omission of `C_∞` in the printed Corollary 1 equation
`eq:inertial_geostrophic_inf_time_h` (`main.tex:494,1250`): for `F = 1, fBar = 2, tauBar = 1,
h̃x = 1, h̃y = 0` under Condition III (`u₀ = v₀ = 0`, `h₀(x, y) = x`), the ADM series yields a
global `IsSWESolution` whose transient offset is `C_∞ = 3 / 25 ≠ 0`, so
`h(x, y, t) - (α t + 0 + x)` converges to `3 / 25 ≠ 0`. -/
theorem cor1_printed_offset_counterexample :
    let uSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ 1) n).1
    let vSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ 1) n).2.1
    let hSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ 1) n).2.2
    let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
    let h := fun x y t ↦ ∑' n, hSeq n x y t
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ 1) uSeq vSeq hSeq ∧
    IsSWESolution 1 2 1 (fun _ _ ↦ 0) u v h ∧
    geoTransientOffset 1 2 1 1 0 0 0 = (3 : ℝ) / 25 ∧ (3 : ℝ) / 25 ≠ 0 ∧
    (∀ x y : ℝ, Tendsto (fun t ↦ h x y t - (geoGrowthRate 1 2 1 1 0 * t + 0 + 1 * x + 0 * y))
      atTop (𝓝 ((3 : ℝ) / 25))) ∧
    (∀ x y : ℝ, ¬ Tendsto (fun t ↦ h x y t - (geoGrowthRate 1 2 1 1 0 * t + 0 + 1 * x + 0 * y))
      atTop (𝓝 0)) := by
  intro uSeq vSeq hSeq u v h
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ 1)
  have hc := condIII_ic_partials 1
  have hthm2 := thm2_adm_order_n_sin hadm hc.1 hc.1 hc.2.1 (fun a b ↦ (hc.2.2.1 a b).1)
    (fun a b ↦ (hc.2.2.1 a b).1) (fun a b ↦ (hc.2.2.1 a b).2) (fun a b ↦ (hc.2.2.2.1 a b).1)
    (fun a b ↦ (hc.2.2.2.1 a b).1) (fun a b ↦ (hc.2.2.2.1 a b).2) hc.2.2.2.2
  have hoff : geoTransientOffset 1 2 1 1 0 0 0 = (3 : ℝ) / 25 := by
    rw [geoTransientOffset_eq]; norm_num
  have hadm' : IsADMSeq 1 2 1 (fun _ _ ↦ 0) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ))
      (fun x y ↦ 0 + 1 * x + 0 * y) uSeq vSeq hSeq := by
    rwa [show (fun x y : ℝ ↦ (0 : ℝ) + 1 * x + 0 * y) = condIII_h₀ 1 from
      funext fun x ↦ funext fun y ↦ by simp]
  have hlim (x y : ℝ) : Tendsto (fun t ↦ h x y t - (geoGrowthRate 1 2 1 1 0 * t + 0 + 1 * x +
      0 * y)) atTop (𝓝 ((3 : ℝ) / 25)) := by
    simpa only [zero_add] using
      ((cor1_linear_growing one_ne_zero one_pos 0 0 0 1 0 hadm' x y).2.2.2.1
        |>.add_const ((3 : ℝ) / 25)).congr fun t ↦ by dsimp only [h]; rw [hoff]; ring
  exact ⟨hadm, hthm2.2.2.2.1.2, hoff, by norm_num, hlim,
    fun x y h0 ↦ (by norm_num : (3 : ℝ) / 25 ≠ 0) (tendsto_nhds_unique (hlim x y) h0)⟩

/-! ### 6. Direct instantiations for Conditions I–IV and non-vacuity check -/

/-- Exact Theorem 2 solution and `IsSWESolution` conclusion for uniform initial velocity
`(uInit, vInit)` and linear free-surface height `h₀(x, y) = h̃x x + h̃y y`
(`thm:ADM_order_n_sin`). -/
def GeoOscSolution (F fBar tauBar hx hy uInit vInit : ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  let u := fun x y t ↦ ∑' n, uSeq n x y t
  let v := fun x y t ↦ ∑' n, vSeq n x y t
  let h := fun x y t ↦ ∑' n, hSeq n x y t
  let M := geoExactMatrixExp fBar tauBar hx hy
  let uInf := geoLimitU F fBar tauBar hx hy
  let vInf := geoLimitV F fBar tauBar hx hy
  (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
    Summable (fun n ↦ hSeq n x y t)) ∧
  IsSWESolution F fBar tauBar (fun _ _ ↦ 0) u v h ∧
  (∀ x y t,
    u x y t = uInf + M t 0 0 * (uInit - uInf) + M t 0 1 * (vInit - vInf) ∧
    v x y t = vInf + M t 1 0 * (uInit - uInf) + M t 1 1 * (vInit - vInf) ∧
    h x y t = geoGrowthRate F fBar tauBar hx hy * t + M t 2 0 * (uInit - uInf) +
      M t 2 1 * (vInit - vInf) + hx * x + hy * y)

/-- Unfolding equivalence for `GeoOscSolution`. -/
theorem geoOscSolution_iff (F fBar tauBar hx hy uInit vInit : ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) :
    GeoOscSolution F fBar tauBar hx hy uInit vInit uSeq vSeq hSeq ↔
      let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
      let h := fun x y t ↦ ∑' n, hSeq n x y t; let M := geoExactMatrixExp fBar tauBar hx hy
      let uInf := geoLimitU F fBar tauBar hx hy; let vInf := geoLimitV F fBar tauBar hx hy
      (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
        Summable (fun n ↦ hSeq n x y t)) ∧ IsSWESolution F fBar tauBar (fun _ _ ↦ 0) u v h ∧
      (∀ x y t, u x y t = uInf + M t 0 0 * (uInit - uInf) + M t 0 1 * (vInit - vInf) ∧
        v x y t = vInf + M t 1 0 * (uInit - uInf) + M t 1 1 * (vInit - vInf) ∧
        h x y t = geoGrowthRate F fBar tauBar hx hy * t + M t 2 0 * (uInit - uInf) +
          M t 2 1 * (vInit - vInf) + hx * x + hy * y) := by rfl

private lemma thm2_aff_ic {F fBar tauBar : ℝ} (hF : F ≠ 0) (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    (uInit vInit hx hy : ℝ) {h₀ : ℝ → ℝ → ℝ} (hh₀ : h₀ = fun x y ↦ hx * x + hy * y)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      h₀ uSeq vSeq hSeq) :
    GeoOscSolution F fBar tauBar hx hy uInit vInit uSeq vSeq hSeq := by
  subst hh₀
  have hlin : (fun x y : ℝ ↦ hx * x + hy * y) = fun x y ↦ 0 + hx * x + hy * y := by ext x y; ring
  have hadm' : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      (fun x y ↦ 0 + hx * x + hy * y) uSeq vSeq hSeq := by rwa [← hlin]
  obtain ⟨hc, hxx, hyy, hxy⟩ := affine_ic_props 0 hx hy
  obtain ⟨hsum, _, _, ⟨_, hsol⟩, _⟩ := thm2_adm_order_n_sin hadm' contDiff_const contDiff_const
    hc (dx_const uInit) (dx_const vInit) hxx (dy_const uInit) (dy_const vInit) hyy hxy
  rw [geoOscSolution_iff]
  refine ⟨hsum, hsol, fun x y t ↦ ?_⟩
  have hexp := thm2_explicit_solution_sin hF hfτ hadm' contDiff_const contDiff_const hc
    (dx_const uInit) (dx_const vInit) hxx (dy_const uInit) (dy_const vInit) hyy hxy x y t
  rw [dx_affine, dy_affine] at hexp; simpa only [mul_zero, add_zero, zero_add] using hexp

/-- Direct instantiation of Theorem 2 (`thm:ADM_order_n_sin`) for Condition I (`eq:IC_cond_I`). -/
theorem thm2_condI {F fBar tauBar hx hy : ℝ} (hF : F ≠ 0) (hf : fBar ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (condI_u₀ F fBar hy) (condI_v₀ F fBar hx)
      (condI_h₀ hx hy) uSeq vSeq hSeq) :
    GeoOscSolution F fBar tauBar hx hy (-hy / (F ^ 2 * fBar)) (hx / (F ^ 2 * fBar))
      uSeq vSeq hSeq :=
  thm2_aff_ic hF (by positivity) (-hy / (F ^ 2 * fBar)) (hx / (F ^ 2 * fBar)) hx hy rfl hadm
/-- Direct instantiation of Theorem 2 (`thm:ADM_order_n_sin`) for Condition II (`eq:IC_cond_II`). -/
theorem thm2_condII {F fBar tauBar hx hy : ℝ} (hF : F ≠ 0) (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condI_h₀ hx hy)
      uSeq vSeq hSeq) : GeoOscSolution F fBar tauBar hx hy 0 0 uSeq vSeq hSeq :=
  thm2_aff_ic hF hfτ 0 0 hx hy rfl hadm
/-- Direct instantiation of Theorem 2 (`thm:ADM_order_n_sin`) for Condition III
(`eq:IC_cond_III`). -/
theorem thm2_condIII {F fBar tauBar hx : ℝ} (hF : F ≠ 0) (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ hx)
      uSeq vSeq hSeq) : GeoOscSolution F fBar tauBar hx 0 0 0 uSeq vSeq hSeq :=
  thm2_aff_ic hF hfτ 0 0 hx 0 (by ext x y; simp) hadm
/-- Direct instantiation of Theorem 2 (`thm:ADM_order_n_sin`) for Condition IV (`eq:IC_cond_IV`). -/
theorem thm2_condIV {F fBar tauBar hy : ℝ} (hF : F ≠ 0) (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIV_h₀ hy)
      uSeq vSeq hSeq) : GeoOscSolution F fBar tauBar 0 hy 0 0 uSeq vSeq hSeq :=
  thm2_aff_ic hF hfτ 0 0 0 hy (by ext x y; simp) hadm

/-- Corollary 1 asymptotic velocity convergence, temporal height-derivative convergence, and
repaired linear height growth with sharp transient offset `C_∞` (`cor:linear_growing`) for
uniform initial velocity `(uInit, vInit)` and linear height `h₀(x, y) = h̃x x + h̃y y`. -/
def GeoLinearGrowth (F fBar tauBar hx hy uInit vInit : ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
  let h := fun x y t ↦ ∑' n, hSeq n x y t; let alpha := geoGrowthRate F fBar tauBar hx hy
  let cInf := geoTransientOffset F fBar tauBar hx hy uInit vInit
  Tendsto (fun t ↦ u x y t) atTop (𝓝 (geoLimitU F fBar tauBar hx hy)) ∧
  Tendsto (fun t ↦ v x y t) atTop (𝓝 (geoLimitV F fBar tauBar hx hy)) ∧
  Tendsto (fun t ↦ dt h x y t) atTop (𝓝 alpha) ∧
  Tendsto (fun t ↦ h x y t - (alpha * t + cInf + hx * x + hy * y)) atTop (𝓝 0) ∧
  Tendsto (fun t ↦ h x y t / t) atTop (𝓝 alpha)

/-- Unfolding equivalence for `GeoLinearGrowth`. -/
theorem geoLinearGrowth_iff (F fBar tauBar hx hy uInit vInit : ℝ)
    (uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ) (x y : ℝ) :
    GeoLinearGrowth F fBar tauBar hx hy uInit vInit uSeq vSeq hSeq x y ↔
      let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
      let h := fun x y t ↦ ∑' n, hSeq n x y t; let alpha := geoGrowthRate F fBar tauBar hx hy
      let cInf := geoTransientOffset F fBar tauBar hx hy uInit vInit
      Tendsto (fun t ↦ u x y t) atTop (𝓝 (geoLimitU F fBar tauBar hx hy)) ∧
      Tendsto (fun t ↦ v x y t) atTop (𝓝 (geoLimitV F fBar tauBar hx hy)) ∧
      Tendsto (fun t ↦ dt h x y t) atTop (𝓝 alpha) ∧
      Tendsto (fun t ↦ h x y t - (alpha * t + cInf + hx * x + hy * y)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ h x y t / t) atTop (𝓝 alpha) := by rfl

private lemma cor1_aff_ic {F fBar tauBar : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    (hfτ : fBar ^ 2 + tauBar ^ 2 ≠ 0) (uInit vInit hx hy : ℝ) {h₀ : ℝ → ℝ → ℝ}
    (hh₀ : h₀ = fun x y ↦ hx * x + hy * y) {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      h₀ uSeq vSeq hSeq) (x y : ℝ) :
    GeoLinearGrowth F fBar tauBar hx hy uInit vInit uSeq vSeq hSeq x y := by
  subst hh₀
  have hadm' : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (fun _ _ ↦ uInit) (fun _ _ ↦ vInit)
      (fun x y ↦ 0 + hx * x + hy * y) uSeq vSeq hSeq := by
    rwa [show (fun x y : ℝ ↦ (0 : ℝ) + hx * x + hy * y) = fun x y ↦ hx * x + hy * y by
      ext a b; ring]
  rw [geoLinearGrowth_iff]
  simpa only [add_zero] using cor1_linear_growing_aux hF htau hfτ uInit vInit 0 hx hy hadm' x y
/-- Direct instantiation of Corollary 1 (`cor:linear_growing`) for Condition I (`eq:IC_cond_I`). -/
theorem cor1_condI {F fBar tauBar hx hy : ℝ} (hF : F ≠ 0) (hf : fBar ≠ 0) (htau : 0 < tauBar)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) (condI_u₀ F fBar hy) (condI_v₀ F fBar hx)
      (condI_h₀ hx hy) uSeq vSeq hSeq) (x y : ℝ) :
    GeoLinearGrowth F fBar tauBar hx hy (-hy / (F ^ 2 * fBar)) (hx / (F ^ 2 * fBar))
      uSeq vSeq hSeq x y :=
  cor1_aff_ic hF htau
    (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hf) (sq_nonneg tauBar)))
    (-hy / (F ^ 2 * fBar)) (hx / (F ^ 2 * fBar)) hx hy rfl hadm x y
/-- Direct instantiation of Corollary 1 (`cor:linear_growing`) for Condition II
(`eq:IC_cond_II`). -/
theorem cor1_condII {F fBar tauBar hx hy : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condI_h₀ hx hy)
      uSeq vSeq hSeq) (x y : ℝ) : GeoLinearGrowth F fBar tauBar hx hy 0 0 uSeq vSeq hSeq x y :=
  cor1_aff_ic hF htau (by positivity) 0 0 hx hy rfl hadm x y
/-- Direct instantiation of Corollary 1 (`cor:linear_growing`) for Condition III
(`eq:IC_cond_III`). -/
theorem cor1_condIII {F fBar tauBar hx : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIII_h₀ hx)
      uSeq vSeq hSeq) (x y : ℝ) : GeoLinearGrowth F fBar tauBar hx 0 0 0 uSeq vSeq hSeq x y :=
  cor1_aff_ic hF htau (by positivity) 0 0 hx 0 (by ext a b; simp) hadm x y
/-- Direct instantiation of Corollary 1 (`cor:linear_growing`) for Condition IV
(`eq:IC_cond_IV`). -/
theorem cor1_condIV {F fBar tauBar hy : ℝ} (hF : F ≠ 0) (htau : 0 < tauBar)
    {uSeq vSeq hSeq : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hadm : IsADMSeq F fBar tauBar (fun _ _ ↦ 0) condII_u₀ condII_u₀ (condIV_h₀ hy)
      uSeq vSeq hSeq) (x y : ℝ) : GeoLinearGrowth F fBar tauBar 0 hy 0 0 uSeq vSeq hSeq x y :=
  cor1_aff_ic hF htau (by positivity) 0 0 0 hy (by ext a b; simp) hadm x y

/-- Non-degenerate joint-hypothesis witness for Condition I (`eq:IC_cond_I`), Theorem 2, and
Corollary 1 with `F = 1`, `fBar = 2`, `tauBar = 1`, `h̃x = 1`, `h̃y = 3` (all nonzero). -/
theorem thm2_cor1_nonvacuous :
    let u₀ := condI_u₀ 1 2 3; let v₀ := condI_v₀ 1 2 1; let h₀ := condI_h₀ 1 3
    let uSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).1
    let vSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).2.1
    let hSeq := fun n ↦ (admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ n).2.2
    let u := fun x y t ↦ ∑' n, uSeq n x y t; let v := fun x y t ↦ ∑' n, vSeq n x y t
    let h := fun x y t ↦ ∑' n, hSeq n x y t; let alpha := geoGrowthRate 1 2 1 1 3
    let cInf := geoTransientOffset 1 2 1 1 3 (u₀ 0 0) (v₀ 0 0)
    ((1 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ (3 : ℝ) ≠ 0) ∧
    IsADMSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀ uSeq vSeq hSeq ∧
    (∀ x y t, Summable (fun n ↦ uSeq n x y t) ∧ Summable (fun n ↦ vSeq n x y t) ∧
      Summable (fun n ↦ hSeq n x y t)) ∧ IsSWESolution 1 2 1 (fun _ _ ↦ 0) u v h ∧
    (∀ x y : ℝ, Tendsto (fun t ↦ u x y t) atTop (𝓝 (geoLimitU 1 2 1 1 3)) ∧
      Tendsto (fun t ↦ v x y t) atTop (𝓝 (geoLimitV 1 2 1 1 3)) ∧
      Tendsto (fun t ↦ dt h x y t) atTop (𝓝 alpha) ∧
      Tendsto (fun t ↦ h x y t - (alpha * t + h₀ 0 0 + cInf + 1 * x + 3 * y)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ h x y t / t) atTop (𝓝 alpha)) := by
  intro u₀ v₀ h₀ uSeq vSeq hSeq u v h alpha cInf
  have hadm := isADMSeq_admSeq 1 2 1 (fun _ _ ↦ 0) u₀ v₀ h₀
  obtain ⟨hsum, hsol, _⟩ := (geoOscSolution_iff ..).mp (thm2_condI one_ne_zero (by norm_num) hadm)
  refine ⟨by norm_num, hadm, hsum, hsol, fun x y ↦ ?_⟩
  have hcor := (geoLinearGrowth_iff ..).mp (cor1_condI one_ne_zero (by norm_num) one_pos hadm x y)
  dsimp only [u, v, h, uSeq, vSeq, hSeq, u₀, v₀, h₀, alpha, cInf] at hcor ⊢
  simpa only [condI_u₀_apply, condI_v₀_apply, condI_h₀_apply, mul_zero, add_zero, zero_add]
    using hcor

end Papers.arxiv_2304_14584
