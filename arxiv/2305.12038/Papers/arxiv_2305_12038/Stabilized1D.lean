/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.OneDimExact
public import Papers.arxiv_2305_12038.Galerkin1DStability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D SUPG Method and Steady Nodal Exactness

Formalization of Section 2.5 (`arXiv:2305.12038v4`) on `[0, L]` (`L > 0`, `N ≥ 1` uniform `P₁`
elements): element-interior strong residuals and `P₁` integration by parts; 1D SUPG weak form and
parameter reduction; and steady-state (`ω = 0`, `a ≠ 0`) exact stabilization parameter
`tauExactSteady`, discrete characteristic root matching, and nodal exactness.

## Main declarations

* Element-interior residuals & `P₁` integration by parts: `res1DGen`, `res1DGen_def`, `res1DLin`,
  `res1DLin_def`, `deriv_deriv_p1Eval_eq_zero_of_mem_Ioo`,
  `res1DGen_deriv_deriv_eq_res1DLin_of_mem_Ioo`, `inner1D_p1Deriv_mul_p1Eval_add`,
  `inner1D_p1Deriv_mul_p1Eval_of_boundary_zero`.
* 1D SUPG weak form & steady nodal exactness: `supgWeakForm1D`, `supgWeakForm1D_def`,
  `supgWeakForm1D_eq_sum_res1DGen`, `supgWeakForm1D_eq_galerkinWeakForm1D`, `tauExactSteady`,
  `tauExactSteady_def`, `tauExactSteady_pos`, `supg_steady_modified_diffusivity`,
  `supg_steady_elemPeclet_eq_tanh`, `supg_steady_discreteRoots_eq_exact`, `supg_steady_nodalExact`,
  `supg_steady_existsUnique_nodalExact`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`): Section 2.5.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Element-Interior Residuals, Second Derivatives, and `P₁` Integration by Parts -/

section ResidualsAndIBP

/-- General 1D element-interior strong residual `r(φ^h) = i ω φ^h + a φ^h_{,x} - κ φ^h_{,xx}`
with explicit second-derivative term `diff` (Eqs. `1D-SUPG`, `res`, `1D-vms`, `lsq-base`). -/
def res1DGen (a ω κ : ℂ) (L : ℝ) (N : ℕ) (diff : ℝ → ℂ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x - κ * diff x

/-- Definitional unfolding of `res1DGen`. -/
theorem res1DGen_def (a ω κ : ℂ) (L : ℝ) (N : ℕ) (diff : ℝ → ℂ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DGen a ω κ L N diff U x = Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x -
      κ * diff x := rfl

/-- Linear-element (`P₁`) 1D strong residual `r(φ^h) = i ω φ^h + a φ^h_{,x}` on element interiors
where `φ^h_{,xx} = 0` (Eq. `res`). -/
def res1DLin (a ω : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) : ℂ :=
  Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x

/-- Definitional unfolding of `res1DLin`. -/
theorem res1DLin_def (a ω : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DLin a ω L N U x = Complex.I * ω * p1Eval L N U x + a * p1Deriv L N U x := rfl

/-- Setting `diff = 0` reduces `res1DGen` to `res1DLin`. -/
@[simp, grind =]
theorem res1DGen_zero_diff (a ω κ : ℂ) (L : ℝ) (N : ℕ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DGen a ω κ L N 0 U x = res1DLin a ω L N U x := by simp [res1DGen_def, res1DLin_def]

/-- Additivity of `res1DLin` in the nodal vector `U`. -/
@[simp, grind =]
theorem res1DLin_add (a ω : ℂ) (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DLin a ω L N (U + V) x = res1DLin a ω L N U x + res1DLin a ω L N V x := by
  simp only [res1DLin_def, p1Eval_add, p1Deriv_add]; ring

/-- Subtraction of `res1DLin` in the nodal vector `U`. -/
@[simp, grind =]
theorem res1DLin_sub (a ω : ℂ) (L : ℝ) (N : ℕ) (U V : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DLin a ω L N (U - V) x = res1DLin a ω L N U x - res1DLin a ω L N V x := by
  simp only [res1DLin_def, p1Eval_sub, p1Deriv_sub]; ring

/-- Scalar homogeneity of `res1DLin` in the nodal vector `U`. -/
@[simp, grind =]
theorem res1DLin_smul (a ω : ℂ) (L : ℝ) (N : ℕ) (c : ℂ) (U : Fin (N + 1) → ℂ) (x : ℝ) :
    res1DLin a ω L N (c • U) x = c * res1DLin a ω L N U x := by
  simp only [res1DLin_def, p1Eval_smul, p1Deriv_smul]; ring

/-- Zero nodal vector evaluates to `0` under `res1DLin`. -/
@[simp, grind =]
theorem res1DLin_zero (a ω : ℂ) (L : ℝ) (N : ℕ) (x : ℝ) :
    res1DLin a ω L N 0 x = 0 := by simp [res1DLin_def]

/-- On every open uniform `P₁` element `(x_k, x_{k + 1})` (`k < N`), `deriv (deriv (p1Eval L N U))`
vanishes. -/
theorem deriv_deriv_p1Eval_eq_zero_of_mem_Ioo {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (U : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    deriv (deriv (p1Eval L N U)) x = 0 := by
  let c : ℂ := (U ⟨k + 1, by omega⟩ - U ⟨k, by omega⟩) / ((L / N : ℝ) : ℂ)
  have hev : deriv (p1Eval L N U) =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [← p1Deriv_eq_deriv_p1Eval_of_mem_Ioo hL hN U k ht, p1Deriv_eq_on_cell hL hN U hk ht]
  exact ((hasDerivAt_const x c).congr_of_eventuallyEq hev).deriv

/-- On every open `P₁` element `(x_k, x_{k + 1})` (`k < N`), `res1DGen` with `deriv (deriv (p1Eval L
N U))` equals `res1DLin`. -/
theorem res1DGen_deriv_deriv_eq_res1DLin_of_mem_Ioo (a ω κ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (U : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) {x : ℝ}
    (hx : x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    res1DGen a ω κ L N (fun y ↦ deriv (deriv (p1Eval L N U)) y) U x = res1DLin a ω L N U x := by
  rw [res1DGen_def, deriv_deriv_p1Eval_eq_zero_of_mem_Ioo hL hN U hk hx, mul_zero, sub_zero,
    res1DLin_def]

/-- Interval integrability on a uniform mesh cell from equality on the open cell with a
continuous function. -/
theorem intervalIntegrable_of_continuous_on_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (k : ℕ)
    {f g : ℝ → ℂ} (hg : Continuous g)
    (hfg : ∀ x ∈ Ioo (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)), f x =
      g x) :
    IntervalIntegrable f volume (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k +
      1)) := by
  refine (hg.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx; exact (hfg x hx).symm

/-- Cellwise interval integrability of bilinear combinations of `p1Eval` and `p1Deriv`. -/
theorem intervalIntegrable_p1_bilin_cell (c₁ c₂ d₁ d₂ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N + 1) → ℂ) {k : ℕ} (hk : k < N) :
    IntervalIntegrable (fun x ↦ (c₁ * p1Eval L N w x + c₂ * p1Deriv L N w x) *
      (d₁ * p1Eval L N U x + d₂ * p1Deriv L N U x)) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) :=
  intervalIntegrable_of_continuous_on_cell hL k
    (g := fun x ↦ (c₁ * p1Eval L N w x + c₂ * ((w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) /
      ((L / N : ℝ) : ℂ))) * (d₁ * p1Eval L N U x + d₂ * ((U ⟨k + 1, by omega⟩ - U ⟨k, by omega⟩) /
      ((L / N : ℝ) : ℂ))))
    (((continuous_const.mul (continuous_p1Eval L N w)).add continuous_const).mul
      ((continuous_const.mul (continuous_p1Eval L N U)).add continuous_const))
    fun _ hx ↦ by rw [p1Deriv_eq_on_cell hL hN w hk hx, p1Deriv_eq_on_cell hL hN U hk hx]

/-- 1D `P₁` integration by parts on `[0, L]`: `(w^h_{,x}, φ^h) + (w^h, φ^h_{,x}) = w_N U_N - w_0
U_0`. -/
theorem inner1D_p1Deriv_mul_p1Eval_add {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N +
    1) → ℂ) :
    inner1D L (p1Deriv L N w) (p1Eval L N U) + inner1D L (p1Eval L N w) (p1Deriv L N U) =
      w (Fin.last N) * U (Fin.last N) - w 0 * U 0 := by
  have hi1 : ∀ k < N, IntervalIntegrable (fun x ↦ p1Deriv L N w x * p1Eval L N U x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun _ hk ↦ by
    simpa using intervalIntegrable_p1_bilin_cell 0 1 1 0 hL hN w U hk
  have hi2 : ∀ k < N, IntervalIntegrable (fun x ↦ p1Eval L N w x * p1Deriv L N U x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun _ hk ↦ by
    simpa using intervalIntegrable_p1_bilin_cell 1 0 0 1 hL hN w U hk
  rw [inner1D_def, inner1D_def, ← intervalIntegral.integral_add
      (intervalIntegrable_uniformMesh_of_cells hN hi1) (intervalIntegrable_uniformMesh_of_cells hN
        hi2),
    sum_intervalIntegral_uniformMesh_cells hN (fun k hk ↦ (hi1 k hk).add (hi2 k hk))]
  have hcell : ∀ k ∈ Finset.range N,
      (∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        (p1Deriv L N w x * p1Eval L N U x + p1Eval L N w x * p1Deriv L N U x)) =
      (fun j ↦ if hj : j < N + 1 then w ⟨j, hj⟩ * U ⟨j, hj⟩ else 0) (k + 1) -
        (fun j ↦ if hj : j < N + 1 then w ⟨j, hj⟩ * U ⟨j, hj⟩ else 0) k := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun t ↦
      p1Eval L N w t * p1Eval L N U t)
      (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))
      ((continuous_p1Eval L N w).mul (continuous_p1Eval L N U)).continuousOn
      (fun x hx ↦
        (hasDerivAt_p1Eval_of_mem_Ioo hL hN w k hx).mul (hasDerivAt_p1Eval_of_mem_Ioo hL hN U k hx))
      ((hi1 k hkN).add (hi2 k hkN))]
    simp only [Nat.succ_eq_add_one, p1Eval_node hL hN w ⟨k + 1, by omega⟩,
      p1Eval_node hL hN U ⟨k + 1, by omega⟩, p1Eval_node hL hN w ⟨k, by omega⟩,
      p1Eval_node hL hN U ⟨k, by omega⟩, show k + 1 < N + 1 by omega, show k < N + 1 by omega,
        dite_true]
  rw [Finset.sum_congr rfl hcell,
    Finset.sum_range_sub (fun j ↦ if hj : j < N + 1 then w ⟨j, hj⟩ * U ⟨j, hj⟩ else 0)]
  simp only [Nat.lt_succ_self, Nat.zero_lt_succ, dite_true]; rfl

/-- 1D `P₁` integration by parts when `w` vanishes at both endpoints: `(w^h_{,x}, φ^h) = -(w^h,
φ^h_{,x})`. -/
theorem inner1D_p1Deriv_mul_p1Eval_of_boundary_zero {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0) (U : Fin (N + 1) → ℂ) :
    inner1D L (p1Deriv L N w) (p1Eval L N U) = -inner1D L (p1Eval L N w) (p1Deriv L N U) := by
  have hibp := inner1D_p1Deriv_mul_p1Eval_add hL hN w U
  rw [hw0, hwN, zero_mul, zero_mul, sub_self] at hibp; exact eq_neg_of_add_eq_zero_left hibp

end ResidualsAndIBP

/-! ### 2. 1D SUPG Weak Form and Steady Nodal Exactness -/

section SUPG1D

/-- 1D SUPG weak form (Eq. `1D-SUPG`) on `[0, L]` with `N` uniform `P₁` elements. -/
def supgWeakForm1D (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) : ℂ :=
  galerkinWeakForm1D a ω κ L N w U +
    (∑ k ∈ Finset.range N,
      ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x)

/-- Definitional unfolding of `supgWeakForm1D`. -/
theorem supgWeakForm1D_def (a ω κ τ : ℂ) (L : ℝ) (N : ℕ) (w U : Fin (N + 1) → ℂ) :
    supgWeakForm1D a ω κ τ L N w U = galerkinWeakForm1D a ω κ L N w U +
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x) := rfl

/-- Equivalence of `supgWeakForm1D` with the full-residual expression of Eq. `1D-SUPG`. -/
theorem supgWeakForm1D_eq_sum_res1DGen (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N + 1) → ℂ) :
    galerkinWeakForm1D a ω κ L N w U +
      (∑ k ∈ Finset.range N, ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k +
        1),
        (τ * a * p1Deriv L N w x) * res1DGen a ω κ L N (fun y ↦
          deriv (deriv (p1Eval L N U)) y) U x) =
      supgWeakForm1D a ω κ τ L N w U := by
  rw [supgWeakForm1D_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ intervalIntegral.integral_congr_Ioo_of_le
    (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k)) fun _ hx ↦ by
      rw [res1DGen_deriv_deriv_eq_res1DLin_of_mem_Ioo a ω κ hL hN U (Finset.mem_range.mp hk) hx]

/-- Scalar homogeneity in the right argument of `inner1D`. -/
theorem inner1D_const_mul_right (f g : ℝ → ℂ) (L : ℝ) (c : ℂ) :
    inner1D L f (fun x ↦ c * g x) = c * inner1D L f g := by
  rw [inner1D_def, inner1D_def, ← intervalIntegral.integral_const_mul]; congr 1; ext x; ring

/-- Additivity of convective and diffusive `inner1D` pairings in their scalar coefficients. -/
theorem add_inner1D_conv_and_diff (a₁ a₂ κ₁ κ₂ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) (w U : Fin (N + 1) → ℂ) :
    inner1D L (p1Eval L N w) (fun x ↦ a₁ * p1Deriv L N U x) +
        inner1D L (p1Eval L N w) (fun x ↦ a₂ * p1Deriv L N U x) =
      inner1D L (p1Eval L N w) (fun x ↦ (a₁ + a₂) * p1Deriv L N U x) ∧
      inner1D L (p1Deriv L N w) (fun x ↦ κ₁ * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ κ₂ * p1Deriv L N U x) =
      inner1D L (p1Deriv L N w) (fun x ↦ (κ₁ + κ₂) * p1Deriv L N U x) := by
  have hc1 : IntervalIntegrable (fun x ↦ p1Eval L N w x * p1Deriv L N U x) volume 0 L :=
    intervalIntegrable_uniformMesh_of_cells hN fun _ hk ↦ by
      simpa using intervalIntegrable_p1_bilin_cell 1 0 0 1 hL hN w U hk
  have hc2 : IntervalIntegrable (fun x ↦ p1Deriv L N w x * p1Deriv L N U x) volume 0 L :=
    intervalIntegrable_uniformMesh_of_cells hN fun _ hk ↦ by
      simpa using intervalIntegrable_p1_bilin_cell 0 1 0 1 hL hN w U hk
  have hi_mul : ∀ {f : ℝ → ℂ} (_ : IntervalIntegrable f volume 0 L) (c : ℂ) (g : ℝ → ℂ)
      (_ : ∀ x, g x = c * f x), IntervalIntegrable g volume 0 L :=
    fun hf c g hg ↦ by rw [funext hg]; exact hf.const_mul c
  refine ⟨?_, ?_⟩
  · rw [inner1D_def, inner1D_def, inner1D_def, ← intervalIntegral.integral_add
      (hi_mul hc1 a₁ _ fun _ ↦ by ring) (hi_mul hc1 a₂ _ fun _ ↦ by ring)]; congr 1; ext x; ring
  · rw [inner1D_def, inner1D_def, inner1D_def, ← intervalIntegral.integral_add
      (hi_mul hc2 κ₁ _ fun _ ↦ by ring) (hi_mul hc2 κ₂ _ fun _ ↦ by ring)]; congr 1; ext x; ring

/-- For boundary-vanishing test vectors (`w 0 = 0`, `w (Fin.last N) = 0`), the 1D SUPG weak
form reduces identically to `galerkinWeakForm1D` with `ã = a - i ω τ a` and `κ̃ = κ + τ a²`. -/
theorem supgWeakForm1D_eq_galerkinWeakForm1D (a ω κ τ : ℂ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 1 ≤ N) {w : Fin (N + 1) → ℂ} (hw0 : w 0 = 0) (hwN : w (Fin.last N) = 0)
    (U : Fin (N + 1) → ℂ) :
    supgWeakForm1D a ω κ τ L N w U =
      galerkinWeakForm1D (a - Complex.I * ω * τ * a) ω (κ + τ * a ^ 2) L N w U := by
  have hi : ∀ k < N, IntervalIntegrable (fun x ↦
    (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun _ hk ↦ by
    simpa [res1DLin_def] using intervalIntegrable_p1_bilin_cell 0 (τ * a) (Complex.I * ω) a hL hN w
      U hk
  have hint1 := (intervalIntegrable_uniformMesh_of_cells hN fun _ hk ↦ by
    simpa using intervalIntegrable_p1_bilin_cell 0 1 1 0 hL hN w U hk).const_mul (Complex.I * ω * τ
      * a)
  have hint2 := (intervalIntegrable_uniformMesh_of_cells hN fun _ hk ↦ by
    simpa using intervalIntegrable_p1_bilin_cell 0 1 0 1 hL hN w U hk).const_mul (τ * a ^ 2)
  have hsupg : ∑ k ∈ Finset.range N,
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x =
      inner1D L (p1Eval L N w) (fun x ↦ (-Complex.I * ω * τ * a) * p1Deriv L N U x) +
        inner1D L (p1Deriv L N w) (fun x ↦ (τ * a ^ 2) * p1Deriv L N U x) := by
    rw [← sum_intervalIntegral_uniformMesh_cells hN hi,
      show (fun x ↦ (τ * a * p1Deriv L N w x) * res1DLin a ω L N U x) =
        fun x ↦ (Complex.I * ω * τ * a) * (p1Deriv L N w x * p1Eval L N U x) +
          (τ * a ^ 2) * (p1Deriv L N w x * p1Deriv L N U x) by ext x; rw [res1DLin_def]; ring,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← inner1D_def, ← inner1D_def,
      inner1D_p1Deriv_mul_p1Eval_of_boundary_zero hL hN hw0 hwN U,
      inner1D_const_mul_right, inner1D_const_mul_right]; ring
  have ⟨hconv, hdiff⟩ :=
    add_inner1D_conv_and_diff a (-Complex.I * ω * τ * a) κ (τ * a ^ 2) hL hN w U
  rw [supgWeakForm1D_def, hsupg, galerkinWeakForm1D_def, galerkinWeakForm1D_def,
    show a - Complex.I * ω * τ * a = a + -Complex.I * ω * τ * a by ring]
  linear_combination hconv + hdiff

/-- Exact steady-state SUPG stabilization parameter `τ = (h / (2 a)) * (coth α - 1 / α)` (Eq.
`tau_e`). -/
def tauExactSteady (a h α : ℝ) : ℝ := (h / (2 * a)) * (Real.cosh α / Real.sinh α - 1 / α)

/-- Definitional unfolding of `tauExactSteady`. -/
theorem tauExactSteady_def (a h α : ℝ) :
    tauExactSteady a h α = (h / (2 * a)) * (Real.cosh α / Real.sinh α - 1 / α) := rfl

private lemma sinh_pos_mul_sub_pos {x : ℝ} (hx : 0 < x) : 0 < x * Real.cosh x - Real.sinh x := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici, mem_Ioi] at ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have hd : HasDerivAt f (t * Real.sinh t) t :=
      by convert h1.sub (Real.hasDerivAt_sinh t) using 1; ring
    rw [hd.deriv]; exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  simpa [f] using hf_mono (mem_Ici.mpr le_rfl) hx.le hx

private lemma one_lt_mul_coth_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 1 < x * (Real.cosh x / Real.sinh x)
    := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have ht : 0 < -x := neg_pos.mpr hneg; have hsinh := Real.sinh_pos_iff.mpr ht
    rw [show x * (Real.cosh x / Real.sinh x) = (-x) * (Real.cosh (-x) / Real.sinh (-x)) by
        rw [Real.cosh_neg, Real.sinh_neg]; ring, ← sub_pos,
      show (-x) * (Real.cosh (-x) / Real.sinh (-x)) - 1 =
        ((-x) * Real.cosh (-x) - Real.sinh (-x)) / Real.sinh (-x) by field_simp [hsinh.ne']]
    exact div_pos (sinh_pos_mul_sub_pos ht) hsinh
  · have hsinh := Real.sinh_pos_iff.mpr hpos
    rw [← sub_pos, show x * (Real.cosh x / Real.sinh x) - 1 =
      (x * Real.cosh x - Real.sinh x) / Real.sinh x by field_simp [hsinh.ne']]
    exact div_pos (sinh_pos_mul_sub_pos hpos) hsinh

/-- Strict positivity of `tauExactSteady a h (a * h / (2 * κ))` for all nonzero `a`, `h > 0`, `κ >
0`. -/
theorem tauExactSteady_pos {a h κ : ℝ} (ha : a ≠ 0) (hh : 0 < h) (hκ : 0 < κ) :
    0 < tauExactSteady a h (a * h / (2 * κ)) := by
  let α : ℝ := a * h / (2 * κ)
  rw [show tauExactSteady a h α = (κ / a ^ 2) * (α * (Real.cosh α / Real.sinh α) - 1) by
    rw [tauExactSteady_def]; dsimp [α]; field_simp [ha, hκ.ne']]
  exact mul_pos (div_pos hκ (sq_pos_of_ne_zero ha))
    (sub_pos.mpr (one_lt_mul_coth_of_ne_zero (div_ne_zero (mul_ne_zero ha hh.ne') (by positivity))))

/-- Modified steady SUPG diffusivity `κ + τ a² = κ α coth α` for `τ = tauExactSteady`. -/
theorem supg_steady_modified_diffusivity {a h κ : ℝ} (ha : a ≠ 0) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ)
    κ + tauExactSteady a h α * a ^ 2 = κ * α * (Real.cosh α / Real.sinh α) := by
  dsimp only; rw [tauExactSteady_def]; field_simp [ha, hκ.ne']; ring

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have hlt : |Real.sinh x| < |Real.cosh x| := sq_lt_sq.mp (by linarith [Real.cosh_sq_sub_sinh_sq x])
  rwa [abs_of_pos (Real.cosh_pos x)] at hlt

private lemma one_sub_tanh_ne_zero (x : ℝ) : 1 - Real.tanh x ≠ 0 :=
    by linarith [(abs_lt.mp (abs_tanh_lt_one x)).2]

private lemma one_add_tanh_div_one_sub_tanh (x : ℝ) : (1 + Real.tanh x) / (1 - Real.tanh x) =
    Real.exp (2 * x) := by
  rw [Real.tanh_eq_sinh_div_cosh, show (1 + Real.sinh x / Real.cosh x) / (1 -
    Real.sinh x / Real.cosh x) =
      (Real.cosh x + Real.sinh x) / (Real.cosh x -
        Real.sinh x) by field_simp [(Real.cosh_pos x).ne'],
    Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_sub]; congr 1; ring

/-- At steady state (`ω = 0`) with `τ = tauExactSteady`, the modified element Péclet number equals
`tanh α`. -/
theorem supg_steady_elemPeclet_eq_tanh {a h κ : ℝ} (ha : a ≠ 0) (hh : 0 < h) (hκ : 0 < κ) :
    let α : ℝ := a * h / (2 * κ); let τ : ℝ := tauExactSteady a h α
    elemPeclet (a : ℂ) (h : ℂ) ((κ + τ * a ^ 2 : ℝ) : ℂ) = (Real.tanh α : ℂ) := by
  dsimp only; set α : ℝ := a * h / (2 * κ)
  have hsinh := Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero ha hh.ne') (by positivity))
  rw [elemPeclet_def, supg_steady_modified_diffusivity ha hh hκ, Real.tanh_eq_sinh_div_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    show a * h / (2 * (κ * α * (Real.cosh α / Real.sinh α))) = Real.sinh α / Real.cosh α by
      dsimp [α]; field_simp [ha, hκ.ne', hh.ne', hsinh, (Real.cosh_pos α).ne']]

private lemma complex_sqrt_ofReal_sq (P : ℝ) : Complex.sqrt ((P : ℂ) ^ 2) = ((|P| : ℝ) : ℂ) := by
  rw [show (P : ℂ) ^ 2 = ((P ^ 2 : ℝ) : ℂ) by norm_cast, Complex.sqrt_eq_real_add_ite]
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, Complex.ofReal_im, le_refl,
    ↓reduceIte]
  rw [abs_of_nonneg (sq_nonneg P), sub_self, zero_div, Real.sqrt_zero, ← two_mul,
    mul_div_cancel_left₀ _ two_ne_zero, Real.sqrt_sq_eq_abs]; simp

private lemma charRoot_steady_pair (a L κ : ℝ) :
    charRootPlus a 0 L κ = ((pecletNumber a L κ + |pecletNumber a L κ| : ℝ) : ℂ) ∧
      charRootMinus a 0 L κ = ((pecletNumber a L κ - |pecletNumber a L κ| : ℝ) : ℂ) := by
  have hsqrt : Complex.sqrt ((pecletNumber a L κ : ℂ) ^ 2 + Complex.I * (womersleySq 0 L κ : ℂ)) =
      ((|pecletNumber a L κ| : ℝ) : ℂ) := by
    rw [womersleySq_zero_left, Complex.ofReal_zero, mul_zero, add_zero, complex_sqrt_ofReal_sq]
  refine ⟨?_, ?_⟩ <;> [rw [charRootPlus_def, hsqrt]; rw [charRootMinus_def,
    hsqrt]] <;> push_cast <;> rfl

/-- Discrete steady SUPG characteristic roots equal `{1, exp(2 α)}` and match exact ODE step factors
(Eq. `SUPG-der`). -/
theorem supg_steady_discreteRoots_eq_exact {a L κ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ := L / N; let α : ℝ := a * h / (2 * κ); let τ : ℝ := tauExactSteady a h α
    let αtilde : ℂ := elemPeclet (a : ℂ) (h : ℂ) ((κ + τ * a ^ 2 : ℝ) : ℂ)
    ({galerkinRootPlus αtilde 0, galerkinRootMinus αtilde 0} : Set ℂ) = {(1 : ℂ),
      Complex.exp ((2 * α : ℝ) : ℂ)} ∧
      ({Complex.exp (charRootPlus a 0 L κ * ((h / L : ℝ) : ℂ)),
          Complex.exp (charRootMinus a 0 L κ * ((h / L : ℝ) : ℂ))} : Set ℂ) =
        {(1 : ℂ), Complex.exp ((2 * α : ℝ) : ℂ)} := by
  dsimp only; have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  set h : ℝ := L / N; set α : ℝ := a * h / (2 * κ); set τ : ℝ := tauExactSteady a h α
  refine ⟨?_, ?_⟩
  · rw [supg_steady_elemPeclet_eq_tanh ha hh hκ,
    galerkinRoot_pair_steady (abs_lt.mp (abs_tanh_lt_one α)).2.ne,
      one_add_tanh_div_one_sub_tanh, Complex.ofReal_exp]
  · have hP_mul : pecletNumber a L κ * (h / L) = α := by
      dsimp [α, h]; rw [pecletNumber_def]; field_simp [hL.ne', hκ.ne']
    obtain ⟨hrp, hrm⟩ := charRoot_steady_pair a L κ; rw [hrp, hrm]
    rcases le_or_gt 0 (pecletNumber a L κ) with hP0 | hP0
    · rw [abs_of_nonneg hP0, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        show (((pecletNumber a L κ + pecletNumber a L κ : ℝ) : ℂ) * ((h / L : ℝ) : ℂ)) =
          ((2 * α : ℝ) : ℂ) by norm_cast; linarith [hP_mul], Set.pair_comm]
    · rw [abs_of_neg hP0, add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        show (((pecletNumber a L κ - -pecletNumber a L κ : ℝ) : ℂ) * ((h / L : ℝ) : ℂ)) =
          ((2 * α : ℝ) : ℂ) by norm_cast; linarith [hP_mul]]

private lemma exactSol1D_steady_node_eq_exp_ratio {a L κ : ℝ} (hL : 0 < L)
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) (A : ℕ) :
    let h : ℝ := L / N; let α : ℝ := a * h / (2 * κ)
    exactSol1D a 0 L κ (Real.uniformMeshNode 0 L N A) =
      (Complex.exp ((2 * α : ℝ) : ℂ) ^ A - 1) / (Complex.exp ((2 * α : ℝ) : ℂ) ^ N - 1) := by
  dsimp only; set h : ℝ := L / N; set α : ℝ := a * h / (2 * κ)
  have hP_mul : pecletNumber a L κ * (h / L) = α := by
    dsimp [α, h]; rw [pecletNumber_def]; field_simp [hL.ne', hκ.ne']
  have hP_eq : pecletNumber a L κ = (N : ℝ) * α := by
    dsimp [α, h]; rw [pecletNumber_def]; field_simp [hL.ne', hκ.ne',
      (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
  obtain ⟨hrp, hrm⟩ := charRoot_steady_pair a L κ
  rw [exactSol1D_def, hrp, hrm, uniformMeshNode_zero_left, show (A : ℝ) * (L / N) / L =
    (A : ℝ) * (h / L) by dsimp [h]; ring]
  have hexp_pow : ∀ k : ℕ, Complex.exp (((2 * pecletNumber a L κ : ℝ) : ℂ) *
      (((k : ℝ) * (h / L) : ℝ) : ℂ)) = Complex.exp ((2 * α : ℝ) : ℂ) ^ k := fun k ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; norm_cast; linear_combination (2 * (k : ℝ)) * hP_mul
  have hexp_N : Complex.exp ((2 * pecletNumber a L κ : ℝ) : ℂ) =
      Complex.exp ((2 * α : ℝ) : ℂ) ^ N := by
    rw [← Complex.exp_nat_mul]; congr 1; norm_cast; linear_combination 2 * hP_eq
  rcases le_or_gt 0 (pecletNumber a L κ) with hP0 | hP0
  · simp only [abs_of_nonneg hP0, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      show pecletNumber a L κ + pecletNumber a L κ = 2 * pecletNumber a L κ by ring, hexp_pow A,
        hexp_N]
  · simp only [abs_of_neg hP0, add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      show pecletNumber a L κ - -pecletNumber a L κ = 2 * pecletNumber a L κ by ring, hexp_pow A,
        hexp_N]
    rw [show (1 - Complex.exp ((2 * α : ℝ) : ℂ) ^ A) / (1 - Complex.exp ((2 * α : ℝ) : ℂ) ^ N) =
      (-(Complex.exp ((2 * α : ℝ) : ℂ) ^ A - 1)) / (-(Complex.exp ((2 * α : ℝ) : ℂ) ^ N -
        1)) by ring, neg_div_neg_eq]

private lemma supg_steady_galerkin_data {a L κ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ := L / N; let α : ℝ := a * h / (2 * κ); let τ : ℝ := tauExactSteady a h α;
      let κtilde : ℝ := κ + τ * a ^ 2
    ∃ U₀ : Fin (N + 1) → ℂ, U₀ 0 = 0 ∧ U₀ (Fin.last N) = 1 ∧
      (∀ w U, w 0 = 0 → w (Fin.last N) = 0 →
        supgWeakForm1D (a : ℂ) 0 (κ : ℂ) (τ : ℂ) L N w U =
          galerkinWeakForm1D (a : ℂ) ((0 : ℝ) : ℂ) (κtilde : ℂ) L N w U) ∧
      (∀ w, w 0 = 0 → w (Fin.last N) =
        0 → galerkinWeakForm1D (a : ℂ) ((0 : ℝ) : ℂ) (κtilde : ℂ) L N w U₀ = 0) ∧
      (∀ U, U 0 = 0 → U (Fin.last N) = 1 →
        (∀ w, w 0 = 0 → w (Fin.last N) =
          0 → galerkinWeakForm1D (a : ℂ) ((0 : ℝ) : ℂ) (κtilde : ℂ) L N w U = 0) → U = U₀) ∧
      (∀ A : Fin (N + 1), U₀ A = exactSol1D a 0 L κ (Real.uniformMeshNode 0 L N A.1)) := by
  dsimp only; have hh : 0 < L / N := div_pos hL (Nat.cast_pos.mpr (by omega))
  set h : ℝ := L / N; set α : ℝ := a * h / (2 * κ); set τ : ℝ := tauExactSteady a h α;
    set κtilde : ℝ := κ + τ * a ^ 2
  have hτ := tauExactSteady_pos ha hh hκ; have hκtilde_pos : 0 < κtilde := by positivity
  have hαtilde := supg_steady_elemPeclet_eq_tanh ha hh hκ
  have htanh_ne : Real.tanh α ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero ha hh.ne') (by positivity)))
      (Real.cosh_pos α).ne'
  have hαβ : elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κtilde : ℂ) ≠ 0 ∨
      elemWomersley (0 : ℂ) ((L / N : ℝ) : ℂ) (κtilde : ℂ) ≠ 0 :=
    Or.inl (by
      change elemPeclet (a : ℂ) (h : ℂ) (κtilde : ℂ) ≠ 0
      rw [hαtilde]; exact_mod_cast htanh_ne)
  have hden : 1 - elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κtilde : ℂ) -
      Complex.I * elemWomersley (0 : ℂ) ((L / N : ℝ) : ℂ) (κtilde : ℂ) ≠ 0 := by
    change 1 - elemPeclet (a : ℂ) (h : ℂ) (κtilde : ℂ) -
      Complex.I * elemWomersley 0 (h : ℂ) (κtilde : ℂ) ≠ 0
    rw [hαtilde, elemWomersley_def, zero_mul, zero_div, mul_zero, sub_zero]
    exact_mod_cast one_sub_tanh_ne_zero α
  obtain ⟨hU0, hUN, hUgal, huniq⟩ := galerkinWeakForm1D_unique_eq_galerkinNodalSol (a :=
    a) (ω := 0) hκtilde_pos hL hN hαβ hden
  let U₀ : Fin (N + 1) → ℂ := fun i ↦ galerkinNodalSol
    (elemPeclet (a : ℂ) ((L / N : ℝ) : ℂ) (κtilde : ℂ)) (elemWomersley (0 : ℝ) ((L / N : ℝ) : ℂ)
      (κtilde : ℂ)) N i.1
  refine ⟨U₀, hU0, hUN, fun w U hw0 hwN ↦ by
    rw [supgWeakForm1D_eq_galerkinWeakForm1D _ _ _ _ hL hN hw0 hwN,
      show (a : ℂ) - Complex.I * 0 * (τ : ℂ) * (a : ℂ) = (a : ℂ) by ring, show (0 : ℂ) =
        ((0 : ℝ) : ℂ) by simp,
      show (κ : ℂ) + (τ : ℂ) * (a : ℂ) ^ 2 = (κtilde : ℂ) by dsimp [κtilde]; push_cast; rfl],
        hUgal, huniq, fun A ↦ ?_⟩
  have hβ0 : elemWomersley ((0 : ℝ) : ℂ) (h : ℂ) (κtilde : ℂ) = 0 := by
    rw [elemWomersley_def, Complex.ofReal_zero, zero_mul, zero_div]
  change galerkinNodalSol (elemPeclet (a : ℂ) (h : ℂ) (κtilde : ℂ))
      (elemWomersley ((0 : ℝ) : ℂ) (h : ℂ) (κtilde : ℂ)) N A.1 = _
  rw [hαtilde, hβ0, galerkinNodalSol_steady (abs_lt.mp (abs_tanh_lt_one α)).2.ne N A.1,
    one_add_tanh_div_one_sub_tanh, Complex.ofReal_exp,
      exactSol1D_steady_node_eq_exp_ratio hL hκ hN A.1]

/-- Steady-state 1D SUPG nodal exactness (`ω = 0`): for `a ≠ 0`, `L > 0`, `κ > 0`, `N ≥ 1`. -/
theorem supg_steady_nodalExact {a L κ : ℝ} (ha : a ≠ 0) (hL : 0 < L) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) {U : Fin (N + 1) → ℂ} (hU0 : U 0 = 0) (hUN : U (Fin.last N) = 1)
    (hsupg : ∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
      supgWeakForm1D (a : ℂ) 0 (κ : ℂ) ((tauExactSteady a (L / N) (a * (L / N) / (2 * κ)) : ℝ) : ℂ)
        L N w U = 0) :
    ∀ A : Fin (N + 1), U A = exactSol1D a 0 L κ (Real.uniformMeshNode 0 L N A.1) := by
  obtain ⟨U₀, _, _, hred, _, huniq, hUexact⟩ := supg_steady_galerkin_data ha hL hκ hN
  intro A; rw [huniq U hU0 hUN fun w hw0 hwN ↦ by rw [← hred w U hw0 hwN]; exact hsupg w hw0 hwN,
    hUexact A]

/-- Existence, uniqueness, and nodal exactness of the steady-state 1D SUPG solution (`ω = 0`). -/
theorem supg_steady_existsUnique_nodalExact {a L κ : ℝ} (ha : a ≠ 0) (hL : 0 < L)
    (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ := L / N; let α : ℝ := a * h / (2 * κ); let τ : ℝ := tauExactSteady a h α
    ∃! U : Fin (N + 1) → ℂ, U 0 = 0 ∧ U (Fin.last N) = 1 ∧
      (∀ w : Fin (N + 1) → ℂ, w 0 = 0 → w (Fin.last N) = 0 →
        supgWeakForm1D (a : ℂ) 0 (κ : ℂ) (τ : ℂ) L N w U = 0) ∧
      (∀ A : Fin (N + 1), U A = exactSol1D a 0 L κ (Real.uniformMeshNode 0 L N A.1)) := by
  obtain ⟨U₀, h0, hUN, hred, hUgal, huniq, hUexact⟩ := supg_steady_galerkin_data ha hL hκ hN
  refine ⟨U₀, ⟨h0, hUN, fun w hw0 hwN ↦ by rw [hred w U₀ hw0 hwN]; exact hUgal w hw0 hwN, hUexact⟩,
    fun U ⟨hU0, hUN', hsupg, _⟩ ↦ huniq U hU0 hUN' fun w hw0 hwN ↦ by
      rw [← hred w U hw0 hwN]; exact hsupg w hw0 hwN⟩

end SUPG1D

end Papers.arxiv_2305_12038

end
