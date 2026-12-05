module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.Defs
public import Papers.arxiv_2308_10357.ResidualViscosity
public import Papers.arxiv_2308_10357.Extensions2D

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D Residual-Consistent Artificial Viscosity (`arXiv:2308.10357v1`, §5.3)
Formalization of Section 5.3 (`section_ext.tex`, L207–219,
`eq:ext_ev_res`, `eq:ext_ev_vh`) under standard Lean axioms. Errata: None.
-/

public section

namespace Papers.arxiv_2308_10357

/-! ### Fully Discrete 2D Cellular Specific-Entropy Residual (§5.3) -/

/-- Fully discrete 2D cellular specific-entropy residual (`section_ext.tex` L215). -/
noncomputable def discreteCellEntropyResidual2D (γ hx hy dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) : ℝ :=
  semiCellEntropyResidual2D γ hx hy (bdfTimeDeriv dt n sCellHist) WCell W00 W10 W01 W11
theorem discreteCellEntropyResidual2D_def (γ hx hy dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    discreteCellEntropyResidual2D γ hx hy dt n sCellHist WCell W00 W10 W01 W11 =
      semiCellEntropyResidual2D γ hx hy
        (bdfTimeDeriv dt n sCellHist) WCell W00 W10 W01 W11 := by rfl
@[simp] theorem discreteCellEntropyResidual2D_apply (γ hx hy dt : ℝ) (n : ℕ)
    (sCellHist : ℕ → ℝ) (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    discreteCellEntropyResidual2D γ hx hy dt n sCellHist WCell W00 W10 W01 W11 =
      bdfTimeDeriv dt n sCellHist + velocityX2D WCell * ((specificEntropy2D γ W10 +
        specificEntropy2D γ W11 - specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
      velocityY2D WCell * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
        specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy)) := by
  rw [discreteCellEntropyResidual2D_def, semiCellEntropyResidual2D_def]
theorem discreteCellEntropyResidual2D_one (γ hx hy dt : ℝ) (sCellHist : ℕ → ℝ)
    (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    discreteCellEntropyResidual2D γ hx hy dt 1 sCellHist WCell W00 W10 W01 W11 =
      (sCellHist 1 - sCellHist 0) / dt + velocityX2D WCell * ((specificEntropy2D γ W10 +
        specificEntropy2D γ W11 - specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
      velocityY2D WCell * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
        specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy)) := by
  rw [discreteCellEntropyResidual2D_apply, bdfTimeDeriv_one]
theorem discreteCellEntropyResidual2D_of_two_le (γ hx hy dt : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (sCellHist : ℕ → ℝ) (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    discreteCellEntropyResidual2D γ hx hy dt n sCellHist WCell W00 W10 W01 W11 =
      (3 * sCellHist n - 4 * sCellHist (n - 1) + sCellHist (n - 2)) / (2 * dt) +
        velocityX2D WCell * ((specificEntropy2D γ W10 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W01) / (2 * hx)) +
        velocityY2D WCell * ((specificEntropy2D γ W01 + specificEntropy2D γ W11 -
          specificEntropy2D γ W00 - specificEntropy2D γ W10) / (2 * hy)) := by
  rw [discreteCellEntropyResidual2D_apply, bdfTimeDeriv_of_two_le dt hn]
theorem discreteCellEntropyResidual2D_ge_two_eq_bdf2Derivative (γ hx hy dt : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (sCellHist : ℕ → ℝ) (WCell W00 W10 W01 W11 : Fin 4 → ℝ) :
    discreteCellEntropyResidual2D γ hx hy dt n sCellHist WCell W00 W10 W01 W11 =
      semiCellEntropyResidual2D γ hx hy (_root_.bdf2Derivative dt
        (sCellHist (n - 2)) (sCellHist (n - 1)) (sCellHist n)) WCell W00 W10 W01 W11 := by
  rw [discreteCellEntropyResidual2D_def, bdfTimeDeriv_ge_two_eq_bdf2Derivative dt hn]

/-! ### 2D Global Normalization Scales and Shock Indicator (§5.3) -/

/-- Global 2D cellular `L¹`-mean scale (`section_ext.tex` L215). -/
noncomputable def cellAbsMean2D {Nx Ny : ℕ} (zCell : Fin Nx → Fin Ny → ℝ) : ℝ :=
  (∑ i : Fin Nx, ∑ j : Fin Ny, |zCell i j|) / ((Nx * Ny : ℕ) : ℝ)
theorem cellAbsMean2D_def {Nx Ny : ℕ} (zCell : Fin Nx → Fin Ny → ℝ) :
    cellAbsMean2D zCell =
      (∑ i : Fin Nx, ∑ j : Fin Ny, |zCell i j|) / ((Nx * Ny : ℕ) : ℝ) := by rfl
theorem cellAbsMean2D_nonneg {Nx Ny : ℕ} (zCell : Fin Nx → Fin Ny → ℝ) :
    0 ≤ cellAbsMean2D zCell := by rw [cellAbsMean2D_def]; positivity
theorem cellAbsMean2D_eq_area_mul {Nx Ny : ℕ} {hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (zCell : Fin Nx → Fin Ny → ℝ) :
    cellAbsMean2D zCell = (∑ i : Fin Nx, ∑ j : Fin Ny, (hx * hy) * |zCell i j|) /
      ((hx * hy) * ((Nx * Ny : ℕ) : ℝ)) := by
  rw [cellAbsMean2D_def]; simp_rw [← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (mul_ne_zero hhx hhy)]

/-- Global 2D `L∞`-deviation scale across nodes and cell centers (`section_ext.tex` L215). -/
noncomputable def maxDeviation2D {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (zNode : Fin (Nx + 1) → Fin (Ny + 1) → ℝ) (zCell : Fin Nx → Fin Ny → ℝ) (zMean : ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦ |zNode p.1 p.2 - zMean|)
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hNx⟩, ⟨0, hNy⟩)⟩)
      fun p : Fin Nx × Fin Ny ↦ |zCell p.1 p.2 - zMean|)
theorem maxDeviation2D_def {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (zNode : Fin (Nx + 1) → Fin (Ny + 1) → ℝ) (zCell : Fin Nx → Fin Ny → ℝ) (zMean : ℝ) :
    maxDeviation2D hNx hNy zNode zCell zMean = max
      (Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦ |zNode p.1 p.2 - zMean|)
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hNx⟩, ⟨0, hNy⟩)⟩)
        fun p : Fin Nx × Fin Ny ↦ |zCell p.1 p.2 - zMean|) := by rfl
theorem abs_sub_le_maxDeviation2D_node {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (zNode : Fin (Nx + 1) → Fin (Ny + 1) → ℝ) (zCell : Fin Nx → Fin Ny → ℝ) (zMean : ℝ)
    (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    |zNode i j - zMean| ≤ maxDeviation2D hNx hNy zNode zCell zMean :=
  (Finset.le_sup' (f := fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦ |zNode p.1 p.2 - zMean|)
    (Finset.mem_univ (i, j))).trans (le_max_left _ _)
theorem abs_sub_le_maxDeviation2D_cell {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (zNode : Fin (Nx + 1) → Fin (Ny + 1) → ℝ) (zCell : Fin Nx → Fin Ny → ℝ) (zMean : ℝ)
    (i : Fin Nx) (j : Fin Ny) : |zCell i j - zMean| ≤ maxDeviation2D hNx hNy zNode zCell zMean :=
  (Finset.le_sup' (f := fun p : Fin Nx × Fin Ny ↦ |zCell p.1 p.2 - zMean|)
    (Finset.mem_univ (i, j))).trans (le_max_right _ _)
theorem maxDeviation2D_nonneg {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (zNode : Fin (Nx + 1) → Fin (Ny + 1) → ℝ) (zCell : Fin Nx → Fin Ny → ℝ) (zMean : ℝ) :
    0 ≤ maxDeviation2D hNx hNy zNode zCell zMean :=
  (abs_nonneg _).trans (abs_sub_le_maxDeviation2D_node hNx hNy zNode zCell zMean 0 0)

/-- Dimensionless 2D cellular shock indicator (`section_ext.tex` L215, `eq:ext_ev_vh`). -/
noncomputable def shockIndicator2D (hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps : ℝ) : ℝ :=
  (directionalMeshLength2D hx hy v₁ v₂ * |resS| / vMax) / (δs + δS / ρMean + eps * sMean)
theorem shockIndicator2D_def (hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps : ℝ) :
    shockIndicator2D hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps =
      (directionalMeshLength2D hx hy v₁ v₂ * |resS| / vMax) /
        (δs + δS / ρMean + eps * sMean) := by rfl
@[simp] theorem shockIndicator2D_apply (hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps : ℝ) :
    shockIndicator2D hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps =
      (directionalMeshLength2D hx hy v₁ v₂ * |resS| / vMax) /
        (δs + δS / ρMean + eps * sMean) := by rfl
theorem shockIndicator2D_eq_shockIndicator1D (hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps : ℝ) :
    shockIndicator2D hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps =
      shockIndicator1D (directionalMeshLength2D hx hy v₁ v₂) resS vMax δs δS ρMean sMean eps := by
  rw [shockIndicator2D_def, shockIndicator1D_def]
theorem shockIndicator2D_nonneg {hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps : ℝ} (hhx : 0 ≤ hx)
    (hhy : 0 ≤ hy) (hv : 0 < vMax) (hδs : 0 ≤ δs) (hδS : 0 ≤ δS) (hρ : 0 < ρMean)
    (heps : 0 ≤ eps) (hs : 0 ≤ sMean) :
    0 ≤ shockIndicator2D hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps := by
  rw [shockIndicator2D_eq_shockIndicator1D]; exact shockIndicator1D_nonneg
    (directionalMeshLength2D_nonneg hhx hhy v₁ v₂) hv hδs hδS hρ heps hs
/-- Asymptotic scaling of `shockIndicator2D` (`section_ext.tex` L215). -/
theorem shockIndicator2D_le_of_res_le
    {hx hy hBound v₁ v₂ resS vMax δs δS ρMean sMean eps C_res v_min D_min : ℝ} {p : ℕ}
    (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (hhB : Real.sqrt (hx ^ 2 + hy ^ 2) ≤ hBound)
    (hv_min : 0 < v_min) (hv : v_min ≤ vMax) (hD_min : 0 < D_min)
    (hD : D_min ≤ δs + δS / ρMean + eps * sMean) (hres : |resS| ≤ C_res * hBound ^ p) :
    shockIndicator2D hx hy v₁ v₂ resS vMax δs δS ρMean sMean eps ≤
      (C_res / (v_min * D_min)) * hBound ^ (p + 1) := by
  rw [shockIndicator2D_eq_shockIndicator1D]
  have hd1 := (directionalMeshLength2D_le_hypot hx hy v₁ v₂).trans hhB
  refine le_trans ?_ (shockIndicator1D_le_of_res_le
    ((directionalMeshLength2D_nonneg hhx hhy v₁ v₂).trans hd1) hv_min hv hD_min hD hres)
  rw [shockIndicator1D_apply, shockIndicator1D_apply]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd1
    (abs_nonneg _)) (lt_of_lt_of_le hv_min hv).le) (lt_of_lt_of_le hD_min hD).le

/-! ### 2D Normalizer, Tensor-Product Smoothers, and Full Artificial Viscosity (§5.3) -/

/-- 2D normalizer `N` (`section_ext.tex` L215). -/
noncomputable def normalizeIndicator2D {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  Z i j / max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hNx⟩, ⟨0, hNy⟩)⟩)
    fun p : Fin Nx × Fin Ny ↦ Z p.1 p.2)
theorem normalizeIndicator2D_def {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    normalizeIndicator2D hNx hNy Z i j = Z i j / max 1 (Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hNx⟩, ⟨0, hNy⟩)⟩)
      fun p : Fin Nx × Fin Ny ↦ Z p.1 p.2) := by rfl
theorem normalizeIndicator2D_nonneg {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b) (i : Fin Nx) (j : Fin Ny) :
    0 ≤ normalizeIndicator2D hNx hNy Z i j := by
  rw [normalizeIndicator2D_def]; exact div_nonneg (hZ i j) (zero_le_one.trans (le_max_left _ _))
theorem normalizeIndicator2D_le_one {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    normalizeIndicator2D hNx hNy Z i j ≤ 1 := by
  rw [normalizeIndicator2D_def]
  exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).mpr
    ((Finset.le_sup' (f := fun p : Fin Nx × Fin Ny ↦ Z p.1 p.2)
      (Finset.mem_univ (i, j))).trans (le_max_right _ _))
theorem normalizeIndicator2D_mem_Icc {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b) (i : Fin Nx) (j : Fin Ny) :
    0 ≤ normalizeIndicator2D hNx hNy Z i j ∧ normalizeIndicator2D hNx hNy Z i j ≤ 1 :=
  ⟨normalizeIndicator2D_nonneg hNx hNy hZ i j, normalizeIndicator2D_le_one hNx hNy Z i j⟩
theorem normalizeIndicator2D_le_self {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {Z : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny} (hZ : 0 ≤ Z i j) :
    normalizeIndicator2D hNx hNy Z i j ≤ Z i j := by
  rw [normalizeIndicator2D_def]; exact div_le_self hZ (le_max_left _ _)

/-- `x`-directional 3-point maximum filter step on a 2D cell grid. -/
def smoothMaxStepX2D {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  smoothMaxStep1D (fun a ↦ Z a j) i
theorem smoothMaxStepX2D_def {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothMaxStepX2D Z i j = smoothMaxStep1D (fun a ↦ Z a j) i := by rfl
theorem smoothMaxStepX2D_nonneg {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b)
    (i : Fin Nx) (j : Fin Ny) : 0 ≤ smoothMaxStepX2D Z i j := by
  rw [smoothMaxStepX2D_def]; exact smoothMaxStep1D_nonneg (fun a ↦ hZ a j) i
theorem smoothMaxStepX2D_le {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {B : ℝ} (hZ : ∀ a b, Z a b ≤ B)
    (i : Fin Nx) (j : Fin Ny) : smoothMaxStepX2D Z i j ≤ B := by
  rw [smoothMaxStepX2D_def]; exact smoothMaxStep1D_le (fun a ↦ hZ a j) i
@[simp] theorem smoothMaxStepX2D_const {Nx Ny : ℕ} (c : ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothMaxStepX2D (fun _ _ ↦ c) i j = c := by rw [smoothMaxStepX2D_def, smoothMaxStep1D_const]

/-- Tensor-product 2D 3×3 maximum filter step `M_max` (`section_ext.tex` L215). -/
def smoothMaxStep2D {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  smoothMaxStep1D (fun b ↦ smoothMaxStepX2D Z i b) j
theorem smoothMaxStep2D_def {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothMaxStep2D Z i j = smoothMaxStep1D (fun b ↦ smoothMaxStepX2D Z i b) j := by rfl
theorem smoothMaxStep2D_nonneg {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b)
    (i : Fin Nx) (j : Fin Ny) : 0 ≤ smoothMaxStep2D Z i j := by
  rw [smoothMaxStep2D_def]; exact smoothMaxStep1D_nonneg (smoothMaxStepX2D_nonneg hZ i) j
theorem smoothMaxStep2D_le {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {B : ℝ} (hZ : ∀ a b, Z a b ≤ B)
    (i : Fin Nx) (j : Fin Ny) : smoothMaxStep2D Z i j ≤ B := by
  rw [smoothMaxStep2D_def]; exact smoothMaxStep1D_le (smoothMaxStepX2D_le hZ i) j
@[simp] theorem smoothMaxStep2D_const {Nx Ny : ℕ} (c : ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothMaxStep2D (fun _ _ ↦ c) i j = c := by
  rw [smoothMaxStep2D_def]; simp_rw [smoothMaxStepX2D_const]; exact smoothMaxStep1D_const c j

/-- `x`-directional 3-point low-pass averaging filter step on a 2D cell grid. -/
noncomputable def smoothAveStepX2D {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ := smoothAveStep1D (fun a ↦ Z a j) i
theorem smoothAveStepX2D_def {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothAveStepX2D Z i j = smoothAveStep1D (fun a ↦ Z a j) i := by rfl
theorem smoothAveStepX2D_nonneg {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b)
    (i : Fin Nx) (j : Fin Ny) : 0 ≤ smoothAveStepX2D Z i j := by
  rw [smoothAveStepX2D_def]; exact smoothAveStep1D_nonneg (fun a ↦ hZ a j) i
theorem smoothAveStepX2D_le {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {B : ℝ} (hZ : ∀ a b, Z a b ≤ B)
    (i : Fin Nx) (j : Fin Ny) : smoothAveStepX2D Z i j ≤ B := by
  rw [smoothAveStepX2D_def]; exact smoothAveStep1D_le (fun a ↦ hZ a j) i
@[simp] theorem smoothAveStepX2D_const {Nx Ny : ℕ} (c : ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothAveStepX2D (fun _ _ ↦ c) i j = c := by rw [smoothAveStepX2D_def, smoothAveStep1D_const]

/-- Tensor-product 2D 3×3 low-pass averaging filter step `M_ave` (`section_ext.tex` L215). -/
noncomputable def smoothAveStep2D {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ := smoothAveStep1D (fun b ↦ smoothAveStepX2D Z i b) j
theorem smoothAveStep2D_def {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothAveStep2D Z i j = smoothAveStep1D (fun b ↦ smoothAveStepX2D Z i b) j := by rfl
theorem smoothAveStep2D_nonneg {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b)
    (i : Fin Nx) (j : Fin Ny) : 0 ≤ smoothAveStep2D Z i j := by
  rw [smoothAveStep2D_def]; exact smoothAveStep1D_nonneg (smoothAveStepX2D_nonneg hZ i) j
theorem smoothAveStep2D_le {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {B : ℝ} (hZ : ∀ a b, Z a b ≤ B)
    (i : Fin Nx) (j : Fin Ny) : smoothAveStep2D Z i j ≤ B := by
  rw [smoothAveStep2D_def]; exact smoothAveStep1D_le (smoothAveStepX2D_le hZ i) j
@[simp] theorem smoothAveStep2D_const {Nx Ny : ℕ} (c : ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothAveStep2D (fun _ _ ↦ c) i j = c := by
  rw [smoothAveStep2D_def]; simp_rw [smoothAveStepX2D_const]; exact smoothAveStep1D_const c j

/-- Composite 2D smoothing operator `M = M_ave^3 ∘ M_max^2` (`section_ext.tex` L215). -/
noncomputable def smoothIndicator2D {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) : Fin Nx → Fin Ny → ℝ :=
  smoothAveStep2D^[3] (smoothMaxStep2D^[2] Z)
theorem smoothIndicator2D_def {Nx Ny : ℕ} (Z : Fin Nx → Fin Ny → ℝ) :
    smoothIndicator2D Z = smoothAveStep2D^[3] (smoothMaxStep2D^[2] Z) := by rfl
theorem smoothIndicator2D_nonneg {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} (hZ : ∀ a b, 0 ≤ Z a b)
    (i : Fin Nx) (j : Fin Ny) : 0 ≤ smoothIndicator2D Z i j := by
  rw [smoothIndicator2D_def]; exact smoothAveStep2D_nonneg (smoothAveStep2D_nonneg
    (smoothAveStep2D_nonneg (smoothMaxStep2D_nonneg (smoothMaxStep2D_nonneg hZ)))) i j
theorem smoothIndicator2D_le {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {B : ℝ} (hZ : ∀ a b, Z a b ≤ B)
    (i : Fin Nx) (j : Fin Ny) : smoothIndicator2D Z i j ≤ B := by
  rw [smoothIndicator2D_def]; exact smoothAveStep2D_le (smoothAveStep2D_le
    (smoothAveStep2D_le (smoothMaxStep2D_le (smoothMaxStep2D_le hZ)))) i j
theorem smoothIndicator2D_mem_Icc {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ}
    (hZ : ∀ a b, 0 ≤ Z a b ∧ Z a b ≤ 1) (i : Fin Nx) (j : Fin Ny) :
    0 ≤ smoothIndicator2D Z i j ∧ smoothIndicator2D Z i j ≤ 1 :=
  ⟨smoothIndicator2D_nonneg (fun a b ↦ (hZ a b).1) i j,
    smoothIndicator2D_le (fun a b ↦ (hZ a b).2) i j⟩
@[simp] theorem smoothIndicator2D_const {Nx Ny : ℕ} (c : ℝ) (i : Fin Nx) (j : Fin Ny) :
    smoothIndicator2D (fun _ _ ↦ c) i j = c := by
  have hm : smoothMaxStep2D (fun (_ : Fin Nx) (_ : Fin Ny) ↦ c) = fun _ _ ↦ c := by ext; simp
  have ha : smoothAveStep2D (fun (_ : Fin Nx) (_ : Fin Ny) ↦ c) = fun _ _ ↦ c := by ext; simp
  rw [smoothIndicator2D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hm, ha]

/-- Full 2D cellular residual-consistent artificial viscosity (`eq:ext_ev_vh`). -/
noncomputable def fullCellArtificialViscosity2D {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (γ hx hy z₀ : ℝ) (WCell : Fin Nx → Fin Ny → Fin 4 → ℝ) (Z : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  cellArtificialViscosity2D γ hx hy (WCell i j)
    (smoothIndicator2D (fun a b ↦ sharpenIndicator z₀ (normalizeIndicator2D hNx hNy Z a b)) i j)
theorem fullCellArtificialViscosity2D_def {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (γ hx hy z₀ : ℝ) (WCell : Fin Nx → Fin Ny → Fin 4 → ℝ) (Z : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j =
      cellArtificialViscosity2D γ hx hy (WCell i j) (smoothIndicator2D (fun a b ↦
        sharpenIndicator z₀ (normalizeIndicator2D hNx hNy Z a b)) i j) := by rfl
@[simp] theorem fullCellArtificialViscosity2D_apply {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (γ hx hy z₀ : ℝ) (WCell : Fin Nx → Fin Ny → Fin 4 → ℝ) (Z : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) :
    fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j =
      (directionalMeshLength2D hx hy (velocityX2D (WCell i j)) (velocityY2D (WCell i j)) *
        eulerMaxCharSpeed2D γ (WCell i j) / 4) * smoothIndicator2D (fun a b ↦
          sharpenIndicator z₀ (normalizeIndicator2D hNx hNy Z a b)) i j := by
  rw [fullCellArtificialViscosity2D_def, cellArtificialViscosity2D_def]

/-! ### Smoothness Preservation and 2D Shock-Wave Saturation (§5.3) -/

/-- Nonnegativity of `eulerMaxCharSpeed2D γ W = √(v₁² + v₂²) + c_s(W)`. -/
theorem eulerMaxCharSpeed2D_nonneg (γ : ℝ) (W : Fin 4 → ℝ) : 0 ≤ eulerMaxCharSpeed2D γ W := by
  rw [eulerMaxCharSpeed2D_apply]; exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Boundedness of `fullCellArtificialViscosity2D` when `0 ≤ hx` and `0 ≤ hy` (`eq:ext_ev_vh`). -/
theorem fullCellArtificialViscosity2D_mem_Icc {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (γ : ℝ) {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (z₀ : ℝ)
    (WCell : Fin Nx → Fin Ny → Fin 4 → ℝ) (Z : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    0 ≤ fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j ∧
      fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j ≤
        directionalMeshLength2D hx hy (velocityX2D (WCell i j)) (velocityY2D (WCell i j)) *
          eulerMaxCharSpeed2D γ (WCell i j) / 4 := by
  have hm := smoothIndicator2D_mem_Icc
    (fun a b ↦ sharpenIndicator_mem_Icc z₀ (normalizeIndicator2D hNx hNy Z a b)) i j
  rw [fullCellArtificialViscosity2D_def]
  exact ⟨cellArtificialViscosity2D_nonneg γ hhx hhy (WCell i j) hm.1,
    cellArtificialViscosity2D_le_vonNeumannRichtmyer γ hhx hhy (WCell i j) hm.2⟩
/-- General asymptotic scaling of `smoothIndicator2D` (`section_ext.tex` L215). -/
theorem smoothIndicator2D_scaling_bound {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {z₀ hBound C_Z : ℝ} {p : ℕ} (hz₀ : 0 < z₀) (_hh : 0 ≤ hBound) {Z : Fin Nx → Fin Ny → ℝ}
    (hZ : ∀ a b, 0 ≤ Z a b ∧ Z a b ≤ C_Z * hBound ^ p) (i : Fin Nx) (j : Fin Ny) :
    smoothIndicator2D (fun a b ↦ sharpenIndicator z₀ (normalizeIndicator2D hNx hNy Z a b)) i j ≤
      (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * hBound ^ (2 * p) := by
  refine smoothIndicator2D_le (fun a b ↦ ?_) i j
  have h0 := normalizeIndicator2D_nonneg hNx hNy (fun c d ↦ (hZ c d).1) a b
  refine (sharpenIndicator_le_sq hz₀ h0).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
    ((normalizeIndicator2D_le_self hNx hNy (hZ a b).1).trans (hZ a b).2) 2)
    (by positivity)).trans_eq ?_)
  rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]; ring
/-- General asymptotic scaling of `fullCellArtificialViscosity2D` (`section_ext.tex` L215–219). -/
theorem fullCellArtificialViscosity2D_scaling_bound {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {γ hx hy hBound z₀ C_Z vMax : ℝ} {p : ℕ} (hz₀ : 0 < z₀) (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (hh : Real.sqrt (hx ^ 2 + hy ^ 2) ≤ hBound)
    {WCell : Fin Nx → Fin Ny → Fin 4 → ℝ} {Z : Fin Nx → Fin Ny → ℝ}
    (hv : ∀ a b, eulerMaxCharSpeed2D γ (WCell a b) ≤ vMax)
    (hZ : ∀ a b, 0 ≤ Z a b ∧ Z a b ≤ C_Z * hBound ^ p) (i : Fin Nx) (j : Fin Ny) :
    fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * hBound ^ (2 * p + 1) := by
  rw [fullCellArtificialViscosity2D_apply]
  have hdl := (directionalMeshLength2D_le_hypot hx hy
    (velocityX2D (WCell i j)) (velocityY2D (WCell i j))).trans hh
  have hhB := (directionalMeshLength2D_nonneg hhx hhy _ _).trans hdl
  have hvn := eulerMaxCharSpeed2D_nonneg γ (WCell i j)
  refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hdl (hv i j) hvn hhB) (by norm_num))
    (smoothIndicator2D_scaling_bound hNx hNy hz₀ hhB hZ i j)
    (smoothIndicator2D_nonneg (fun _ _ ↦ sharpenIndicator_nonneg _ _) i j)
    (div_nonneg (mul_nonneg hhB (hvn.trans (hv i j))) (by norm_num))).trans_eq ?_
  rw [pow_succ hBound (2 * p)]; ring
/-- Smooth-flow `O(h⁶)` scaling of `smoothIndicator2D` when `0 ≤ Z ≤ C_Z hBound³`. -/
theorem smoothIndicator2D_smooth_flow_bound {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {z₀ hBound C_Z : ℝ} (hz₀ : 0 < z₀) (hh : 0 ≤ hBound) {Z : Fin Nx → Fin Ny → ℝ}
    (hZ : ∀ a b, 0 ≤ Z a b ∧ Z a b ≤ C_Z * hBound ^ 3) (i : Fin Nx) (j : Fin Ny) :
    smoothIndicator2D (fun a b ↦ sharpenIndicator z₀ (normalizeIndicator2D hNx hNy Z a b)) i j ≤
      (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * hBound ^ 6 := by
  simpa using smoothIndicator2D_scaling_bound hNx hNy hz₀ hh hZ i j
/-- Smooth-flow `O(h⁷)` viscosity bound (`section_ext.tex` L215). -/
theorem fullCellArtificialViscosity2D_smooth_flow_bound {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    {γ hx hy hBound z₀ C_Z vMax : ℝ} (hz₀ : 0 < z₀) (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (hh : Real.sqrt (hx ^ 2 + hy ^ 2) ≤ hBound)
    {WCell : Fin Nx → Fin Ny → Fin 4 → ℝ} {Z : Fin Nx → Fin Ny → ℝ}
    (hv : ∀ a b, eulerMaxCharSpeed2D γ (WCell a b) ≤ vMax)
    (hZ : ∀ a b, 0 ≤ Z a b ∧ Z a b ≤ C_Z * hBound ^ 3) (i : Fin Nx) (j : Fin Ny) :
    fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * hBound ^ 7 := by
  simpa using fullCellArtificialViscosity2D_scaling_bound hNx hNy hz₀ hhx hhy hh hv hZ i j

private lemma smoothMaxStep1D_local3 {N : ℕ} {Z : Fin N → ℝ} {k : Fin N} {c : ℝ}
    (hZ : ∀ m : Fin N, Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ 1 → Z m = c) :
    smoothMaxStep1D Z k = c := by
  have := k.isLt; rw [smoothMaxStep1D_def]; split_ifs
  · exact hZ k (by simp)
  · simp [hZ ⟨0, by omega⟩ (by dsimp; omega), hZ ⟨1, by omega⟩ (by dsimp; omega)]
  · simp [hZ ⟨N - 2, by omega⟩ (by dsimp; omega), hZ ⟨N - 1, by omega⟩ (by dsimp; omega)]
  · simp [hZ ⟨k.1 - 1, by omega⟩ (by dsimp; omega), hZ k (by simp),
      hZ ⟨k.1 + 1, by omega⟩ (by dsimp; omega)]
private lemma smoothAveStep1D_local3 {N : ℕ} {Z : Fin N → ℝ} {k : Fin N} {c : ℝ}
    (hZ : ∀ m : Fin N, Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ 1 → Z m = c) :
    smoothAveStep1D Z k = c := by
  have := k.isLt; rw [smoothAveStep1D_def]; split_ifs
  · exact hZ k (by simp)
  · rw [hZ ⟨0, by omega⟩ (by dsimp; omega), hZ ⟨1, by omega⟩ (by dsimp; omega)]; ring
  · rw [hZ ⟨N - 2, by omega⟩ (by dsimp; omega), hZ ⟨N - 1, by omega⟩ (by dsimp; omega)]; ring
  · rw [hZ ⟨k.1 - 1, by omega⟩ (by dsimp; omega), hZ k (by simp),
      hZ ⟨k.1 + 1, by omega⟩ (by dsimp; omega)]; ring
private lemma tensorStep2D_local9 {step : ∀ {N : ℕ}, (Fin N → ℝ) → Fin N → ℝ}
    (hloc : ∀ {N : ℕ} {Z : Fin N → ℝ} {k : Fin N} {c : ℝ},
      (∀ m : Fin N, Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ 1 → Z m = c) → step Z k = c)
    {Nx Ny : ℕ} {Z : Fin Nx → Fin Ny → ℝ} {a : Fin Nx} {b : Fin Ny} {c : ℝ}
    (hZ : ∀ (x : Fin Nx) (y : Fin Ny), Int.natAbs ((x : ℤ) - (a : ℤ)) ≤ 1 →
      Int.natAbs ((y : ℤ) - (b : ℤ)) ≤ 1 → Z x y = c) :
    step (fun y ↦ step (fun x ↦ Z x y) a) b = c := hloc fun y hy ↦ hloc fun x hx ↦ hZ x y hx hy
private lemma smoothMaxStep1D_eq_one_of_ball {N : ℕ} (j : Fin N) (r : ℕ) {Z : Fin N → ℝ}
    (hZ1 : ∀ k : Fin N, Z k ≤ 1)
    (hZ : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r → Z k = 1) :
    ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r + 1 → smoothMaxStep1D Z k = 1 := by
  intro k hk; have := j.isLt; have := k.isLt
  refine le_antisymm (smoothMaxStep1D_le hZ1 k) ?_; rw [smoothMaxStep1D_def]; split_ifs
  · rw [show k = j from Fin.ext (by omega), hZ j (by simp)]
  · exact le_max_iff.mpr <| if h : Int.natAbs ((0 : ℤ) - (j : ℤ)) ≤ r
      then Or.inl (hZ ⟨0, by omega⟩ h).ge else Or.inr (hZ ⟨1, by omega⟩ (by dsimp; omega)).ge
  · exact le_max_iff.mpr <| if h : Int.natAbs (((N - 1 : ℕ) : ℤ) - (j : ℤ)) ≤ r
      then Or.inr (hZ ⟨N - 1, by omega⟩ h).ge
      else Or.inl (hZ ⟨N - 2, by omega⟩ (by dsimp; omega)).ge
  · rw [le_max_iff, le_max_iff]
    exact if h : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r then Or.inr (Or.inl (hZ k h).ge)
      else if hkj : k.1 ≤ j.1 then Or.inr <| Or.inr (hZ ⟨k.1 + 1, by omega⟩ (by dsimp; omega)).ge
      else Or.inl (hZ ⟨k.1 - 1, by omega⟩ (by dsimp; omega)).ge
private lemma smoothMaxStep2D_eq_one_of_box {Nx Ny : ℕ} (i : Fin Nx) (j : Fin Ny) (r : ℕ)
    {Z : Fin Nx → Fin Ny → ℝ} (hZ1 : ∀ a b, Z a b ≤ 1)
    (hZ : ∀ (a : Fin Nx) (b : Fin Ny), Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ r →
      Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ r → Z a b = 1) :
    ∀ (a : Fin Nx) (b : Fin Ny), Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ r + 1 →
      Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ r + 1 → smoothMaxStep2D Z a b = 1 := fun a b ha hb ↦ by
  rw [smoothMaxStep2D_def]; refine smoothMaxStep1D_eq_one_of_ball j r
    (fun c ↦ smoothMaxStepX2D_le hZ1 a c) (fun c hc ↦ ?_) b hb
  rw [smoothMaxStepX2D_def]
  exact smoothMaxStep1D_eq_one_of_ball i r (fun d ↦ hZ1 d c) (fun d hd ↦ hZ d c hd hc) a ha

/-- Localized 2D shock-wave von Neumann–Richtmyer saturation (`eq:ext_ev_vh`). -/
theorem fullCellArtificialViscosity2D_eq_vonNeumannRichtmyer {Nx Ny : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) {γ hx hy z₀ : ℝ}
    (hz₀ : 0 < z₀) (_hz₀1 : z₀ ≤ 1) (_hhx : 0 ≤ hx) (_hhy : 0 ≤ hy)
    (WCell : Fin Nx → Fin Ny → Fin 4 → ℝ) {Z : Fin Nx → Fin Ny → ℝ} (i : Fin Nx) (j : Fin Ny)
    (hZ : ∀ a : Fin Nx, ∀ b : Fin Ny, Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ 1 →
      Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ 1 → z₀ ≤ normalizeIndicator2D hNx hNy Z a b) :
    fullCellArtificialViscosity2D hNx hNy γ hx hy z₀ WCell Z i j =
      directionalMeshLength2D hx hy (velocityX2D (WCell i j)) (velocityY2D (WCell i j)) *
        eulerMaxCharSpeed2D γ (WCell i j) / 4 := by
  rw [fullCellArtificialViscosity2D_apply, smoothIndicator2D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hm₂ := smoothMaxStep2D_eq_one_of_box i j 2 (fun a b ↦ smoothMaxStep2D_le
    (fun c d ↦ sharpenIndicator_le_one z₀ (normalizeIndicator2D hNx hNy Z c d)) a b) <|
    smoothMaxStep2D_eq_one_of_box i j 1 (fun _ _ ↦ sharpenIndicator_le_one _ _)
      (fun a b ha hb ↦ sharpenIndicator_eq_one_of_le hz₀ (hZ a b ha hb))
  have ha_box : ∀ {r : ℕ} {W : Fin Nx → Fin Ny → ℝ}, (∀ (a : Fin Nx) (b : Fin Ny),
      Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ r + 1 → Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ r + 1 →
        W a b = 1) → ∀ (a : Fin Nx) (b : Fin Ny), Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ r →
      Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ r → smoothAveStep2D W a b = 1 := fun hW a b ha hb ↦ by
    rw [smoothAveStep2D_def]; simp_rw [smoothAveStepX2D_def]
    exact tensorStep2D_local9 (fun h ↦ smoothAveStep1D_local3 h) fun x y hx hy ↦
      hW x y (by omega) (by omega)
  rw [(ha_box (ha_box (ha_box hm₂))) i j (by simp) (by simp), mul_one]

/-- Non-vacuity witness for localized 2D vNR saturation on a `15 × 15` grid (`eq:ext_ev_vh`). -/
theorem fullCellArtificialViscosity2D_vonNeumannRichtmyer_localized_nonvacuous
    (γ hx hy : ℝ) (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (WCell : Fin 15 → Fin 15 → Fin 4 → ℝ) :
    let i : Fin 15 := ⟨7, by decide⟩; let j : Fin 15 := ⟨7, by decide⟩; let z₀ : ℝ := 1 / 25
    let Z : Fin 15 → Fin 15 → ℝ := fun a b ↦
      if Int.natAbs ((a : ℤ) - 7) ≤ 1 ∧ Int.natAbs ((b : ℤ) - 7) ≤ 1 then 1 else 0
    (0 < z₀ ∧ z₀ ≤ 1) ∧
      (∀ a : Fin 15, ∀ b : Fin 15, Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ 1 →
        Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ 1 →
        z₀ ≤ normalizeIndicator2D (by decide : 0 < 15) (by decide : 0 < 15) Z a b) ∧
      fullCellArtificialViscosity2D (by decide : 0 < 15) (by decide : 0 < 15)
        γ hx hy z₀ WCell Z i j =
        directionalMeshLength2D hx hy (velocityX2D (WCell i j)) (velocityY2D (WCell i j)) *
          eulerMaxCharSpeed2D γ (WCell i j) / 4 ∧
      fullCellArtificialViscosity2D (by decide : 0 < 15) (by decide : 0 < 15)
        γ hx hy z₀ WCell Z ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      fullCellArtificialViscosity2D (by decide : 0 < 15) (by decide : 0 < 15)
        γ hx hy z₀ WCell Z ⟨14, by decide⟩ ⟨14, by decide⟩ = 0 := by
  intro i j z₀ Z
  have hN15 : 0 < 15 := by decide
  have ⟨hz₀_pos, hz₀_le⟩ : 0 < z₀ ∧ z₀ ≤ 1 := by dsimp [z₀]; norm_num
  have hmax : max 1 (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 15 × Fin 15 ↦ Z p.1 p.2) =
      1 := le_antisymm (max_le le_rfl (Finset.sup'_le _ _ fun p _ ↦ by
        dsimp [Z]; split_ifs <;> norm_num)) (le_max_left _ _)
  have hnorm : ∀ a b : Fin 15, normalizeIndicator2D hN15 hN15 Z a b = Z a b :=
    fun a b ↦ by rw [normalizeIndicator2D_def, hmax, div_one]
  have hcore : ∀ a b : Fin 15, Int.natAbs ((a : ℤ) - (i : ℤ)) ≤ 1 →
      Int.natAbs ((b : ℤ) - (j : ℤ)) ≤ 1 → z₀ ≤ normalizeIndicator2D hN15 hN15 Z a b :=
    fun a b ha hb ↦ by rw [hnorm a b, show Z a b = 1 from ite_eq_left_iff.mpr fun h ↦
      absurd ⟨by simpa [i] using ha, by simpa [j] using hb⟩ h]; exact hz₀_le
  have hs₀_out : ∀ a b : Fin 15, 2 ≤ Int.natAbs ((a : ℤ) - 7) ∨ 2 ≤ Int.natAbs ((b : ℤ) - 7) →
      sharpenIndicator z₀ (normalizeIndicator2D hN15 hN15 Z a b) = 0 := fun a b hab ↦ by
    rw [hnorm a b, show Z a b = 0 from ite_eq_right_iff.mpr fun h ↦ by omega,
      sharpenIndicator_zero]
  have step_out : ∀ (step : ∀ {N : ℕ}, (Fin N → ℝ) → Fin N → ℝ),
      (∀ {N : ℕ} {W : Fin N → ℝ} {k : Fin N} {c : ℝ},
        (∀ m : Fin N, Int.natAbs ((m : ℤ) - (k : ℤ)) ≤ 1 → W m = c) → step W k = c) →
      ∀ (r : ℕ) {W : Fin 15 → Fin 15 → ℝ}, (∀ a b : Fin 15,
        r ≤ Int.natAbs ((a : ℤ) - 7) ∨ r ≤ Int.natAbs ((b : ℤ) - 7) → W a b = 0) →
      ∀ a b : Fin 15, r + 1 ≤ Int.natAbs ((a : ℤ) - 7) ∨ r + 1 ≤ Int.natAbs ((b : ℤ) - 7) →
        step (fun y ↦ step (fun x ↦ W x y) a) b = 0 := fun step hloc _ _ hW a b hab ↦
    tensorStep2D_local9 hloc fun x y hx hy ↦
      hW x y (by rcases hab with ha | hb <;> [left; right] <;> omega)
  have hm_out := step_out smoothMaxStep1D (fun h ↦ smoothMaxStep1D_local3 h)
  have ha_out := step_out smoothAveStep1D (fun h ↦ smoothAveStep1D_local3 h)
  have hzero : ∀ a b : Fin 15, 7 ≤ Int.natAbs ((a : ℤ) - 7) ∨ 7 ≤ Int.natAbs ((b : ℤ) - 7) →
      fullCellArtificialViscosity2D hN15 hN15 γ hx hy z₀ WCell Z a b = 0 := fun a b hab ↦ by
    rw [fullCellArtificialViscosity2D_apply, smoothIndicator2D_def]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      smoothAveStep2D_def, smoothAveStepX2D_def, smoothMaxStep2D_def, smoothMaxStepX2D_def]
    rw [ha_out 6 (ha_out 5 (ha_out 4 (hm_out 3 (hm_out 2 hs₀_out)))) a b hab, mul_zero]
  exact ⟨⟨hz₀_pos, hz₀_le⟩, hcore, fullCellArtificialViscosity2D_eq_vonNeumannRichtmyer
    (γ := γ) hN15 hN15 hz₀_pos hz₀_le hhx hhy WCell i j hcore,
    hzero ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide),
    hzero ⟨14, by decide⟩ ⟨14, by decide⟩ (by decide)⟩

end Papers.arxiv_2308_10357
