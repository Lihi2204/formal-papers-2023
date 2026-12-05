module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2309_17030.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bounded Rectangle Domain and Matrix Form of the Numerical Scheme (Appendix A)

Formalizes Appendix A (`Magal-article.tex:1795-1845`) and the matrix/grid numerical scheme
(`Magal-article.tex:1848-1931`) of Pierre Magal's return-to-home model (`arXiv:2309.17030`):

1. Rectangle domain `rectDomain a₁ b₁ a₂ b₂ = (a₁, b₁) × (a₂, b₂)`.
2. Normalization constant `rectHomeNormConst` (`G(y)`), normalized kernel `rectHomeKernel`
   (`ρ(x, y)`), Appendix A Remark (`∫_{Ω} ρ(x, y) dx = 1`), and `rectHomeKernelLp : L¹(Ω)`.
3. Grid renumbering `gridEquiv : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂)`, 1D Neumann matrix
   `neumann1DMatrix` (`(A.4)`), 2D block-tridiagonal Neumann matrix `neumann2DMatrix` (`(A.3)`),
   and column-sum zero / discrete mass conservation.
4. Semi-implicit step `semiImplicitStep` (`(A.9)`) conserving discrete mass when `Δx₁ Δx₂ ∑ R = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

/-! ### Section 1: Rectangle domain `Ω = (a₁, b₁) × (a₂, b₂)` -/

/-- Open rectangle spatial domain `Ω = (a₁, b₁) × (a₂, b₂)` in `ℝ²` (`Magal-article.tex:1799`). -/
def rectDomain (a₁ b₁ a₂ b₂ : ℝ) : Set R2 :=
  {x : R2 | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂}

theorem rectDomain_def (a₁ b₁ a₂ b₂ : ℝ) :
    rectDomain a₁ b₁ a₂ b₂ = {x : R2 | a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂} :=
  (rfl)

@[simp]
theorem mem_rectDomain_iff {a₁ b₁ a₂ b₂ : ℝ} {x : R2} :
    x ∈ rectDomain a₁ b₁ a₂ b₂ ↔ a₁ < x 0 ∧ x 0 < b₁ ∧ a₂ < x 1 ∧ x 1 < b₂ :=
  Iff.rfl

theorem isOpen_rectDomain (a₁ b₁ a₂ b₂ : ℝ) : IsOpen (rectDomain a₁ b₁ a₂ b₂) := by
  have heq : rectDomain a₁ b₁ a₂ b₂ =
      ((fun x : R2 ↦ x 0) ⁻¹' Ioo a₁ b₁) ∩ ((fun x : R2 ↦ x 1) ⁻¹' Ioo a₂ b₂) := by
    ext x; simp only [mem_rectDomain_iff, mem_inter_iff, mem_preimage, mem_Ioo]; tauto
  rw [heq]
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

theorem measurableSet_rectDomain (a₁ b₁ a₂ b₂ : ℝ) : MeasurableSet (rectDomain a₁ b₁ a₂ b₂) :=
  (isOpen_rectDomain a₁ b₁ a₂ b₂).measurableSet

theorem nonempty_rectDomain {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    (rectDomain a₁ b₁ a₂ b₂).Nonempty := by
  refine ⟨WithLp.toLp 2 ![(a₁ + b₁) / 2, (a₂ + b₂) / 2], ?_⟩
  simp only [mem_rectDomain_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem volume_rectDomain_pos {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    0 < volume (rectDomain a₁ b₁ a₂ b₂) :=
  (isOpen_rectDomain a₁ b₁ a₂ b₂).measure_pos volume (nonempty_rectDomain h₁ h₂)

theorem isBounded_rectDomain (a₁ b₁ a₂ b₂ : ℝ) : Bornology.IsBounded (rectDomain a₁ b₁ a₂ b₂) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : R2)]
  refine ⟨max |a₁| |b₁| + max |a₂| |b₂|, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcb : ∀ {a b t : ℝ}, a < t → t < b → t ^ 2 ≤ (max |a| |b|) ^ 2 := fun ha hb ↦
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
      exact abs_le.mpr ⟨(neg_le_of_neg_le ((neg_le_abs _).trans (le_max_left _ _))).trans ha.le,
        hb.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hm0 : 0 ≤ max |a₁| |b₁| := le_max_of_le_left (abs_nonneg _)
  have hm1 : 0 ≤ max |a₂| |b₂| := le_max_of_le_left (abs_nonneg _)
  have h0 := hcb (mem_rectDomain_iff.mp hx).1 (mem_rectDomain_iff.mp hx).2.1
  have h1 := hcb (mem_rectDomain_iff.mp hx).2.2.1 (mem_rectDomain_iff.mp hx).2.2.2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  nlinarith

/-! ### Section 2: Normalization constant `G(y)` and normalized home kernel `ρ(x, y)` -/

/-- Normalization constant `G(y) = ∫_{Ω} g(x - y) dx` (`Magal-article.tex:1832`). -/
def rectHomeNormConst (σ a₁ b₁ a₂ b₂ : ℝ) (y : R2) : ℝ :=
  ∫ x in rectDomain a₁ b₁ a₂ b₂, homeGaussian σ (x - y)

theorem rectHomeNormConst_def (σ a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    rectHomeNormConst σ a₁ b₁ a₂ b₂ y =
      ∫ x in rectDomain a₁ b₁ a₂ b₂, homeGaussian σ (x - y) :=
  (rfl)

theorem integrableOn_homeGaussian_sub_rectDomain {σ : ℝ} (hσ : 0 < σ)
    (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    IntegrableOn (fun x ↦ homeGaussian σ (x - y)) (rectDomain a₁ b₁ a₂ b₂) :=
  ((integrable_homeGaussian hσ).comp_sub_right y).integrableOn

theorem rectHomeNormConst_nonneg {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    0 ≤ rectHomeNormConst σ a₁ b₁ a₂ b₂ y :=
  setIntegral_nonneg (measurableSet_rectDomain a₁ b₁ a₂ b₂) fun x _ ↦
    homeGaussian_nonneg hσ (x - y)

theorem rectHomeNormConst_pos {σ : ℝ} (hσ : 0 < σ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (y : R2) :
    0 < rectHomeNormConst σ a₁ b₁ a₂ b₂ y := by
  rw [rectHomeNormConst_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ homeGaussian_nonneg hσ (x - y))
    (integrableOn_homeGaussian_sub_rectDomain hσ a₁ b₁ a₂ b₂ y)]
  have hsupp : Function.support (fun x ↦ homeGaussian σ (x - y)) = univ := by
    ext x; simp [(homeGaussian_pos hσ (x - y)).ne']
  rw [hsupp, univ_inter]
  exact volume_rectDomain_pos h₁ h₂

theorem rectHomeNormConst_le_one {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    rectHomeNormConst σ a₁ b₁ a₂ b₂ y ≤ 1 := by
  rw [rectHomeNormConst_def]
  calc ∫ x in rectDomain a₁ b₁ a₂ b₂, homeGaussian σ (x - y)
      ≤ ∫ x : R2, homeGaussian σ (x - y) :=
        setIntegral_le_integral ((integrable_homeGaussian hσ).comp_sub_right y)
          (ae_of_all _ fun x ↦ homeGaussian_nonneg hσ (x - y))
    _ = 1 := integral_homeGaussian_sub hσ y

theorem continuous_rectHomeNormConst {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) :
    Continuous (rectHomeNormConst σ a₁ b₁ a₂ b₂) := by
  have hfin : volume (rectDomain a₁ b₁ a₂ b₂) < ⊤ :=
    (isBounded_rectDomain a₁ b₁ a₂ b₂).measure_lt_top
  refine continuous_of_dominated (μ := volume.restrict (rectDomain a₁ b₁ a₂ b₂))
    (F := fun y x ↦ homeGaussian σ (x - y)) (bound := fun _ ↦ (2 * Real.pi * σ ^ 2)⁻¹)
    (fun y ↦ ((contDiff_homeGaussian σ (k := 0)).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (homeGaussian_nonneg hσ (x - y)), homeGaussian_def]
      have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
        0 ≤ ((x - y) 0 ^ 2 + (x - y) 1 ^ 2) / (2 * σ ^ 2)))
      have hpre : 0 ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hpre)
    (integrableOn_const hfin.ne)
    (ae_of_all _ fun x ↦
      (contDiff_homeGaussian σ (k := 0)).continuous.comp (continuous_const.sub continuous_id))

/-- Normalized home density `ρ(x, y) = g(x - y) / G(y)` (`Magal-article.tex:1828`). -/
def rectHomeKernel (σ a₁ b₁ a₂ b₂ : ℝ) (x y : R2) : ℝ :=
  homeGaussian σ (x - y) / rectHomeNormConst σ a₁ b₁ a₂ b₂ y

theorem rectHomeKernel_def (σ a₁ b₁ a₂ b₂ : ℝ) (x y : R2) :
    rectHomeKernel σ a₁ b₁ a₂ b₂ x y =
      homeGaussian σ (x - y) / rectHomeNormConst σ a₁ b₁ a₂ b₂ y :=
  (rfl)

theorem rectHomeKernel_nonneg {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (x y : R2) :
    0 ≤ rectHomeKernel σ a₁ b₁ a₂ b₂ x y :=
  div_nonneg (homeGaussian_nonneg hσ (x - y)) (rectHomeNormConst_nonneg hσ a₁ b₁ a₂ b₂ y)

theorem rectHomeKernel_pos {σ : ℝ} (hσ : 0 < σ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (x y : R2) :
    0 < rectHomeKernel σ a₁ b₁ a₂ b₂ x y :=
  div_pos (homeGaussian_pos hσ (x - y)) (rectHomeNormConst_pos hσ h₁ h₂ y)

theorem integrableOn_rectHomeKernel {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    IntegrableOn (fun x ↦ rectHomeKernel σ a₁ b₁ a₂ b₂ x y) (rectDomain a₁ b₁ a₂ b₂) := by
  simp_rw [rectHomeKernel_def, div_eq_mul_inv]
  exact (integrableOn_homeGaussian_sub_rectDomain hσ a₁ b₁ a₂ b₂ y).mul_const _

/-- Appendix A Remark (`Magal-article.tex:1834-1838`): `∫_{Ω} ρ(x, y) dx = 1`. -/
theorem integral_rectHomeKernel_eq_one {σ : ℝ} (hσ : 0 < σ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (y : R2) :
    ∫ x in rectDomain a₁ b₁ a₂ b₂, rectHomeKernel σ a₁ b₁ a₂ b₂ x y = 1 := by
  simp_rw [rectHomeKernel_def, div_eq_mul_inv]
  rw [integral_mul_const, ← rectHomeNormConst_def, ← div_eq_mul_inv]
  exact div_self (rectHomeNormConst_pos hσ h₁ h₂ y).ne'

/-- Normalized home kernel `x ↦ ρ(x, y)` packaged as an element of `L¹(Ω)`. -/
def rectHomeKernelLp (σ : ℝ) (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    Lp ℝ 1 (volume.restrict (rectDomain a₁ b₁ a₂ b₂)) :=
  (memLp_one_iff_integrable.mpr (integrableOn_rectHomeKernel hσ a₁ b₁ a₂ b₂ y)).toLp
    (fun x ↦ rectHomeKernel σ a₁ b₁ a₂ b₂ x y)

theorem rectHomeKernelLp_ae_eq {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    (rectHomeKernelLp σ hσ a₁ b₁ a₂ b₂ y : R2 → ℝ) =ᵐ[volume.restrict (rectDomain a₁ b₁ a₂ b₂)]
      fun x ↦ rectHomeKernel σ a₁ b₁ a₂ b₂ x y :=
  MemLp.coeFn_toLp _

theorem rectHomeKernelLp_nonneg {σ : ℝ} (hσ : 0 < σ) (a₁ b₁ a₂ b₂ : ℝ) (y : R2) :
    0 ≤ rectHomeKernelLp σ hσ a₁ b₁ a₂ b₂ y := by
  rw [← Lp.coeFn_nonneg]
  exact (rectHomeKernelLp_ae_eq hσ a₁ b₁ a₂ b₂ y).mono fun x hx ↦ by
    rw [Pi.zero_apply, hx]; exact rectHomeKernel_nonneg hσ a₁ b₁ a₂ b₂ x y

theorem integral_rectHomeKernelLp {σ : ℝ} (hσ : 0 < σ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (y : R2) :
    ∫ x in rectDomain a₁ b₁ a₂ b₂, (rectHomeKernelLp σ hσ a₁ b₁ a₂ b₂ y) x = 1 :=
  (integral_congr_ae (rectHomeKernelLp_ae_eq hσ a₁ b₁ a₂ b₂ y)).trans
    (integral_rectHomeKernel_eq_one hσ h₁ h₂ y)

@[simp]
theorem norm_rectHomeKernelLp {σ : ℝ} (hσ : 0 < σ) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (y : R2) :
    ‖rectHomeKernelLp σ hσ a₁ b₁ a₂ b₂ y‖ = 1 := by
  let f := rectHomeKernelLp σ hσ a₁ b₁ a₂ b₂ y
  have hnorm : ‖f‖ = ∫ x in rectDomain a₁ b₁ a₂ b₂, ‖f x‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.memLp f).aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm (Lp.memLp f).aestronglyMeasurable]
  rw [hnorm]
  have hnn := (Lp.coeFn_nonneg f).mpr (rectHomeKernelLp_nonneg hσ a₁ b₁ a₂ b₂ y)
  exact (integral_congr_ae (hnn.mono fun x hx ↦ Real.norm_of_nonneg hx)).trans
    (integral_rectHomeKernelLp hσ h₁ h₂ y)

/-! ### Section 3: Discrete grid renumbering and Neumann matrices `(A.3)`–`(A.4)` -/

/-- Grid-point renumbering `(i, j) ↦ j * n₁ + i` (`Magal-article.tex:1854`, 0-indexed version of
`m₁ = (j - 1) n₁ + i`). -/
def gridEquiv (n₁ n₂ : ℕ) : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂) :=
  (Equiv.prodComm (Fin n₁) (Fin n₂)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁)))

@[simp]
theorem gridEquiv_val (n₁ n₂ : ℕ) (i : Fin n₁) (j : Fin n₂) :
    (gridEquiv n₁ n₂ (i, j) : ℕ) = j.val * n₁ + i.val := by
  simp [gridEquiv, Nat.mul_comm, Nat.add_comm]

@[simp]
theorem gridEquiv_symm_fst_val {n₁ n₂ : ℕ} (m : Fin (n₁ * n₂)) :
    (((gridEquiv n₁ n₂).symm m).1 : ℕ) = m.val % n₁ := by
  simp [gridEquiv]

@[simp]
theorem gridEquiv_symm_snd_val {n₁ n₂ : ℕ} (m : Fin (n₁ * n₂)) :
    (((gridEquiv n₁ n₂).symm m).2 : ℕ) = m.val / n₁ := by
  simp [gridEquiv]

/-- One-dimensional discrete Neumann matrix `B ∈ M_n(ℝ)` (`(A.4)`, `Magal-article.tex:1889-1897`),
extending naturally to `n = 0, 1` so all column sums equal `0`. -/
def neumann1DMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -((if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then 1 else 0))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

theorem neumann1DMatrix_apply (n : ℕ) (i j : Fin n) :
    neumann1DMatrix n i j =
      if i = j then -((if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then 1 else 0))
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 :=
  (rfl)

theorem neumann1DMatrix_transpose (n : ℕ) : (neumann1DMatrix n)ᵀ = neumann1DMatrix n := by
  ext i j; simp only [Matrix.transpose_apply, neumann1DMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

theorem neumann1DMatrix_offDiag_nonneg (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    0 ≤ neumann1DMatrix n i j := by
  rw [neumann1DMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
  split_ifs <;> norm_num

theorem neumann1DMatrix_diag_boundary {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (hi : i.val = 0 ∨ i.val = n - 1) : neumann1DMatrix n i i = -1 := by
  rcases hi with h | h <;> simp [neumann1DMatrix_apply, h, show ¬(n - 1 + 1 < n) by omega,
    show 0 < n - 1 by omega, show 1 < n by omega]

theorem neumann1DMatrix_diag_interior {n : ℕ} (i : Fin n) (h₀ : 0 < i.val) (h₁ : i.val + 1 < n) :
    neumann1DMatrix n i i = -2 := by
  simp [neumann1DMatrix_apply, h₀, h₁]; norm_num

theorem sum_neumann1DMatrix_col (n : ℕ) (j : Fin n) :
    ∑ i : Fin n, neumann1DMatrix n i j = 0 := by
  have hsplit : ∀ i : Fin n, neumann1DMatrix n i j =
      (if i.val + 1 = j.val then (1 : ℝ) else 0) + (if j.val + 1 = i.val then 1 else 0) -
        (if i = j then (if i.val + 1 < n then (1 : ℝ) else 0) + (if 0 < i.val then 1 else 0)
          else 0) := fun i ↦ by
    rw [neumann1DMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), sub_zero]
      by_cases h1 : i.val + 1 = j.val
      · simp [h1, show j.val + 1 ≠ i.val by omega]
      · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, if i.val + 1 = j.val then (1 : ℝ) else 0) =
      if 0 < j.val then 1 else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single_of_mem ⟨j.val - 1, by omega⟩ (Finset.mem_univ _)]
      · simp [show (j.val - 1) + 1 = j.val by omega]
      · intro i _ hi; simp [show i.val + 1 ≠ j.val from fun h ↦ hi (Fin.ext (by simp; omega))]
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val + 1 ≠ j.val by omega]
  have hs2 : (∑ i : Fin n, if j.val + 1 = i.val then (1 : ℝ) else 0) =
      if j.val + 1 < n then 1 else 0 := by
    split_ifs with hj
    · rw [Finset.sum_eq_single_of_mem ⟨j.val + 1, hj⟩ (Finset.mem_univ _)] <;>
        simp [Fin.ext_iff, eq_comm]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        simp [show j.val + 1 ≠ i.val from fun h ↦ hj (h ▸ i.isLt)]
  rw [hs1, hs2, Finset.sum_ite_eq' Finset.univ j _]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

theorem sum_neumann1DMatrix_row (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, neumann1DMatrix n i j = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (sum_neumann1DMatrix_col n i)
  rw [← Matrix.transpose_apply (neumann1DMatrix n) j i, neumann1DMatrix_transpose]

/-- Two-dimensional block-tridiagonal Neumann Laplacian matrix `A` (`(A.3)`,
`Magal-article.tex:1876-1886`), formalizing `(A.3)` rather than the `2I/Δx₂²` typo in `(A.5)`. -/
def neumann2DMatrix (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ :=
  Matrix.of fun p q ↦
    let (i, j) := (gridEquiv n₁ n₂).symm p
    let (k, l) := (gridEquiv n₁ n₂).symm q
    (if j = l then neumann1DMatrix n₁ i k / dx₁ ^ 2 else 0) +
      (if i = k then neumann1DMatrix n₂ j l / dx₂ ^ 2 else 0)

theorem neumann2DMatrix_apply (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (p q : Fin (n₁ * n₂)) :
    neumann2DMatrix n₁ n₂ dx₁ dx₂ p q =
      (if ((gridEquiv n₁ n₂).symm p).2 = ((gridEquiv n₁ n₂).symm q).2 then
        neumann1DMatrix n₁ ((gridEquiv n₁ n₂).symm p).1 ((gridEquiv n₁ n₂).symm q).1 / dx₁ ^ 2
      else 0) +
      (if ((gridEquiv n₁ n₂).symm p).1 = ((gridEquiv n₁ n₂).symm q).1 then
        neumann1DMatrix n₂ ((gridEquiv n₁ n₂).symm p).2 ((gridEquiv n₁ n₂).symm q).2 / dx₂ ^ 2
      else 0) :=
  (rfl)

theorem neumann2DMatrix_gridEquiv (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (i k : Fin n₁) (j l : Fin n₂) :
    neumann2DMatrix n₁ n₂ dx₁ dx₂ (gridEquiv n₁ n₂ (i, j)) (gridEquiv n₁ n₂ (k, l)) =
      (if j = l then neumann1DMatrix n₁ i k / dx₁ ^ 2 else 0) +
        (if i = k then neumann1DMatrix n₂ j l / dx₂ ^ 2 else 0) := by
  simp [neumann2DMatrix_apply]

theorem neumann2DMatrix_block_subdiag_last (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 2 ≤ n₂) (dx₁ dx₂ : ℝ)
    (i k : Fin n₁) :
    neumann2DMatrix n₁ n₂ dx₁ dx₂
        (gridEquiv n₁ n₂ (i, ⟨n₂ - 1, by omega⟩)) (gridEquiv n₁ n₂ (k, ⟨n₂ - 2, by omega⟩)) =
      (if i = k then (1 : ℝ) else 0) / dx₂ ^ 2 := by
  have hne : (⟨n₂ - 1, by omega⟩ : Fin n₂) ≠ ⟨n₂ - 2, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [neumann2DMatrix_gridEquiv, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add]
  have hB : neumann1DMatrix n₂ ⟨n₂ - 1, by omega⟩ ⟨n₂ - 2, by omega⟩ = 1 := by
    simp [neumann1DMatrix_apply, hne, show (n₂ - 2) + 1 = n₂ - 1 by omega]
  rw [hB]; split_ifs <;> ring

theorem neumann2DMatrix_transpose (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) :
    (neumann2DMatrix n₁ n₂ dx₁ dx₂)ᵀ = neumann2DMatrix n₁ n₂ dx₁ dx₂ := by
  ext p q; simp only [Matrix.transpose_apply, neumann2DMatrix_apply]
  have hs1 : ∀ i k : Fin n₁, neumann1DMatrix n₁ k i = neumann1DMatrix n₁ i k := fun i k ↦ by
    rw [← Matrix.transpose_apply (neumann1DMatrix n₁) i k, neumann1DMatrix_transpose]
  have hs2 : ∀ j l : Fin n₂, neumann1DMatrix n₂ l j = neumann1DMatrix n₂ j l := fun j l ↦ by
    rw [← Matrix.transpose_apply (neumann1DMatrix n₂) j l, neumann1DMatrix_transpose]
  simp only [eq_comm, hs1, hs2]

theorem neumann2DMatrix_offDiag_nonneg (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ)
    {p q : Fin (n₁ * n₂)} (hpq : p ≠ q) :
    0 ≤ neumann2DMatrix n₁ n₂ dx₁ dx₂ p q := by
  rw [neumann2DMatrix_apply]
  have hne : (gridEquiv n₁ n₂).symm p ≠ (gridEquiv n₁ n₂).symm q :=
    fun h ↦ hpq ((gridEquiv n₁ n₂).symm.injective h)
  refine add_nonneg ?_ ?_
  · split_ifs with hj
    · exact div_nonneg (neumann1DMatrix_offDiag_nonneg n₁ fun hi ↦ hne (Prod.ext hi hj))
        (sq_nonneg dx₁)
    · exact le_rfl
  · split_ifs with hi
    · exact div_nonneg (neumann1DMatrix_offDiag_nonneg n₂ fun hj ↦ hne (Prod.ext hi hj))
        (sq_nonneg dx₂)
    · exact le_rfl

theorem sum_neumann2DMatrix_col (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (q : Fin (n₁ * n₂)) :
    ∑ p : Fin (n₁ * n₂), neumann2DMatrix n₁ n₂ dx₁ dx₂ p q = 0 := by
  obtain ⟨⟨k, l⟩, rfl⟩ := (gridEquiv n₁ n₂).surjective q
  rw [← Equiv.sum_comp (gridEquiv n₁ n₂), Fintype.sum_prod_type]
  simp_rw [neumann2DMatrix_gridEquiv, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if j = l then neumann1DMatrix n₁ i k / dx₁ ^ 2 else 0) = 0 := by
    simp [← Finset.sum_div, sum_neumann1DMatrix_col]
  have h2 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if i = k then neumann1DMatrix n₂ j l / dx₂ ^ 2 else 0) = 0 := by
    rw [Finset.sum_comm]; simp [← Finset.sum_div, sum_neumann1DMatrix_col]
  rw [h1, h2, add_zero]

/-- Literal matrix expression `(A.5)` (`Magal-article.tex:1900-1908`), agreeing with `(A.3)`
(`neumann2DMatrix`) everywhere except for the `2 I / Δx₂²` coefficient in the `(n₂, n₂ - 1)`
off-diagonal block (`Magal-article.tex:1907`). -/
def neumann2DMatrixA5 (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ :=
  Matrix.of fun p q ↦
    let (i, j) := (gridEquiv n₁ n₂).symm p
    let (k, l) := (gridEquiv n₁ n₂).symm q
    if j.val = n₂ - 1 ∧ l.val + 1 = j.val ∧ i = k then
      neumann2DMatrix n₁ n₂ dx₁ dx₂ p q + 1 / dx₂ ^ 2
    else
      neumann2DMatrix n₁ n₂ dx₁ dx₂ p q

theorem neumann2DMatrixA5_apply (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (p q : Fin (n₁ * n₂)) :
    neumann2DMatrixA5 n₁ n₂ dx₁ dx₂ p q =
      if ((gridEquiv n₁ n₂).symm p).2.val = n₂ - 1 ∧
          ((gridEquiv n₁ n₂).symm q).2.val + 1 = ((gridEquiv n₁ n₂).symm p).2.val ∧
          ((gridEquiv n₁ n₂).symm p).1 = ((gridEquiv n₁ n₂).symm q).1 then
        neumann2DMatrix n₁ n₂ dx₁ dx₂ p q + 1 / dx₂ ^ 2
      else
        neumann2DMatrix n₁ n₂ dx₁ dx₂ p q :=
  (rfl)

theorem neumann2DMatrixA5_block_subdiag_last (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 2 ≤ n₂) (dx₁ dx₂ : ℝ)
    (i k : Fin n₁) :
    neumann2DMatrixA5 n₁ n₂ dx₁ dx₂
        (gridEquiv n₁ n₂ (i, ⟨n₂ - 1, by omega⟩)) (gridEquiv n₁ n₂ (k, ⟨n₂ - 2, by omega⟩)) =
      (if i = k then (2 : ℝ) else 0) / dx₂ ^ 2 := by
  by_cases hik : i = k
  · subst hik
    simp [neumann2DMatrixA5_apply, neumann2DMatrix_block_subdiag_last n₁ hn₂ dx₁ dx₂ i i,
      show (n₂ - 2) + 1 = n₂ - 1 by omega]
    ring
  · simp [neumann2DMatrixA5_apply, neumann2DMatrix_block_subdiag_last n₁ hn₂ dx₁ dx₂ i k, hik]

/-- When `n₁ ≥ 1`, `n₂ ≥ 2`, and `Δx₂ ≠ 0`, the `(n₂, n₂ - 1)` off-diagonal block `2 I / Δx₂²`
in `(A.5)` (`Magal-article.tex:1907`) differs from `(A.3)` (`neumann2DMatrix`) and breaks zero
column sums (giving column sum `1 / Δx₂² ≠ 0` on block column `n₂ - 2`). -/
theorem neumann2DMatrixA5_ne_and_breaks_col_sum {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (dx₁ : ℝ) {dx₂ : ℝ} (hdx₂ : dx₂ ≠ 0) :
    neumann2DMatrixA5 n₁ n₂ dx₁ dx₂ ≠ neumann2DMatrix n₁ n₂ dx₁ dx₂ ∧
      ∃ q : Fin (n₁ * n₂), ∑ p : Fin (n₁ * n₂), neumann2DMatrixA5 n₁ n₂ dx₁ dx₂ p q ≠ 0 := by
  let i₀ : Fin n₁ := ⟨0, hn₁⟩
  let q₀ := gridEquiv n₁ n₂ (i₀, ⟨n₂ - 2, by omega⟩)
  let p₀ := gridEquiv n₁ n₂ (i₀, ⟨n₂ - 1, by omega⟩)
  have hpos : (1 : ℝ) / dx₂ ^ 2 ≠ 0 := div_ne_zero one_ne_zero (pow_ne_zero 2 hdx₂)
  constructor
  · intro heq
    have hpt := congrArg (fun M : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ ↦ M p₀ q₀) heq
    simp only [p₀, q₀, neumann2DMatrixA5_block_subdiag_last n₁ hn₂ dx₁ dx₂ i₀ i₀,
      neumann2DMatrix_block_subdiag_last n₁ hn₂ dx₁ dx₂ i₀ i₀, ↓reduceIte] at hpt
    exact hpos (by linear_combination hpt)
  · refine ⟨q₀, ?_⟩
    have hsplit : ∀ p : Fin (n₁ * n₂), neumann2DMatrixA5 n₁ n₂ dx₁ dx₂ p q₀ =
        neumann2DMatrix n₁ n₂ dx₁ dx₂ p q₀ + (if p = p₀ then 1 / dx₂ ^ 2 else 0) := fun p ↦ by
      rw [neumann2DMatrixA5_apply]
      by_cases hp : p = p₀
      · subst hp
        simp [p₀, q₀, show (n₂ - 2) + 1 = n₂ - 1 by omega]
      · have hnot : ¬(((gridEquiv n₁ n₂).symm p).2.val = n₂ - 1 ∧
            ((gridEquiv n₁ n₂).symm q₀).2.val + 1 = ((gridEquiv n₁ n₂).symm p).2.val ∧
            ((gridEquiv n₁ n₂).symm p).1 = ((gridEquiv n₁ n₂).symm q₀).1) := by
          rintro ⟨hj, _, hi⟩
          apply hp
          apply (gridEquiv n₁ n₂).symm.injective
          simp only [p₀, q₀, Equiv.symm_apply_apply] at hi ⊢
          exact Prod.ext hi (Fin.ext hj)
        simp only [hnot, hp, ↓reduceIte, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [sum_neumann2DMatrix_col, zero_add, Finset.sum_ite_eq' Finset.univ p₀]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact hpos

theorem sum_neumann2DMatrix_row (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (p : Fin (n₁ * n₂)) :
    ∑ q : Fin (n₁ * n₂), neumann2DMatrix n₁ n₂ dx₁ dx₂ p q = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) (sum_neumann2DMatrix_col n₁ n₂ dx₁ dx₂ p)
  rw [← Matrix.transpose_apply (neumann2DMatrix n₁ n₂ dx₁ dx₂) q p, neumann2DMatrix_transpose]

theorem sum_neumann2DMatrix_mulVec (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) (v : Fin (n₁ * n₂) → ℝ) :
    ∑ p : Fin (n₁ * n₂), (neumann2DMatrix n₁ n₂ dx₁ dx₂ *ᵥ v) p = 0 := by
  simp_rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [← Finset.sum_mul, sum_neumann2DMatrix_col, zero_mul]

/-! ### Section 4: Semi-implicit numerical scheme `(A.9)` and discrete mass conservation -/

/-- Strict diagonal dominance implies `I - c A` is invertible for any `c ≥ 0`. -/
theorem isUnit_one_sub_smul_neumann2DMatrix (n₁ n₂ : ℕ) (dx₁ dx₂ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    IsUnit (1 - c • neumann2DMatrix n₁ n₂ dx₁ dx₂) := by
  let A := neumann2DMatrix n₁ n₂ dx₁ dx₂
  let M : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ := 1 - c • A
  change IsUnit M
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ h12
  suffices hv0 : v₁ - v₂ = 0 from sub_eq_zero.mp hv0
  let v := v₁ - v₂
  have hv : M *ᵥ v = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
  by_cases hne : (Finset.univ : Finset (Fin (n₁ * n₂))).Nonempty
  · obtain ⟨p, _, hp_max⟩ := Finset.univ.exists_max_image (fun q ↦ |v q|) hne
    let s := ∑ q ∈ Finset.univ.erase p, A p q
    have hnn : ∀ q ∈ Finset.univ.erase p, 0 ≤ A p q := fun q hq ↦
      neumann2DMatrix_offDiag_nonneg n₁ n₂ dx₁ dx₂ (Finset.ne_of_mem_erase hq).symm
    have hs : 0 ≤ s := Finset.sum_nonneg hnn
    have hrow_sum : A p p + s = 0 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      exact sum_neumann2DMatrix_row n₁ n₂ dx₁ dx₂ p
    have hM_diag : M p p = 1 + c * s := by
      simp only [M, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [eq_neg_of_add_eq_zero_left hrow_sum]; ring
    have heq : (1 + c * s) * v p = c * ∑ q ∈ Finset.univ.erase p, A p q * v q := by
      have hsplit : M p p * v p + ∑ q ∈ Finset.univ.erase p, M p q * v q = 0 := by
        simpa [Matrix.mulVec, dotProduct, Finset.add_sum_erase _ _ (Finset.mem_univ p)] using
          congr_fun hv p
      have hoff : ∑ q ∈ Finset.univ.erase p, M p q * v q =
          -(c * ∑ q ∈ Finset.univ.erase p, A p q * v q) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        simp [M, Matrix.sub_apply, Matrix.one_apply_ne (Finset.ne_of_mem_erase hq).symm]; ring
      rw [hM_diag, hoff] at hsplit; linarith
    have habs : |(1 + c * s) * v p| = (1 + c * s) * |v p| := by
      rw [abs_mul, abs_of_nonneg (by nlinarith)]
    have hle : (1 + c * s) * |v p| ≤ (c * s) * |v p| := calc
      (1 + c * s) * |v p| = c * |∑ q ∈ Finset.univ.erase p, A p q * v q| := by
          rw [← habs, heq, abs_mul, abs_of_nonneg hc]
      _ ≤ c * ∑ q ∈ Finset.univ.erase p, |A p q * v q| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc
      _ = c * ∑ q ∈ Finset.univ.erase p, A p q * |v q| := by
          congr 1; exact Finset.sum_congr rfl fun q hq ↦ by rw [abs_mul, abs_of_nonneg (hnn q hq)]
      _ ≤ c * ∑ q ∈ Finset.univ.erase p, A p q * |v p| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq ↦
            mul_le_mul_of_nonneg_left (hp_max q (Finset.mem_univ q)) (hnn q hq)) hc
      _ = (c * s) * |v p| := by rw [← Finset.sum_mul, mul_assoc]
    have hp0 : v p = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg (v p)))
    ext q
    exact abs_eq_zero.mp (le_antisymm ((hp_max q (Finset.mem_univ q)).trans (by simp [hp0]))
      (abs_nonneg (v q)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    ext q; exact absurd (hne ▸ Finset.mem_univ q) (Finset.notMem_empty q)

/-- One step `(uⁿ, Vⁿ, Wⁿ) ↦ (uⁿ⁺¹, Vⁿ⁺¹, Wⁿ⁺¹)` of the semi-implicit numerical scheme `(A.9)`
(`Magal-article.tex:1922-1930`) for fixed home index `m₂`. -/
def semiImplicitStep (n₁ n₂ : ℕ) (dt dx₁ dx₂ ε α γ χ : ℝ)
    (R : Fin (n₁ * n₂) → ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    ℝ × (Fin (n₁ * n₂) → ℝ) × (Fin (n₁ * n₂) → ℝ) :=
  let u' := u + dt * dx₁ * dx₂ * χ * (∑ m : Fin (n₁ * n₂), W m) - dt * γ * u
  let rhs := V - (dt * α) • V + (dt * γ * u) • R
  let V' := (1 - (dt * ε) • neumann2DMatrix n₁ n₂ dx₁ dx₂)⁻¹ *ᵥ rhs
  let W' := W + (dt * α) • V - (dt * χ) • W
  (u', V', W')

/-- Total discrete population mass `u + Δx₁ Δx₂ ∑ (V + W)` for fixed home index `m₂`. -/
def discreteMass {n₁ n₂ : ℕ} (dx₁ dx₂ : ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) : ℝ :=
  u + dx₁ * dx₂ * ∑ m : Fin (n₁ * n₂), (V m + W m)

theorem discreteMass_def {n₁ n₂ : ℕ} (dx₁ dx₂ : ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    discreteMass dx₁ dx₂ u V W = u + dx₁ * dx₂ * ∑ m : Fin (n₁ * n₂), (V m + W m) :=
  (rfl)

theorem semiImplicitStep_fst (n₁ n₂ : ℕ) (dt dx₁ dx₂ ε α γ χ : ℝ)
    (R : Fin (n₁ * n₂) → ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    (semiImplicitStep n₁ n₂ dt dx₁ dx₂ ε α γ χ R u V W).1 =
      u + dt * dx₁ * dx₂ * χ * (∑ m : Fin (n₁ * n₂), W m) - dt * γ * u :=
  (rfl)

theorem semiImplicitStep_trd (n₁ n₂ : ℕ) (dt dx₁ dx₂ ε α γ χ : ℝ)
    (R : Fin (n₁ * n₂) → ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    (semiImplicitStep n₁ n₂ dt dx₁ dx₂ ε α γ χ R u V W).2.2 =
      W + (dt * α) • V - (dt * χ) • W :=
  (rfl)

theorem semiImplicitStep_snd_eq (n₁ n₂ : ℕ) (dt dx₁ dx₂ ε α γ χ : ℝ)
    (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    (R : Fin (n₁ * n₂) → ℝ) (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    let V' := (semiImplicitStep n₁ n₂ dt dx₁ dx₂ ε α γ χ R u V W).2.1
    V' = V + (dt * ε) • (neumann2DMatrix n₁ n₂ dx₁ dx₂ *ᵥ V') - (dt * α) • V +
      (dt * γ * u) • R := by
  intro V'
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_neumann2DMatrix n₁ n₂ dx₁ dx₂ (mul_nonneg hdt hε))
  have hmul : (1 - (dt * ε) • neumann2DMatrix n₁ n₂ dx₁ dx₂) *ᵥ V' =
      V - (dt * α) • V + (dt * γ * u) • R := by
    change (1 - (dt * ε) • neumann2DMatrix n₁ n₂ dx₁ dx₂) *ᵥ
        ((1 - (dt * ε) • neumann2DMatrix n₁ n₂ dx₁ dx₂)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  ext m; have hm := congr_fun hmul m
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ⊢; linarith

/-- Discrete population mass conservation for `(A.9)` when `Δx₁ Δx₂ ∑ R = 1`. -/
theorem discreteMass_semiImplicitStep (n₁ n₂ : ℕ) (dt dx₁ dx₂ ε α γ χ : ℝ)
    (hdt : 0 ≤ dt) (hε : 0 ≤ ε)
    (R : Fin (n₁ * n₂) → ℝ) (hR : dx₁ * dx₂ * ∑ m : Fin (n₁ * n₂), R m = 1)
    (u : ℝ) (V W : Fin (n₁ * n₂) → ℝ) :
    let s := semiImplicitStep n₁ n₂ dt dx₁ dx₂ ε α γ χ R u V W
    discreteMass dx₁ dx₂ s.1 s.2.1 s.2.2 = discreteMass dx₁ dx₂ u V W := by
  intro s
  have hV' := semiImplicitStep_snd_eq n₁ n₂ dt dx₁ dx₂ ε α γ χ hdt hε R u V W
  have hsumV' : ∑ m : Fin (n₁ * n₂), s.2.1 m = ∑ m : Fin (n₁ * n₂), V m -
      dt * α * ∑ m : Fin (n₁ * n₂), V m + dt * γ * u * ∑ m : Fin (n₁ * n₂), R m := by
    calc ∑ m : Fin (n₁ * n₂), s.2.1 m
        = ∑ m : Fin (n₁ * n₂), (V m + dt * ε * (neumann2DMatrix n₁ n₂ dx₁ dx₂ *ᵥ s.2.1) m -
            dt * α * V m + dt * γ * u * R m) :=
          Finset.sum_congr rfl fun m _ ↦ by
            simpa [s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
              congr_fun hV' m
      _ = ∑ m : Fin (n₁ * n₂), V m - dt * α * ∑ m : Fin (n₁ * n₂), V m +
            dt * γ * u * ∑ m : Fin (n₁ * n₂), R m := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_neumann2DMatrix_mulVec, mul_zero, add_zero]
  have hsumW' : ∑ m : Fin (n₁ * n₂), s.2.2 m = ∑ m : Fin (n₁ * n₂), W m +
      dt * α * ∑ m : Fin (n₁ * n₂), V m - dt * χ * ∑ m : Fin (n₁ * n₂), W m := by
    change ∑ m : Fin (n₁ * n₂), (W + (dt * α) • V - (dt * χ) • W) m = _
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [discreteMass_def, discreteMass_def, semiImplicitStep_fst, Finset.sum_add_distrib, hsumV',
    hsumW', Finset.sum_add_distrib]
  linear_combination (dt * γ * u) * hR

end Papers.arxiv_2309_17030

end
