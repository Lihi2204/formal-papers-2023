module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "On generalized Li-Yau inequalities", arXiv:2312.16181,
https://arxiv.org/abs/2312.16181. Original paper copyright (c) 2023 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2312.16181/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2312_16181.HeatDerivatives

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2312_16181.Jensen
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Generalized Li–Yau Inequality for the Heat Equation

This module formalizes Section 2 of Li-Chang Hung, *On generalized Li-Yau inequalities*
(`arXiv:2312.16181v1`), proving the generalized Li–Yau inequality for second-order spatial
derivatives of the heat equation representation formula on $\mathbb{R}^n$ together with the
classical Li–Yau inequality $\Delta \log u \ge -n / (2t)$ as a special case.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_16181

open MeasureTheory
open scoped ContDiff Convolution Gradient Laplacian

/-! ## Combinatorial Identity and Integrability Helpers -/

/-- Off-diagonal coordinate square sum identity `∑_{i ≠ j} ((xᵢ - yᵢ)² + (xⱼ - yⱼ)²) =
`2 (n - 1) ‖x - y‖²` on `EuclideanSpace ℝ (Fin n)`. -/
theorem sum_offdiag_sq_add_sq {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2)) =
    2 * ((n : ℝ) - 1) * ‖x - y‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim x y]
  · set a : Fin n → ℝ := fun i ↦ (x.ofLp i - y.ofLp i) ^ 2
    have hnorm : ‖x - y‖ ^ 2 = ∑ i : Fin n, a i := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [a, Real.norm_eq_abs, sq_abs]
    have hcard : ∀ i : Fin n, (((Finset.univ.erase i).card : ℕ) : ℝ) = (n : ℝ) - 1 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hn, Nat.cast_one]
    have hsum1 : (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, a i) =
        ((n : ℝ) - 1) * ∑ i : Fin n, a i := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
      rw [← Finset.mul_sum]
    have hsum2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a j) =
        ((n : ℝ) - 1) * ∑ i : Fin n, a i := by
      have herase : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, a j) = (∑ j : Fin n, a j) - a i := by
        intro i
        linarith [Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)]
      simp only [herase, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (a i + a j))
          = (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, a i) +
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, a j) := by
            simp only [Finset.sum_add_distrib]
      _ = ((n : ℝ) - 1) * (∑ i : Fin n, a i) + ((n : ℝ) - 1) * (∑ i : Fin n, a i) := by
            rw [hsum1, hsum2]
      _ = 2 * ((n : ℝ) - 1) * ‖x - y‖ ^ 2 := by
            rw [hnorm]
            ring

private theorem integrable_norm_sq_mul_heatWeight {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2 * heatWeight g x t y := by
  simpa using
    integrable_mul_heatWeight_of_norm_rpow hg_meas hg_bdd ht x (by norm_num : (0 : ℝ) ≤ 2)

private theorem integrable_coord_sq_mul_heatWeight {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y := by
  have hdom : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x - y‖ ^ 2 * heatWeight g x t y‖ :=
    (integrable_norm_sq_mul_heatWeight hg_meas hg_bdd ht x).norm
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
    have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (x.ofLp i - y.ofLp i) ^ 2 :=
      (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).pow 2
    exact hcoord.aestronglyMeasurable.mul
      (integrable_heatWeight hg_meas hg_bdd ht x).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (sq_nonneg ‖x - y‖)]
  have hcoord_le : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2)
    (abs_nonneg (heatWeight g x t y))

private theorem partialDeriv_div_sq_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  rw [heatRep_deriv_div hg_meas hM ht i x]
  have hint_sq : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (-((x.ofLp i - y.ofLp i) / (2 * t))) ^ 2 * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-((x.ofLp i - y.ofLp i) / (2 * t))) ^ 2 * heatWeight g x t y) =
        fun y ↦ (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul _
  have hjensen := sq_integral_mul_le_integral_sq_mul
    (heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x)
    (integrable_heatWeight hg_meas hM ht x)
    hint_sq
    (integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x)
  have hcongr : (∫ y : EuclideanSpace ℝ (Fin n),
      (-((x.ofLp i - y.ofLp i) / (2 * t))) ^ 2 * heatWeight g x t y) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    ring
  rw [hcongr] at hjensen
  exact hjensen

/-! ## Intermediate Estimates for the Generalized Li–Yau Inequality -/

/-- Upper bound on `|∇ u(x, t) / u(x, t)|²` via Jensen's inequality. -/
theorem grad_div_norm_sq_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2 ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_i : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
        fun y ↦ (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul _
  calc
    gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2
        = ∑ i : Fin n, (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) ^ 2 := by
          rw [gradNormSq_apply, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_pow]
    _ ≤ ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
          ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
          Finset.sum_le_sum fun i _ ↦
            partialDeriv_div_sq_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht i x
    _ = ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
          ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hnorm : (∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 2) = ‖x - y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
          rw [← Finset.sum_mul, ← Finset.sum_div, hnorm]

/-- Integral identity for `Δ u(x, t) / u(x, t)` in terms of the normalized Gaussian weight. -/
theorem laplacian_div_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (_hg_nonneg : ∀ y, 0 ≤ g y) (_hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_i : ∀ i : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
        fun y ↦ (-1 / (2 * t)) * heatWeight g x t y +
          (1 / (4 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((integrable_heatWeight hg_meas hM ht x).const_mul _).add
      ((integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul _)
  calc
    coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t
        = ∑ i : Fin n,
            partialDeriv i (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t := by
          rw [coordLaplacian_apply, Finset.sum_div]
    _ = ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
          (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact heatRep_deriv2_diag_div hg_meas hM ht i x
    _ = ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
          (-1 / (2 * t) + (x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hnorm : (∑ i : Fin n, (x.ofLp i - y.ofLp i) ^ 2) = ‖x - y‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs, sq_abs]
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, hnorm]
          ring

/-- Upper bound on the off-diagonal first-derivative product sum
`∑_{i ≠ j} (u_{x_i} / u) (u_{x_j} / u)`. -/
theorem offdiag_first_deriv_prod_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) *
        (partialDeriv j (fun z ↦ heatRep g z t) x / heatRep g x t)) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_ij : ∀ i j : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
        heatWeight g x t y := by
    intro i j
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
          heatWeight g x t y) =
        fun y ↦ (1 / (8 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) +
          (1 / (8 * t ^ 2)) * ((x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul _).add
      ((integrable_coord_sq_mul_heatWeight hg_meas hM ht x j).const_mul _)
  have hterm : ∀ i j : Fin n,
      (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) *
          (partialDeriv j (fun z ↦ heatRep g z t) x / heatRep g x t) ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
            heatWeight g x t y := by
    intro i j
    set a := partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t
    set b := partialDeriv j (fun z ↦ heatRep g z t) x / heatRep g x t
    have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by nlinarith [sq_nonneg (a - b)]
    have ha := partialDeriv_div_sq_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht i x
    have hb := partialDeriv_div_sq_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht j x
    have hint_i : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
      convert (integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul (1 / (4 * t ^ 2))
        using 1
      ext y
      ring
    have hint_j : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp j - y.ofLp j) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
      convert (integrable_coord_sq_mul_heatWeight hg_meas hM ht x j).const_mul (1 / (4 * t ^ 2))
        using 1
      ext y
      ring
    calc
      a * b ≤ (a ^ 2 + b ^ 2) / 2 := hab
      _ ≤ ((∫ y : EuclideanSpace ℝ (Fin n),
              ((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) +
            (∫ y : EuclideanSpace ℝ (Fin n),
              ((x.ofLp j - y.ofLp j) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y)) / 2 := by
            linarith
      _ = (∫ y : EuclideanSpace ℝ (Fin n),
            (((x.ofLp i - y.ofLp i) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y +
              ((x.ofLp j - y.ofLp j) ^ 2 / (4 * t ^ 2)) * heatWeight g x t y)) / 2 := by
            rw [← integral_add hint_i hint_j]
      _ = ∫ y : EuclideanSpace ℝ (Fin n),
            (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
              heatWeight g x t y := by
            rw [← integral_div]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp only
            ring
  calc
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) *
          (partialDeriv j (fun z ↦ heatRep g z t) x / heatRep g x t))
        ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ y : EuclideanSpace ℝ (Fin n),
            (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
              heatWeight g x t y :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n), ∑ j ∈ Finset.univ.erase i,
          (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
            heatWeight g x t y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
    _ = ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
            heatWeight g x t y := by
          refine (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
          exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_ij i j
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hfactor : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
              (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
                heatWeight g x t y) =
              ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2)) / (8 * t ^ 2)) *
                heatWeight g x t y := by
            simp only [← Finset.sum_mul, ← Finset.sum_div]
          rw [hfactor, sum_offdiag_sq_add_sq x y]
          ring

/-- Upper bound on the off-diagonal mixed second-derivative sum
`∑_{i ≠ j} u_{x_i x_j} / u`. -/
theorem offdiag_second_deriv_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have hint_prod : ∀ i j : Fin n, Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
    intro i j
    have hdom_base : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
        (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
          heatWeight g x t y := by
      have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
            heatWeight g x t y) =
          fun y ↦ (1 / (8 * t ^ 2)) * ((x.ofLp i - y.ofLp i) ^ 2 * heatWeight g x t y) +
            (1 / (8 * t ^ 2)) * ((x.ofLp j - y.ofLp j) ^ 2 * heatWeight g x t y) := by
        ext y
        ring
      rw [heq]
      exact ((integrable_coord_sq_mul_heatWeight hg_meas hM ht x i).const_mul _).add
        ((integrable_coord_sq_mul_heatWeight hg_meas hM ht x j).const_mul _)
    have hmeas : AEStronglyMeasurable fun y : EuclideanSpace ℝ (Fin n) ↦
        ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i - y.ofLp i :=
        continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
      have hc2 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j - y.ofLp j :=
        continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
      exact (((hc1.mul hc2).div_const (4 * t ^ 2)).aestronglyMeasurable).mul
        (integrable_heatWeight hg_meas hM ht x).aestronglyMeasurable
    refine hdom_base.norm.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
      abs_of_pos (by positivity : 0 < 4 * t ^ 2), abs_of_pos (by positivity : 0 < 8 * t ^ 2),
      abs_of_nonneg (add_nonneg (sq_nonneg (x.ofLp i - y.ofLp i))
        (sq_nonneg (x.ofLp j - y.ofLp j))), abs_mul]
    have habs : |x.ofLp i - y.ofLp i| * |x.ofLp j - y.ofLp j| ≤
        ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x.ofLp i - y.ofLp i| - |x.ofLp j - y.ofLp j|),
        sq_abs (x.ofLp i - y.ofLp i), sq_abs (x.ofLp j - y.ofLp j)]
    have hfrac : |x.ofLp i - y.ofLp i| * |x.ofLp j - y.ofLp j| / (4 * t ^ 2) ≤
        ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right habs (by positivity : 0 ≤ 4 * t ^ 2)
      linarith [show ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / 2 / (4 * t ^ 2) =
        ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
  have hint_rhs : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    convert (integrable_norm_sq_mul_heatWeight hg_meas hM ht x).const_mul
      (((n : ℝ) - 1) / (4 * t ^ 2)) using 1
    ext y
    ring
  have hsum_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) =
      ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y := by
    calc
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t)
          = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ y : EuclideanSpace ℝ (Fin n),
              ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
                heatWeight g x t y := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            exact heatRep_deriv2_offdiag_div hg_meas hM ht hij x
      _ = ∑ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n), ∑ j ∈ Finset.univ.erase i,
            ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
              heatWeight g x t y := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_prod i j).symm
      _ = ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) *
              heatWeight g x t y := by
            refine (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ ?_).symm
            exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod i j
  rw [hsum_eq]
  refine integral_mono
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod i j)
    hint_rhs fun y ↦ ?_
  have hw : 0 ≤ heatWeight g x t y :=
    heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x y
  have hpoint : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      ((x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) / (4 * t ^ 2)) * heatWeight g x t y) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
          heatWeight g x t y := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ hw
    have hab : (x.ofLp i - y.ofLp i) * (x.ofLp j - y.ofLp j) ≤
        ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / 2 := by
      nlinarith [sq_nonneg ((x.ofLp i - y.ofLp i) - (x.ofLp j - y.ofLp j))]
    have hdiv := div_le_div_of_nonneg_right hab (by positivity : 0 ≤ 4 * t ^ 2)
    linarith [show ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / 2 / (4 * t ^ 2) =
      ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2) by ring]
  have hfactor : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
        heatWeight g x t y) =
      (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2) / (8 * t ^ 2)) *
          heatWeight g x t y) =
        ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ((x.ofLp i - y.ofLp i) ^ 2 + (x.ofLp j - y.ofLp j) ^ 2)) / (8 * t ^ 2)) *
          heatWeight g x t y := by
      simp only [← Finset.sum_mul, ← Finset.sum_div]
    rw [h1, sum_offdiag_sq_add_sq x y]
    ring
  exact hpoint.trans_eq hfactor

/-! ## Main Theorem: Generalized Li–Yau Inequality and Classical Corollary -/

/-- **Generalized Li–Yau inequality**: for the heat representation formula
`u(x, t) = (K_t ⋆ g)(x)` with continuous, bounded, nonnegative, non-identically-zero initial data
`g` on `ℝⁿ`, `t > 0`, and nonnegative constants `α, β, γ` satisfying `(n - 1)(α + β) + γ ≤ 1`,
`Δ u / u - α ∑_{i ≠ j} u_{x_i x_j} / u - β ∑_{i ≠ j} (u_{x_i} u_{x_j}) / u² - γ |∇ u|² / u²`
is bounded below by `-n / (2t)`. -/
theorem generalized_li_yau_inequality {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hcoeff : ((n : ℝ) - 1) * (α + β) + γ ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t -
      α * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) -
      β * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (partialDeriv i (fun z ↦ heatRep g z t) x *
          partialDeriv j (fun z ↦ heatRep g z t) x) / (heatRep g x t) ^ 2) -
      γ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ≥
      -(n : ℝ) / (2 * t) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_meas : AEStronglyMeasurable g := hg_cont.aestronglyMeasurable
  have h1 := laplacian_div_eq hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h2 := offdiag_second_deriv_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h3 := offdiag_first_deriv_prod_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h4 := grad_div_norm_sq_le hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have h3' : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (partialDeriv i (fun z ↦ heatRep g z t) x *
        partialDeriv j (fun z ↦ heatRep g z t) x) / (heatRep g x t) ^ 2) ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    have heq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (partialDeriv i (fun z ↦ heatRep g z t) x *
          partialDeriv j (fun z ↦ heatRep g z t) x) / (heatRep g x t) ^ 2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          (partialDeriv i (fun z ↦ heatRep g z t) x / heatRep g x t) *
            (partialDeriv j (fun z ↦ heatRep g z t) x / heatRep g x t) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact h3
  have hint_w : Integrable (heatWeight g x t) := integrable_heatWeight hg_meas hM ht x
  have hint_norm : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖x - y‖ ^ 2 * heatWeight g x t y :=
    integrable_norm_sq_mul_heatWeight hg_meas hM ht x
  have hint_lap : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
        fun y ↦ (-(n : ℝ) / (2 * t)) * heatWeight g x t y +
          (1 / (4 * t ^ 2)) * (‖x - y‖ ^ 2 * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact (hint_w.const_mul _).add (hint_norm.const_mul _)
  have hint_off : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    convert hint_norm.const_mul (((n : ℝ) - 1) / (4 * t ^ 2)) using 1
    ext y
    ring
  have hint_grad : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y := by
    convert hint_norm.const_mul (1 / (4 * t ^ 2)) using 1
    ext y
    ring
  have hint_comb : Integrable fun y : EuclideanSpace ℝ (Fin n) ↦
      (-(n : ℝ) / (2 * t) +
        (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
        heatWeight g x t y := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-(n : ℝ) / (2 * t) +
          (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
          heatWeight g x t y) =
        fun y ↦
          ((-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y -
            α * ((((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y)) -
          β * ((((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) -
          γ * ((‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) := by
      ext y
      ring
    rw [heq]
    exact ((hint_lap.sub (hint_off.const_mul α)).sub (hint_off.const_mul β)).sub
      (hint_grad.const_mul γ)
  have hcomb_eq :
      (∫ y : EuclideanSpace ℝ (Fin n),
        (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) -
      α * (∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) -
      β * (∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) -
      γ * (∫ y : EuclideanSpace ℝ (Fin n),
        (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (-(n : ℝ) / (2 * t) +
          (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
          heatWeight g x t y := by
    let fLap : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (-(n : ℝ) / (2 * t) + ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y
    let fOff : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y
    let fGrad : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y
    have hsplit : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-(n : ℝ) / (2 * t) +
          (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
          heatWeight g x t y) =
        fun y ↦ ((fLap y - α * fOff y) - β * fOff y) - γ * fGrad y := by
      ext y
      simp only [fLap, fOff, fGrad]
      ring
    have h12 : Integrable (fun y ↦ fLap y - α * fOff y) := hint_lap.sub (hint_off.const_mul α)
    have h123 : Integrable (fun y ↦ (fLap y - α * fOff y) - β * fOff y) :=
      h12.sub (hint_off.const_mul β)
    rw [hsplit, integral_sub h123 (hint_grad.const_mul γ),
      integral_sub h12 (hint_off.const_mul β),
      integral_sub hint_lap (hint_off.const_mul α),
      integral_const_mul α, integral_const_mul β, integral_const_mul γ]
  have hmono :
      -(n : ℝ) / (2 * t) ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          (-(n : ℝ) / (2 * t) +
            (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
            heatWeight g x t y := by
    calc
      -(n : ℝ) / (2 * t)
          = ∫ y : EuclideanSpace ℝ (Fin n), (-(n : ℝ) / (2 * t)) * heatWeight g x t y := by
            rw [integral_const_mul,
              integral_heatWeight_eq_one hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x, mul_one]
      _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
            (-(n : ℝ) / (2 * t) +
              (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2))) *
              heatWeight g x t y := by
            refine integral_mono (hint_w.const_mul _) hint_comb fun y ↦ ?_
            have hw : 0 ≤ heatWeight g x t y :=
              heatWeight_nonneg hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x y
            have hrem : 0 ≤ (1 - ((n : ℝ) - 1) * (α + β) - γ) * (‖x - y‖ ^ 2 / (4 * t ^ 2)) :=
              mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by positivity))
            nlinarith
  have hα_mul : α * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      partialDeriv j (partialDeriv i (fun z ↦ heatRep g z t)) x / heatRep g x t) ≤
      α * ∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
    mul_le_mul_of_nonneg_left h2 hα
  have hβ_mul : β * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      (partialDeriv i (fun z ↦ heatRep g z t) x *
        partialDeriv j (fun z ↦ heatRep g z t) x) / (heatRep g x t) ^ 2) ≤
      β * ∫ y : EuclideanSpace ℝ (Fin n),
        (((n : ℝ) - 1) * ‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
    mul_le_mul_of_nonneg_left h3' hβ
  have hγ_mul : γ * (gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2) ≤
      γ * ∫ y : EuclideanSpace ℝ (Fin n),
        (‖x - y‖ ^ 2 / (4 * t ^ 2)) * heatWeight g x t y :=
    mul_le_mul_of_nonneg_left h4 hγ
  change -(n : ℝ) / (2 * t) ≤ _
  linarith

/-- **Classical Li–Yau inequality**:
`Δ u(x, t) / u(x, t) - |∇ u(x, t)|² / u(x, t)² ≥ -n / (2t)`. -/
theorem classical_li_yau_inequality {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    coordLaplacian (fun z ↦ heatRep g z t) x / heatRep g x t -
      gradNormSq (fun z ↦ heatRep g z t) x / (heatRep g x t) ^ 2 ≥
      -(n : ℝ) / (2 * t) := by
  have h := generalized_li_yau_inequality hg_cont hg_bdd hg_nonneg hg_ne ht
    (α := 0) (β := 0) (γ := 1) le_rfl le_rfl zero_le_one (by norm_num) x
  simpa using h

/-- **Classical Li–Yau inequality in logarithmic form**:
`Δ log u(x, t) ≥ -n / (2t)` for the heat representation formula `u(x, t) = (K_t ⋆ g)(x)`. -/
theorem classical_li_yau_laplacian_log {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_bdd : ∃ M, ∀ y, |g y| ≤ M)
    (hg_nonneg : ∀ y, 0 ≤ g y) (hg_ne : ∃ y₀, g y₀ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun z ↦ Real.log (heatRep g z t)) x ≥
      -(n : ℝ) / (2 * t) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hM' : ∀ᵐ y : EuclideanSpace ℝ (Fin n), ‖g y‖ ≤ M :=
    Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ heatRep g z t
  have hq_pos : 0 < q x := heatRep_pos hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x
  have hq_eq : q = TauCeti.heatKernel t ⋆ g := by
    ext z
    exact heatRep_apply g z t
  have hq_smooth : ContDiff ℝ ∞ q := by
    rw [hq_eq]
    exact TauCeti.contDiff_heatKernel_convolution ht hM'
  have hq_cd2 : ContDiff ℝ 2 q := hq_smooth.of_le (by decide)
  have hlog_cd : ContDiffAt ℝ 2 Real.log (q x) := (Real.contDiffAt_log).mpr hq_pos.ne'
  have hcomp : Δ (Real.log ∘ q) x =
      deriv (deriv Real.log) (q x) * ‖∇ q x‖ ^ 2 + deriv Real.log (q x) * Δ q x :=
    hlog_cd.laplacian_comp hq_cd2.contDiffAt
  have hderiv1 : deriv Real.log (q x) = (q x)⁻¹ := Real.deriv_log (q x)
  have hderiv2 : deriv (deriv Real.log) (q x) = -((q x) ^ 2)⁻¹ := by
    have hfn : deriv Real.log = fun s : ℝ ↦ s⁻¹ := funext Real.deriv_log
    rw [hfn, (hasDerivAt_inv hq_pos.ne').deriv]
  have hgrad_norm : ‖∇ q x‖ ^ 2 = gradNormSq q x := by
    have hnorm : ‖∇ q x‖ = ‖fderiv ℝ q x‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
    rw [hnorm, ← gradNormSq_eq_norm_fderiv_sq x]
  have hlap_eq : Δ q x = coordLaplacian q x :=
    (coordLaplacian_eq_laplacian hq_cd2 x).symm
  have hlog_eq : Δ (fun z ↦ Real.log (heatRep g z t)) x =
      coordLaplacian q x / q x - gradNormSq q x / (q x) ^ 2 := by
    change Δ (Real.log ∘ q) x = _
    rw [hcomp, hderiv1, hderiv2, hgrad_norm, hlap_eq]
    field_simp [hq_pos.ne']
    ring
  change -(n : ℝ) / (2 * t) ≤ Δ (fun z ↦ Real.log (heatRep g z t)) x
  rw [hlog_eq]
  exact classical_li_yau_inequality hg_cont ⟨M, hM⟩ hg_nonneg hg_ne ht x

end Papers.arxiv_2312_16181
