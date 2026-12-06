module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boumediene Hamzi, Marcus Hutter, Houman
   Owhadi, "Bridging Algorithmic Information Theory and Machine Learning: A New Approach to
   Kernel Learning", arXiv:2311.12624 (v1), https://arxiv.org/abs/2311.12624, DOI:
   https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Papers.arxiv_2311_12624.KernelExamples
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Appendix A Kernel Counterexamples and Repairs (`arXiv:2311.12624v1`, Examples 6–7)

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the counterexamples and repaired positive-definite kernels for Examples (6) and (7) of Appendix A
in Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory
and Machine Learning: A New Approach to Kernel Learning"* (`arXiv:2311.12624v1`, lines 480–481):

1. **Example (6) — Squared-distance triangular kernel discrepancy and repairs**:
   - *Disproof*: The paper's formula $K(x, y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma^2\}$ fails
     positive semidefiniteness already in dimension $n = 1$ on the compact unit interval
     $\overline{B}(0, 1) \subset \mathbb{R}^1$ at $\sigma = 1$ (3-node witness $0, 1/2, 1$ with
     weights $(2, -3, 2)$ giving quadratic form $-1 < 0$).
   - *Repairs*: Both the 1D triangular tent kernel $\max\{0, 1 - |x - y| / \sigma\}$ ($\sigma > 0$)
     and the $n$-dimensional compactly supported radial ball-overlap kernel
     $\mathrm{vol}(B(x, r) \cap B(y, r))$ ($r > 0$) are positive semidefinite and strictly positive
     definite.
2. **Example (7) — Radial locally periodic kernel discrepancy and repairs**:
   - *Disproof*: The paper's radial formula
     $K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2)
     \exp(-\|x - y\|_2^2 / \ell^2)$ fails positive semidefiniteness in dimension $n = 2$ on the
     compact unit disk $\overline{B}(0, 1) \subset \mathbb{R}^2$ at $\sigma = 1, \ell = 2, p = 1$
     (5-node witness $(0,0), (\pm 1, 0), (0, \pm 1)$ with weights $(-3, 1, 1, 1, 1)$).
   - *Repairs*: In dimension $n = 1$, the locally periodic kernel is both positive semidefinite and
     strictly positive definite for all $\sigma, \ell, p > 0$; in arbitrary dimension $n$, the
     coordinatewise product locally periodic kernel
     $\prod_{k=1}^n K_1(x_k, y_k; \sigma_k, \ell_k, p_k)$ is both positive semidefinite and
     strictly positive definite.

## Main declarations

* `Papers.arxiv_2311_12624.paperTriangularKernel`,
  `not_posSemidef_paperTriangularKernel_finOne`,
  `not_posSemidef_paperTriangularKernel_finOne_on_closedBall`, `tentKernel1D`, `tentKernelFinOne`,
  `posSemidef_tentKernel_finOne`, `isStrictlyPosDef_tentKernel_finOne`, `ballOverlapKernel`,
  `posSemidef_ballOverlapKernel`, `isStrictlyPosDef_ballOverlapKernel`.
* `Papers.arxiv_2311_12624.paperLocallyPeriodicKernel`,
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo`,
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall`,
  `posSemidef_paperLocallyPeriodicKernel_finOne`,
  `isStrictlyPosDef_paperLocallyPeriodicKernel_finOne`, `productLocallyPeriodicKernel`,
  `posSemidef_productLocallyPeriodicKernel`, `isStrictlyPosDef_productLocallyPeriodicKernel`.

## Source correspondence

* `main_accepted_29032024_arxiv.tex`, Appendix A, lines 480–481:
  - Example (6) (line 480): `paperTriangularKernel` (disproof), `tentKernel1D`, `tentKernelFinOne`,
    `ballOverlapKernel` (repairs).
  - Example (7) (line 481): `paperLocallyPeriodicKernel` (disproof in $n \ge 2$, valid in $n = 1$),
    `productLocallyPeriodicKernel` (repair in arbitrary $n$).

## Formalization Notes

* **Appendix A, Example (6) (line 480)**: Claims $K(x, y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma^2\}$
  ($\sigma > 0$) on a compact domain $\mathcal{X} \subset \mathbb{R}^n$ is a reproducing kernel.
  Disproved on $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^1$ at $\sigma = 1$ by
  `not_posSemidef_paperTriangularKernel_finOne_on_closedBall`.
* **Appendix A, Example (7) (line 481)**: Claims
  $K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2)\exp(-\|x - y\|_2^2 / \ell^2)$
  ($\sigma, \ell, p > 0$) on a compact domain $\mathcal{X} \subset \mathbb{R}^n$ is a reproducing
  kernel. While true for $n = 1$ (`posSemidef_paperLocallyPeriodicKernel_finOne`), it fails
  positive semidefiniteness for $n \ge 2$, disproved on
  $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^2$ at $\sigma = 1, \ell = 2, p = 1$ by
  `not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2311_12624

/-! ### Helper lemmas on `EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` -/

private def toFinOne (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

private lemma toFinOne_injective : Function.Injective toFinOne :=
  fun _ _ hab ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab

private lemma norm_sub_finOne (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖x - y‖ = |x 0 - y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rfl

private lemma norm_sub_toFinOne (a b : ℝ) :
    ‖toFinOne a - toFinOne b‖ = |a - b| :=
  norm_sub_finOne (toFinOne a) (toFinOne b)

private lemma norm_finTwo (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

private lemma sub_finTwo (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d] = !₂[a - c, b - d] := by
  ext i
  fin_cases i <;> simp

/-! ### Squared-distance triangular kernel discrepancy and repairs -/

section TriangularKernel

/-- Paper's squared-distance triangular kernel:
`paperTriangularKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def paperTriangularKernel {n : ℕ} (σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2)

/-- Definitional unfolding of `paperTriangularKernel`. -/
theorem paperTriangularKernel_def {n : ℕ} (σ : ℝ) :
    paperTriangularKernel (n := n) σ =
      fun x y : EuclideanSpace ℝ (Fin n) ↦ max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- Pointwise evaluation formula for `paperTriangularKernel`. -/
@[simp, grind =]
theorem paperTriangularKernel_apply {n : ℕ} (σ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    paperTriangularKernel σ x y = max 0 (1 - ‖x - y‖ ^ 2 / σ ^ 2) := rfl

/-- **Disproof of the squared-distance triangular kernel on a compact domain**: even restricted
to the compact unit ball `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`,
`paperTriangularKernel (n := 1) 1` fails positive semidefiniteness, witnessed by nodes `0, 1/2, 1`
and weights `![2, -3, 2]` (giving quadratic form `-1 < 0`). -/
theorem not_posSemidef_paperTriangularKernel_finOne_on_closedBall :
    ¬ Matrix.PosSemidef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        paperTriangularKernel 1 x.1 y.1) := by
  intro hpsd
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hmem : ∀ t : ℝ, |t| ≤ 1 → toFinOne t ∈ S := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← sub_zero (toFinOne t),
      show (0 : EuclideanSpace ℝ (Fin 1)) = toFinOne 0 from rfl, norm_sub_toFinOne, sub_zero]
    exact ht
  let x : Fin 3 → S := fun i ↦ match i with
    | 0 => ⟨toFinOne 0, hmem 0 (by norm_num)⟩
    | 1 => ⟨toFinOne (1 / 2), hmem (1 / 2) (by norm_num)⟩
    | 2 => ⟨toFinOne 1, hmem 1 (by norm_num)⟩
  let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 2 | 1 => -3 | 2 => 2
  have hq := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x c
  simp only [Fin.sum_univ_three, star_trivial] at hq
  dsimp [x, c] at hq
  rw [norm_sub_toFinOne 0 (1 / 2), norm_sub_toFinOne 0 1, norm_sub_toFinOne (1 / 2) 0,
    norm_sub_toFinOne (1 / 2) 1, norm_sub_toFinOne 1 0, norm_sub_toFinOne 1 (1 / 2)] at hq
  norm_num at hq

/-- **Disproof of the squared-distance triangular kernel on `EuclideanSpace ℝ (Fin 1)`**:
`paperTriangularKernel (n := 1) 1` is not positive semidefinite. -/
theorem not_posSemidef_paperTriangularKernel_finOne :
    ¬ Matrix.PosSemidef (paperTriangularKernel (n := 1) 1) :=
  fun h ↦ not_posSemidef_paperTriangularKernel_finOne_on_closedBall (h.submatrix Subtype.val)

/-- **1D triangular tent kernel repair on `ℝ`**:
`tentKernel1D σ x y = max 0 (1 - |x - y| / σ)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def tentKernel1D (σ x y : ℝ) : ℝ :=
  max 0 (1 - |x - y| / σ)

/-- Definitional unfolding of `tentKernel1D`. -/
theorem tentKernel1D_def (σ : ℝ) :
    tentKernel1D σ = fun x y : ℝ ↦ max 0 (1 - |x - y| / σ) := rfl

/-- Pointwise evaluation formula for `tentKernel1D`. -/
@[simp, grind =]
theorem tentKernel1D_apply (σ x y : ℝ) :
    tentKernel1D σ x y = max 0 (1 - |x - y| / σ) := rfl

private lemma indicator_Ioo_mul_eq (σ x y : ℝ) :
    (fun z : ℝ ↦
      (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) =
      (Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  by_cases hx : z ∈ Set.Ioo x (x + σ) <;> by_cases hy : z ∈ Set.Ioo y (y + σ) <;> simp [hx, hy]

private lemma integrable_Ioo_indicator_mul (σ x y : ℝ) :
    Integrable (fun z : ℝ ↦
      (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) := by
  have hmeas : MeasureTheory.volume (Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ)) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  exact (indicator_Ioo_mul_eq σ x y) ▸
    (integrableOn_const (C := (1 : ℝ)) (hs := hmeas.ne)).integrable_indicator
      (measurableSet_Ioo.inter measurableSet_Ioo)

private lemma integral_Ioo_indicator_mul {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    (∫ z : ℝ, (Set.Ioo x (x + σ)).indicator (fun _ ↦ (1 : ℝ)) z *
        (Set.Ioo y (y + σ)).indicator (fun _ ↦ (1 : ℝ)) z) =
      σ * tentKernel1D σ x y := by
  have hinter : Set.Ioo x (x + σ) ∩ Set.Ioo y (y + σ) =
      Set.Ioo (max x y) (min (x + σ) (y + σ)) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]; tauto
  rw [indicator_Ioo_mul_eq, hinter,
    integral_indicator_const (1 : ℝ) measurableSet_Ioo, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal', max_comm]
  have hdiff : min (x + σ) (y + σ) - max x y = σ - |x - y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left (add_le_add_left h σ), max_eq_right h,
        abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [min_eq_right (add_le_add_left h σ), max_eq_left h,
        abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  rw [hdiff, tentKernel1D_apply, mul_max_of_nonneg _ _ hσ.le, mul_zero, mul_sub, mul_one,
    mul_div_cancel₀ _ hσ.ne']

private lemma tentKernel1D_quadForm_eq_integral {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 0 < σ)
    (x : ι → ℝ) (c : ι → ℝ) :
    σ * (∑ i : ι, ∑ j : ι, c i * tentKernel1D σ (x i) (x j) * c j) =
      ∫ z : ℝ, (∑ i : ι, c i * (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z) ^ 2 := by
  let φ : ι → ℝ → ℝ := fun i z ↦ (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z
  have hprod_int (i j : ι) : Integrable (fun z : ℝ ↦ c i * c j * (φ i z * φ j z)) :=
    (integrable_Ioo_indicator_mul σ (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : ι) :
      σ * (c i * tentKernel1D σ (x i) (x j) * c j) =
        ∫ z : ℝ, c i * c j * (φ i z * φ j z) := by
    calc σ * (c i * tentKernel1D σ (x i) (x j) * c j)
        = (c i * c j) * (σ * tentKernel1D σ (x i) (x j)) := by ring
      _ = (c i * c j) * ∫ z : ℝ, φ i z * φ j z := by rw [integral_Ioo_indicator_mul hσ]
      _ = ∫ z : ℝ, c i * c j * (φ i z * φ j z) := (integral_const_mul _ _).symm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hprod_int _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [φ]; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `σ > 0`, `tentKernel1D σ` is positive semidefinite on `ℝ`. -/
theorem posSemidef_tentKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (tentKernel1D σ) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [tentKernel1D_apply, abs_sub_comm]
  · simp only [star_trivial]
    have hnn : 0 ≤ σ * ∑ i : ι, ∑ j : ι, c i * tentKernel1D σ (x i) (x j) * c j := by
      rw [tentKernel1D_quadForm_eq_integral hσ x c]
      exact integral_nonneg fun z ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right hnn hσ

/-- For `σ > 0`, `tentKernel1D σ` is strictly positive definite on `ℝ`. -/
theorem isStrictlyPosDef_tentKernel1D {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (tentKernel1D σ) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun a b ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [tentKernel1D_apply, abs_sub_comm]
  · let φ : Fin m → ℝ → ℝ :=
      fun i z ↦ (Set.Ioo (x i) (x i + σ)).indicator (fun _ ↦ (1 : ℝ)) z
    let Ψ : ℝ → ℝ := fun z ↦ (∑ i : Fin m, c i * φ i z) ^ 2
    have hΨ_int : Integrable Ψ := by
      have heq : Ψ = fun z : ℝ ↦
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (φ i z * φ j z) := by
        ext z; dsimp [Ψ]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
        fun j _ ↦ (integrable_Ioo_indicator_mul σ (x i) (x j)).const_mul (c i * c j)
    let supp : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
    have hsupp : supp.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_max_image supp x hsupp
    have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let rest := supp.erase i₀
    have ha : ∃ a : ℝ, a < x i₀ + σ ∧ x i₀ ≤ a ∧ ∀ j ∈ rest, x j + σ ≤ a := by
      by_cases hrest : rest.Nonempty
      · obtain ⟨j₀, hj₀, hjmax⟩ := Finset.exists_max_image rest x hrest
        have hj₀_supp : j₀ ∈ supp := Finset.mem_of_mem_erase hj₀
        have hj₀_lt : x j₀ < x i₀ :=
          lt_of_le_of_ne (himax j₀ hj₀_supp) fun heq ↦
            (Finset.ne_of_mem_erase hj₀) (hx heq)
        refine ⟨max (x i₀) (x j₀ + σ), max_lt (by linarith) (by linarith), le_max_left _ _,
          fun j hj ↦ ?_⟩
        exact le_trans (add_le_add_left (hjmax j hj) σ) (le_max_right _ _)
      · exact ⟨x i₀, by linarith, le_rfl, fun j hj ↦ absurd ⟨j, hj⟩ hrest⟩
    obtain ⟨a, ha_lt, ha_ge, ha_rest⟩ := ha
    have hsub : Set.Ioo a (x i₀ + σ) ⊆ Function.support Ψ := fun z ⟨hz_lo, hz_hi⟩ ↦ by
      have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · have hzi₀ : z ∈ Set.Ioo (x i₀) (x i₀ + σ) := ⟨lt_of_le_of_lt ha_ge hz_lo, hz_hi⟩
          simp [φ, hzi₀]
        · intro j _ hj
          by_cases hj_supp : j ∈ supp
          · have hzj : z ∉ Set.Ioo (x j) (x j + σ) := fun hmem ↦
              not_lt_of_ge (ha_rest j (Finset.mem_erase.mpr ⟨hj, hj_supp⟩))
                (lt_of_lt_of_le hz_lo hmem.2.le)
            simp [φ, hzj]
          · simp [show c j = 0 by simpa [supp] using hj_supp]
        · exact fun hmem ↦ absurd (Finset.mem_univ i₀) hmem
      simp [Ψ, hsum, hci₀]
    have hsupp_pos : 0 < MeasureTheory.volume (Function.support Ψ) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt)
    have hint_pos : 0 < ∫ z : ℝ, Ψ z :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _) hΨ_int).mpr
        hsupp_pos
    change 0 < ∑ i : Fin m, ∑ j : Fin m, c i * tentKernel1D σ (x i) (x j) * c j
    rw [← tentKernel1D_quadForm_eq_integral hσ x c] at hint_pos
    exact pos_of_mul_pos_right hint_pos hσ.le

/-- **1D triangular tent kernel repair on `EuclideanSpace ℝ (Fin 1)`**:
`tentKernelFinOne σ x y = max 0 (1 - ‖x - y‖ / σ)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def tentKernelFinOne
    (σ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (1 - ‖x - y‖ / σ)

/-- Definitional unfolding of `tentKernelFinOne`. -/
theorem tentKernelFinOne_def (σ : ℝ) :
    tentKernelFinOne σ =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ max 0 (1 - ‖x - y‖ / σ) := rfl

/-- Pointwise evaluation formula for `tentKernelFinOne`. -/
@[simp, grind =]
theorem tentKernelFinOne_apply (σ : ℝ) (x y : EuclideanSpace ℝ (Fin 1)) :
    tentKernelFinOne σ x y = max 0 (1 - ‖x - y‖ / σ) := rfl

/-- For `σ > 0`, `tentKernelFinOne σ` is positive semidefinite on `EuclideanSpace ℝ (Fin 1)`. -/
theorem posSemidef_tentKernel_finOne {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (tentKernelFinOne σ) := by
  have heq : tentKernelFinOne σ = fun x y : EuclideanSpace ℝ (Fin 1) ↦
      tentKernel1D σ (x 0) (y 0) := by
    ext x y; rw [tentKernelFinOne_apply, tentKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (posSemidef_tentKernel1D hσ).submatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)

/-- For `σ > 0`, the restriction of `tentKernelFinOne σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is positive semidefinite. -/
theorem posSemidef_tentKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.PosSemidef (fun x y : S ↦ tentKernelFinOne σ x.1 y.1) :=
  (posSemidef_tentKernel_finOne hσ).submatrix Subtype.val

/-- For `σ > 0`, `tentKernelFinOne σ` is strictly positive definite on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isStrictlyPosDef_tentKernel_finOne {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (tentKernelFinOne σ) := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    fun x y hxy ↦ by ext i; fin_cases i; exact hxy
  have heq : tentKernelFinOne σ = fun x y : EuclideanSpace ℝ (Fin 1) ↦
      tentKernel1D σ (x 0) (y 0) := by
    ext x y; rw [tentKernelFinOne_apply, tentKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (isStrictlyPosDef_tentKernel1D hσ).comp_injective hinj

/-- For `σ > 0`, the restriction of `tentKernelFinOne σ` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is strictly positive definite. -/
theorem isStrictlyPosDef_tentKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ tentKernelFinOne σ x.1 y.1) :=
  (isStrictlyPosDef_tentKernel_finOne hσ).comp_injective Subtype.val_injective

/-- **$n$-dimensional compactly supported radial ball-overlap kernel**:
`ballOverlapKernel r x y = MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r)`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def ballOverlapKernel {n : ℕ} (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r)

/-- Definitional unfolding of `ballOverlapKernel`. -/
theorem ballOverlapKernel_def {n : ℕ} (r : ℝ) :
    ballOverlapKernel (n := n) r =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r) := rfl

/-- Pointwise evaluation formula for `ballOverlapKernel`. -/
@[simp, grind =]
theorem ballOverlapKernel_apply {n : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ballOverlapKernel r x y = MeasureTheory.volume.real (Metric.ball x r ∩ Metric.ball y r) := rfl

/-- `ballOverlapKernel r` is compactly supported in distance: it vanishes whenever
`2 * r ≤ dist x y`. -/
theorem ballOverlapKernel_eq_zero_of_le_dist {n : ℕ} (r : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : 2 * r ≤ dist x y) :
    ballOverlapKernel r x y = 0 := by
  have hinter : Metric.ball x r ∩ Metric.ball y r = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzx hzy; have htr := dist_triangle x z y; rw [dist_comm x z] at htr; linarith
  rw [ballOverlapKernel_apply, hinter, Measure.real_def, measure_empty, ENNReal.toReal_zero]

/-- `ballOverlapKernel r` vanishes whenever `2 * r ≤ ‖x - y‖`. -/
theorem ballOverlapKernel_eq_zero_of_le_norm {n : ℕ} (r : ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : 2 * r ≤ ‖x - y‖) :
    ballOverlapKernel r x y = 0 :=
  ballOverlapKernel_eq_zero_of_le_dist r (by simpa [dist_eq_norm] using h)

private lemma indicator_ball_mul_eq {n : ℕ} (r : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    (fun z : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) z *
        (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z) =
      (Metric.ball x r ∩ Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) := by
  ext z
  by_cases hx : z ∈ Metric.ball x r <;> by_cases hy : z ∈ Metric.ball y r <;> simp [hx, hy]

private lemma integrable_ball_indicator_mul {n : ℕ} (r : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) z *
        (Metric.ball y r).indicator (fun _ ↦ (1 : ℝ)) z) := by
  have hmeas : MeasureTheory.volume (Metric.ball x r ∩ Metric.ball y r) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top
  exact (indicator_ball_mul_eq r x y) ▸
    (integrableOn_const (C := (1 : ℝ)) (hs := hmeas.ne)).integrable_indicator
      (measurableSet_ball.inter measurableSet_ball)

private lemma ballOverlapKernel_quadForm_eq_integral {n : ℕ} {ι : Type*} [Fintype ι] (r : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, c i * ballOverlapKernel r (x i) (x j) * c j) =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (∑ i : ι, c i * (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z) ^ 2 := by
  let φ : ι → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z
  have hprod_int (i j : ι) :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ c i * c j * (φ i z * φ j z)) :=
    (integrable_ball_indicator_mul r (x i) (x j)).const_mul (c i * c j)
  have hterm (i j : ι) :
      c i * ballOverlapKernel r (x i) (x j) * c j =
        ∫ z : EuclideanSpace ℝ (Fin n), c i * c j * (φ i z * φ j z) := by
    have hker : ballOverlapKernel r (x i) (x j) = ∫ z, φ i z * φ j z := by
      rw [show (fun z ↦ φ i z * φ j z) =
        (Metric.ball (x i) r ∩ Metric.ball (x j) r).indicator (fun _ ↦ (1 : ℝ)) from
        indicator_ball_mul_eq r (x i) (x j),
        integral_indicator_const (1 : ℝ) (measurableSet_ball.inter measurableSet_ball),
        smul_eq_mul, mul_one, ballOverlapKernel_apply]
    rw [mul_comm _ (c j), ← mul_assoc, hker, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hprod_int _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp [φ]; rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For every `n : ℕ` and `r : ℝ` (in particular `r > 0`), `ballOverlapKernel r` is positive
semidefinite on `EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_ballOverlapKernel (n : ℕ) (r : ℝ) :
    Matrix.PosSemidef (ballOverlapKernel (n := n) r) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ x c ↦ ?_⟩
  · simp [ballOverlapKernel_apply, Set.inter_comm]
  · simp only [star_trivial]
    rw [ballOverlapKernel_quadForm_eq_integral]
    exact integral_nonneg fun z ↦ sq_nonneg _

/-- For every `n : ℕ` and `r : ℝ`, the restriction of `ballOverlapKernel r` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_ballOverlapKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ ballOverlapKernel r x.1 y.1) :=
  (posSemidef_ballOverlapKernel n r).submatrix Subtype.val

/-- For every `n : ℕ` and `r > 0`, `ballOverlapKernel r` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_ballOverlapKernel (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Matrix.IsStrictlyPosDef (ballOverlapKernel (n := n) r) := by
  refine Matrix.isStrictlyPosDef_iff_sum_pos.mpr ⟨fun x y ↦ ?_, fun m x hx c hc ↦ ?_⟩
  · simp [ballOverlapKernel_apply, Set.inter_comm]
  · let φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun i z ↦ (Metric.ball (x i) r).indicator (fun _ ↦ (1 : ℝ)) z
    let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (∑ i : Fin m, c i * φ i z) ^ 2
    have hΨ_int : Integrable Ψ := by
      have heq : Ψ = fun z : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin m, ∑ j : Fin m, c i * c j * (φ i z * φ j z) := by
        ext z; dsimp [Ψ]; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
        fun j _ ↦ (integrable_ball_indicator_mul r (x i) (x j)).const_mul (c i * c j)
    change 0 < ∑ i : Fin m, ∑ j : Fin m, c i * ballOverlapKernel r (x i) (x j) * c j
    rw [ballOverlapKernel_quadForm_eq_integral,
      integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ sq_nonneg _) hΨ_int]
    let supp : Finset (Fin m) := Finset.univ.filter (fun i ↦ c i ≠ 0)
    have hsupp : supp.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    by_cases hsub : Subsingleton (EuclideanSpace ℝ (Fin n))
    · obtain ⟨i₀, hi₀⟩ := hsupp
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hunique : ∀ i : Fin m, i = i₀ := fun i ↦ hx (Subsingleton.elim (x i) (x i₀))
      have hU_sub : Metric.ball (x i₀) r ⊆ Function.support Ψ := fun z hz ↦ by
        have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ :=
          Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hunique j) hj)
            (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem) |>.trans (by simp [φ, hz])
        simp [Ψ, hsum, hci₀]
      exact lt_of_lt_of_le (Metric.measure_ball_pos MeasureTheory.volume (x i₀) hr)
        (measure_mono hU_sub)
    · rw [not_subsingleton_iff_nontrivial] at hsub
      let pairs := {p : supp × supp // p.1.1 ≠ p.2.1}
      obtain ⟨w, hw⟩ := InnerProductSpace.exists_forall_inner_ne_zero
        (u := fun p : pairs ↦ x p.1.1 - x p.1.2) (fun p ↦ sub_ne_zero.mpr fun h ↦ p.2 (hx h))
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
      let w' : EuclideanSpace ℝ (Fin n) := if w = 0 then u₀ else w
      have hw'_ne : w' ≠ 0 := by dsimp [w']; split_ifs <;> assumption
      have hw'_sep : ∀ i ∈ supp, ∀ j ∈ supp, i ≠ j → ⟪x i - x j, w'⟫_ℝ ≠ 0 := by
        intro i hi j hj hij; dsimp [w']; split_ifs with hw0
        · exact absurd (hw ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩) (by simp [hw0])
        · exact hw ⟨(⟨i, hi⟩, ⟨j, hj⟩), hij⟩
      let u : EuclideanSpace ℝ (Fin n) := ‖w'‖⁻¹ • w'
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hw'_ne
      obtain ⟨i₀, hi₀, himax⟩ := Finset.exists_max_image supp (fun i ↦ ⟪x i, u⟫_ℝ) hsupp
      have hci₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      let rest := supp.erase i₀
      have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ rest, δ ≤ ⟪x i₀ - x j, u⟫_ℝ := by
        by_cases hrest : rest.Nonempty
        · obtain ⟨j₀, hj₀, hjmin⟩ :=
            Finset.exists_min_image rest (fun j ↦ ⟪x i₀ - x j, u⟫_ℝ) hrest
          have hj₀_supp : j₀ ∈ supp := Finset.mem_of_mem_erase hj₀
          have hne0 : ⟪x i₀ - x j₀, u⟫_ℝ ≠ 0 := by
            rw [show u = ‖w'‖⁻¹ • w' from rfl, inner_smul_right]
            exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw'_ne))
              (hw'_sep i₀ hi₀ j₀ hj₀_supp (Finset.ne_of_mem_erase hj₀).symm)
          have hpos : 0 < ⟪x i₀ - x j₀, u⟫_ℝ := by
            rw [inner_sub_left] at hne0 ⊢
            exact lt_of_le_of_ne (sub_nonneg.mpr (himax j₀ hj₀_supp)) hne0.symm
          exact ⟨⟪x i₀ - x j₀, u⟫_ℝ, hpos, hjmin⟩
        · exact ⟨1, zero_lt_one, fun j hj ↦ absurd ⟨j, hj⟩ hrest⟩
      obtain ⟨δ, hδ, hδ_le⟩ := hdelta
      let ε : ℝ := min (r / 2) (r * δ / (2 * (r + δ)))
      have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
      have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      let z₀ : EuclideanSpace ℝ (Fin n) := x i₀ + (r - ε) • u
      have hz₀_in : z₀ ∈ Metric.ball (x i₀) r := by
        rw [Metric.mem_ball, dist_eq_norm, show z₀ - x i₀ = (r - ε) • u by dsimp [z₀]; abel,
          norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hz₀_out : ∀ j ∈ rest, z₀ ∉ Metric.closedBall (x j) r := fun j hj hmem ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hmem
        have hsq_le : ‖z₀ - x j‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmem 2
        have hsq_ge : r ^ 2 < ‖z₀ - x j‖ ^ 2 := by
          rw [show z₀ - x j = (x i₀ - x j) + (r - ε) • u by dsimp [z₀]; abel,
            norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by linarith)]
          have h1 : 0 ≤ ‖x i₀ - x j‖ ^ 2 := sq_nonneg _
          have h2 : δ ≤ ⟪x i₀ - x j, u⟫_ℝ := hδ_le j hj
          have h3 : 2 * (r - ε) * δ ≤ 2 * ⟪x i₀ - x j, (r - ε) • u⟫_ℝ := by
            rw [inner_smul_right, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 (by linarith)
          have h4 : 2 * (r + δ) * ε ≤ r * δ := by
            have hle := min_le_right (r / 2) (r * δ / (2 * (r + δ)))
            change ε ≤ r * δ / (2 * (r + δ)) at hle
            rwa [le_div_iff₀ (by positivity), mul_comm] at hle
          have hre_ge : r / 2 ≤ r - ε := by linarith [min_le_left (r / 2) (r * δ / (2 * (r + δ)))]
          nlinarith [sq_pos_of_pos hε_pos]
        linarith
      let U : Set (EuclideanSpace ℝ (Fin n)) :=
        Metric.ball (x i₀) r ∩ (⋃ j ∈ rest, Metric.closedBall (x j) r)ᶜ
      have hU_open : IsOpen U := Metric.isOpen_ball.inter
        (isClosed_biUnion_finset fun j _ ↦ Metric.isClosed_closedBall).isOpen_compl
      have hz₀_U : z₀ ∈ U := ⟨hz₀_in, by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact hz₀_out⟩
      have hU_sub : U ⊆ Function.support Ψ := fun z ⟨hz_in, hz_out⟩ ↦ by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz_out
        have hsum : (∑ i : Fin m, c i * φ i z) = c i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp [φ, hz_in]
          · intro j _ hj
            by_cases hj_supp : j ∈ supp
            · have hj_not : z ∉ Metric.ball (x j) r := fun hmem ↦
                hz_out j (Finset.mem_erase.mpr ⟨hj, hj_supp⟩) (Metric.ball_subset_closedBall hmem)
              simp [φ, hj_not]
            · simp [show c j = 0 by simpa [supp] using hj_supp]
          · exact fun hmem ↦ absurd (Finset.mem_univ i₀) hmem
        simp [Ψ, hsum, hci₀]
      exact lt_of_lt_of_le (hU_open.measure_pos MeasureTheory.volume ⟨z₀, hz₀_U⟩)
        (measure_mono hU_sub)

/-- For every `n : ℕ` and `r > 0`, the restriction of `ballOverlapKernel r` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive definite. -/
theorem isStrictlyPosDef_ballOverlapKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ ballOverlapKernel r x.1 y.1) :=
  (isStrictlyPosDef_ballOverlapKernel n hr).comp_injective Subtype.val_injective

end TriangularKernel

/-! ### Locally periodic kernel discrepancy and repairs -/

section LocallyPeriodicKernel

/-- Paper's radial locally periodic kernel:
`paperLocallyPeriodicKernel σ ℓ p x y =
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def paperLocallyPeriodicKernel
    {n : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2)

/-- Definitional unfolding of `paperLocallyPeriodicKernel`. -/
theorem paperLocallyPeriodicKernel_def {n : ℕ} (σ ℓ p : ℝ) :
    paperLocallyPeriodicKernel (n := n) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
          Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2) := rfl

/-- Pointwise evaluation formula for `paperLocallyPeriodicKernel`. -/
@[simp, grind =]
theorem paperLocallyPeriodicKernel_apply {n : ℕ} (σ ℓ p : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    paperLocallyPeriodicKernel σ ℓ p x y =
      σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * ‖x - y‖ / p) ^ 2 / ℓ ^ 2) *
        Real.exp (- ‖x - y‖ ^ 2 / ℓ ^ 2) := rfl

private lemma three_fourths_lt_sin_pi_mul_sqrt_two_sq :
    (3 : ℝ) / 4 < Real.sin (Real.pi * √2) ^ 2 := by
  have hsqrt2_lo : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : √2 < (1.42 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  let θ : ℝ := Real.pi * (√2 - 1)
  have hθ_gt : Real.pi / 3 < θ := by
    have h1 : Real.pi / 3 < (1.05 : ℝ) := by linarith
    have h2 : (1.05 : ℝ) < 3.14 * 0.41 := by norm_num
    have h3 : (3.14 : ℝ) * 0.41 < Real.pi * (√2 - 1) := by nlinarith
    linarith
  have hθ_lt : θ < Real.pi / 2 := by
    have h1 : Real.pi * (√2 - 1) < 3.15 * 0.42 := by nlinarith
    have h2 : (3.15 : ℝ) * 0.42 < 3.14 / 2 := by norm_num
    have h3 : (3.14 : ℝ) / 2 < Real.pi / 2 := by linarith
    linarith
  have hsin_lt : √3 / 2 < Real.sin θ := by
    rw [← Real.sin_pi_div_three]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_lt.le⟩ hθ_gt
  rw [show Real.pi * √2 = θ + Real.pi by dsimp [θ]; ring, Real.sin_add_pi, neg_sq]
  have hpos : (0 : ℝ) < √3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two
  have hsq : (√3 / 2) ^ 2 < Real.sin θ ^ 2 := sq_lt_sq' (by linarith) hsin_lt
  have hval : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith

private lemma paperLocallyPeriodicKernel_finTwo_adj_lt :
    paperLocallyPeriodicKernel (n := 2) 1 2 1 !₂[1, 0] !₂[0, 1] < Real.exp (- 7 / 8) := by
  have hnorm : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 1]‖ = √2 := by
    rw [sub_finTwo, norm_finTwo]; norm_num
  rw [paperLocallyPeriodicKernel_apply, hnorm]
  have hsin : (3 : ℝ) / 4 < Real.sin (Real.pi * √2) ^ 2 := three_fourths_lt_sin_pi_mul_sqrt_two_sq
  have hexp :
      (1 : ℝ) ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * √2 / 1) ^ 2 / 2 ^ 2) *
        Real.exp (- (√2) ^ 2 / 2 ^ 2) =
        Real.exp (- Real.sin (Real.pi * √2) ^ 2 / 2 - 1 / 2) := by
    rw [one_pow, one_mul, ← Real.exp_add, div_one, Real.sq_sqrt zero_le_two]
    congr 1; ring
  rw [hexp]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- **Disproof of the radial locally periodic kernel in dimension 2 on the compact unit disk**:
restricted to `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`paperLocallyPeriodicKernel (n := 2) 1 2 1` fails positive semidefiniteness, witnessed by the
5 nodes `(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)` and weights `![-3, 1, 1, 1, 1]`. -/
theorem not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall :
    ¬ Matrix.PosSemidef
      (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        paperLocallyPeriodicKernel 1 2 1 x.1 y.1) := by
  intro hpsd
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
      (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ S := fun a b hab ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_finTwo]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  let x : Fin 5 → S :=
    ![⟨!₂[0, 0], hmem 0 0 (by norm_num)⟩, ⟨!₂[1, 0], hmem 1 0 (by norm_num)⟩,
      ⟨!₂[-1, 0], hmem (-1) 0 (by norm_num)⟩, ⟨!₂[0, 1], hmem 0 1 (by norm_num)⟩,
      ⟨!₂[0, -1], hmem 0 (-1) (by norm_num)⟩]
  let c : Fin 5 → ℝ := ![-3, 1, 1, 1, 1]
  have hq := (TauCeti.posSemidef_iff_finite_sum.mp hpsd).2 x c
  let K := paperLocallyPeriodicKernel (n := 2) 1 2 1
  have hsym (u v : EuclideanSpace ℝ (Fin 2)) : K u v = K v u := by simp [K, norm_sub_rev]
  have hdiag (v : EuclideanSpace ℝ (Fin 2)) : K v v = 1 := by simp [K]
  have hdist1 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      K !₂[a, b] !₂[0, 0] = Real.exp (- 1 / 4) := by
    have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = 1 := by
      rw [sub_finTwo, norm_finTwo, sub_zero, sub_zero, hab, Real.sqrt_one]
    simp only [K, paperLocallyPeriodicKernel_apply, hn, mul_one, div_one, Real.sin_pi,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, one_pow]
    ring_nf
  have hdist2 (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
      K !₂[a, b] !₂[-a, -b] = Real.exp (- 1) := by
    have hn : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[-a, -b]‖ = 2 := by
      rw [sub_finTwo, norm_finTwo, show (a - -a) ^ 2 + (b - -b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by ring,
        hab, show (4 : ℝ) * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsin2 : Real.sin (Real.pi * 2 / 1) = 0 := by
      rw [div_one, mul_comm, Real.sin_two_mul, Real.sin_pi, mul_zero, zero_mul]
    simp only [K, paperLocallyPeriodicKernel_apply, hn, hsin2, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero, one_pow, mul_one]
    ring_nf
  have hadj (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
      K !₂[a, 0] !₂[0, b] = K !₂[1, 0] !₂[0, 1] := by
    have hn1 : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, b]‖ = √2 := by
      rw [sub_finTwo, norm_finTwo, sub_zero, zero_sub, neg_sq, ha, hb]; norm_num
    have hn2 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 1]‖ = √2 := by
      rw [sub_finTwo, norm_finTwo]; norm_num
    simp [K, hn1, hn2]
  change 0 ≤ ∑ i : Fin 5, ∑ j : Fin 5, c i * K (x i).1 (x j).1 * c j at hq
  simp only [Fin.sum_univ_five, Fin.isValue] at hq
  dsimp [x, c] at hq
  rw [hdiag !₂[0, 0], hdiag !₂[1, 0], hdiag !₂[-1, 0], hdiag !₂[0, 1], hdiag !₂[0, -1],
    hsym !₂[0, 0] !₂[1, 0], hsym !₂[0, 0] !₂[-1, 0], hsym !₂[0, 0] !₂[0, 1],
    hsym !₂[0, 0] !₂[0, -1], hdist1 1 0 (by norm_num), hdist1 (-1) 0 (by norm_num),
    hdist1 0 1 (by norm_num), hdist1 0 (-1) (by norm_num),
    show K !₂[1, 0] !₂[-1, 0] = Real.exp (- 1) by simpa using hdist2 1 0 (by norm_num),
    show K !₂[-1, 0] !₂[1, 0] = Real.exp (- 1) by simpa using hdist2 (-1) 0 (by norm_num),
    show K !₂[0, 1] !₂[0, -1] = Real.exp (- 1) by simpa using hdist2 0 1 (by norm_num),
    show K !₂[0, -1] !₂[0, 1] = Real.exp (- 1) by simpa using hdist2 0 (-1) (by norm_num),
    hsym !₂[0, 1] !₂[1, 0], hsym !₂[0, -1] !₂[1, 0], hsym !₂[0, 1] !₂[-1, 0],
    hsym !₂[0, -1] !₂[-1, 0], hadj 1 1 (by norm_num) (by norm_num),
    hadj 1 (-1) (by norm_num) (by norm_num), hadj (-1) 1 (by norm_num) (by norm_num),
    hadj (-1) (-1) (by norm_num) (by norm_num)] at hq
  have hadj_lt : K !₂[1, 0] !₂[0, 1] < Real.exp (- 7 / 8) :=
    paperLocallyPeriodicKernel_finTwo_adj_lt
  have hexp_quarter : (64 : ℝ) / 83 ≤ Real.exp ((-1 : ℝ) / 4) := by
    have hb :=
      Real.exp_bound' (x := (1 : ℝ) / 4) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hb
    have hinv := inv_anti₀ (Real.exp_pos _)
      (show Real.exp (1 / 4) ≤ 83 / 64 by norm_num at hb; exact hb)
    rw [show (-1 : ℝ) / 4 = -(1 / 4) by ring, Real.exp_neg]; norm_num at hinv; exact hinv
  have hexp_one : Real.exp (- 1) ≤ 3 / 8 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hs
    have hinv := inv_anti₀ (by norm_num) (show (8 : ℝ) / 3 ≤ Real.exp 1 by norm_num at hs; exact hs)
    rw [Real.exp_neg]; norm_num at hinv; exact hinv
  have hexp_seven_eighths : Real.exp ((-7 : ℝ) / 8) ≤ 128 / 289 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 8) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hs
    have hinv := inv_anti₀ (by norm_num)
      (show (289 : ℝ) / 128 ≤ Real.exp (7 / 8) by norm_num at hs; exact hs)
    rw [show (-7 : ℝ) / 8 = -(7 / 8) by ring, Real.exp_neg]; norm_num at hinv; exact hinv
  linarith

/-- **Disproof of the radial locally periodic kernel on `EuclideanSpace ℝ (Fin 2)`**:
`paperLocallyPeriodicKernel (n := 2) 1 2 1` is not positive semidefinite. -/
theorem not_posSemidef_paperLocallyPeriodicKernel_finTwo :
    ¬ Matrix.PosSemidef (paperLocallyPeriodicKernel (n := 2) 1 2 1) :=
  fun h ↦ not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall (h.submatrix Subtype.val)

/-- **1D locally periodic kernel on `ℝ`**:
`locallyPeriodicKernel1D σ ℓ p x y =
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- |x - y| ^ 2 / ℓ ^ 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def locallyPeriodicKernel1D
    (σ ℓ p x y : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
    Real.exp (- |x - y| ^ 2 / ℓ ^ 2)

/-- Definitional unfolding of `locallyPeriodicKernel1D`. -/
theorem locallyPeriodicKernel1D_def (σ ℓ p : ℝ) :
    locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦
        σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
          Real.exp (- |x - y| ^ 2 / ℓ ^ 2) := rfl

/-- Pointwise evaluation formula for `locallyPeriodicKernel1D`. -/
@[simp, grind =]
theorem locallyPeriodicKernel1D_apply (σ ℓ p x y : ℝ) :
    locallyPeriodicKernel1D σ ℓ p x y =
      σ ^ 2 * Real.exp (- 2 * Real.sin (Real.pi * |x - y| / p) ^ 2 / ℓ ^ 2) *
        Real.exp (- |x - y| ^ 2 / ℓ ^ 2) := rfl

private lemma sin_pi_abs_div_sq (p x y : ℝ) :
    Real.sin (Real.pi * |x - y| / p) ^ 2 = Real.sin (Real.pi * (x - y) / p) ^ 2 := by
  rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, show Real.pi * -(x - y) / p = -(Real.pi * (x - y) / p) by ring, Real.sin_neg, neg_sq]

private noncomputable def periodicFactor1D (ℓ p x y : ℝ) : ℝ :=
  Real.exp ((ℓ⁻¹ * Real.cos (2 * Real.pi * x / p)) * (ℓ⁻¹ * Real.cos (2 * Real.pi * y / p)) +
    (ℓ⁻¹ * Real.sin (2 * Real.pi * x / p)) * (ℓ⁻¹ * Real.sin (2 * Real.pi * y / p)))

private lemma posSemidef_periodicFactor1D (ℓ p : ℝ) :
    Matrix.PosSemidef (periodicFactor1D ℓ p) := by
  have hc : Matrix.PosSemidef
      (fun x y : ℝ ↦ (ℓ⁻¹ * Real.cos (2 * Real.pi * x / p)) *
        (ℓ⁻¹ * Real.cos (2 * Real.pi * y / p))) := by
    simpa only [star_trivial] using
      TauCeti.posSemidef_rankOne (fun x : ℝ ↦ ℓ⁻¹ * Real.cos (2 * Real.pi * x / p))
  have hs : Matrix.PosSemidef
      (fun x y : ℝ ↦ (ℓ⁻¹ * Real.sin (2 * Real.pi * x / p)) *
        (ℓ⁻¹ * Real.sin (2 * Real.pi * y / p))) := by
    simpa only [star_trivial] using
      TauCeti.posSemidef_rankOne (fun x : ℝ ↦ ℓ⁻¹ * Real.sin (2 * Real.pi * x / p))
  exact (hc.add hs).real_exp

private lemma locallyPeriodicKernel1D_eq_decomp (σ ℓ p x y : ℝ) :
    locallyPeriodicKernel1D σ ℓ p x y =
      (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) := by
  rw [locallyPeriodicKernel1D_apply, periodicFactor1D, sin_pi_abs_div_sq]
  have hcos : Real.cos (2 * Real.pi * x / p - 2 * Real.pi * y / p) =
      Real.cos (2 * Real.pi * x / p) * Real.cos (2 * Real.pi * y / p) +
        Real.sin (2 * Real.pi * x / p) * Real.sin (2 * Real.pi * y / p) :=
    Real.cos_sub _ _
  have hsin_sq : Real.sin (Real.pi * (x - y) / p) ^ 2 =
      (1 - Real.cos (2 * Real.pi * x / p - 2 * Real.pi * y / p)) / 2 := by
    rw [show 2 * Real.pi * x / p - 2 * Real.pi * y / p = 2 * (Real.pi * (x - y) / p) by ring,
      Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - y) / p)]
  rw [hsin_sq, hcos, mul_assoc (σ ^ 2), ← Real.exp_add, mul_assoc (σ ^ 2),
    ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- For all `σ, ℓ, p : ℝ`, `locallyPeriodicKernel1D σ ℓ p` is positive semidefinite on `ℝ`. -/
theorem posSemidef_locallyPeriodicKernel1D (σ ℓ p : ℝ) :
    Matrix.PosSemidef (locallyPeriodicKernel1D σ ℓ p) := by
  have hG : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) := by
    have heq : (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) =
        fun x y : ℝ ↦ gaussianKernel (n := 1) ℓ (toFinOne x) (toFinOne y) := by
      ext x y; rw [gaussianKernel_apply, norm_sub_toFinOne]
    exact heq ▸ (posSemidef_gaussianKernel 1 ℓ).submatrix toFinOne
  have hprod : Matrix.PosSemidef
      (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    hG.hadamard (posSemidef_periodicFactor1D ℓ p)
  have heq : locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦ (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    funext fun x ↦ funext fun y ↦ locallyPeriodicKernel1D_eq_decomp σ ℓ p x y
  exact heq ▸ hprod.smul (a := σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) (by positivity)

/-- For `σ ≠ 0` and `ℓ ≠ 0`, `locallyPeriodicKernel1D σ ℓ p` is strictly positive definite
on `ℝ`. -/
theorem isStrictlyPosDef_locallyPeriodicKernel1D {σ ℓ : ℝ} (hσ : σ ≠ 0) (hℓ : ℓ ≠ 0) (p : ℝ) :
    Matrix.IsStrictlyPosDef (locallyPeriodicKernel1D σ ℓ p) := by
  have hG : Matrix.IsStrictlyPosDef (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) := by
    have heq : (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2)) =
        fun x y : ℝ ↦ gaussianKernel (n := 1) ℓ (toFinOne x) (toFinOne y) := by
      ext x y; rw [gaussianKernel_apply, norm_sub_toFinOne]
    exact heq ▸ (isStrictlyPosDef_gaussianKernel 1 hℓ).comp_injective toFinOne_injective
  have hprod : Matrix.IsStrictlyPosDef
      (fun x y : ℝ ↦ Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    hG.hadamard_posSemidef (posSemidef_periodicFactor1D ℓ p)
      (fun x ↦ by rw [RCLike.re_to_real]; exact Real.exp_pos _)
  have heq : locallyPeriodicKernel1D σ ℓ p =
      fun x y : ℝ ↦ (σ ^ 2 * Real.exp (- 1 / ℓ ^ 2)) *
        (Real.exp (- |x - y| ^ 2 / ℓ ^ 2) * periodicFactor1D ℓ p x y) :=
    funext fun x ↦ funext fun y ↦ locallyPeriodicKernel1D_eq_decomp σ ℓ p x y
  exact heq ▸ hprod.const_mul_of_pos (mul_pos (sq_pos_of_ne_zero hσ) (Real.exp_pos _))

/-- **1D locally periodic kernel positive semidefiniteness**: for all `σ, ℓ, p : ℝ` (in
particular `σ, ℓ, p > 0`), `paperLocallyPeriodicKernel (n := 1) σ ℓ p` is positive semidefinite
on `EuclideanSpace ℝ (Fin 1)`. -/
theorem posSemidef_paperLocallyPeriodicKernel_finOne {σ ℓ p : ℝ} :
    Matrix.PosSemidef (paperLocallyPeriodicKernel (n := 1) σ ℓ p) := by
  have heq : paperLocallyPeriodicKernel (n := 1) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ locallyPeriodicKernel1D σ ℓ p (x 0) (y 0) := by
    ext x y; rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (posSemidef_locallyPeriodicKernel1D σ ℓ p).submatrix
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)

/-- The restriction of `paperLocallyPeriodicKernel (n := 1) σ ℓ p` to any subset
`S ⊆ EuclideanSpace ℝ (Fin 1)` is positive semidefinite. -/
theorem posSemidef_paperLocallyPeriodicKernel_finOne_on (S : Set (EuclideanSpace ℝ (Fin 1)))
    (σ ℓ p : ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ paperLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (posSemidef_paperLocallyPeriodicKernel_finOne).submatrix Subtype.val

/-- **1D locally periodic kernel strict positive definiteness**: for all
`σ, ℓ > 0` and `p : ℝ`, `paperLocallyPeriodicKernel (n := 1) σ ℓ p` is strictly positive definite on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isStrictlyPosDef_paperLocallyPeriodicKernel_finOne {σ ℓ : ℝ}
    (hσ : 0 < σ) (hℓ : 0 < ℓ) (p : ℝ) :
    Matrix.IsStrictlyPosDef (paperLocallyPeriodicKernel (n := 1) σ ℓ p) := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    fun x y hxy ↦ by ext i; fin_cases i; exact hxy
  have heq : paperLocallyPeriodicKernel (n := 1) σ ℓ p =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ locallyPeriodicKernel1D σ ℓ p (x 0) (y 0) := by
    ext x y; rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]
  exact heq ▸ (isStrictlyPosDef_locallyPeriodicKernel1D hσ.ne' hℓ.ne' p).comp_injective hinj

/-- For all `σ, ℓ > 0` and `p : ℝ`, the restriction of `paperLocallyPeriodicKernel (n := 1) σ ℓ p`
to any subset `S ⊆ EuclideanSpace ℝ (Fin 1)` is strictly positive definite. -/
theorem isStrictlyPosDef_paperLocallyPeriodicKernel_finOne_on
    (S : Set (EuclideanSpace ℝ (Fin 1))) {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) (p : ℝ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ paperLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (isStrictlyPosDef_paperLocallyPeriodicKernel_finOne hσ hℓ p).comp_injective Subtype.val_injective

/-- **$n$-dimensional coordinatewise product locally periodic kernel**:
`productLocallyPeriodicKernel σ ℓ p x y =
  ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
    (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k))`
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def productLocallyPeriodicKernel
    {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
    (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k))

/-- Definitional unfolding of `productLocallyPeriodicKernel`. -/
theorem productLocallyPeriodicKernel_def {n : ℕ} (σ ℓ p : Fin n → ℝ) :
    productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
        (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k)) := rfl

/-- Pointwise evaluation formula for `productLocallyPeriodicKernel`. -/
@[simp, grind =]
theorem productLocallyPeriodicKernel_apply {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    productLocallyPeriodicKernel σ ℓ p x y =
      ∏ k : Fin n, paperLocallyPeriodicKernel (n := 1) (σ k) (ℓ k) (p k)
        (EuclideanSpace.single 0 (x k)) (EuclideanSpace.single 0 (y k)) := rfl

/-- Coordinatewise product expression for `productLocallyPeriodicKernel` in terms of
`locallyPeriodicKernel1D`. -/
theorem productLocallyPeriodicKernel_eq_prod_1D {n : ℕ} (σ ℓ p : Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    productLocallyPeriodicKernel σ ℓ p x y =
      ∏ k : Fin n, locallyPeriodicKernel1D (σ k) (ℓ k) (p k) (x k) (y k) := by
  rw [productLocallyPeriodicKernel_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [paperLocallyPeriodicKernel_apply, locallyPeriodicKernel1D_apply, norm_sub_finOne]; simp

/-- **Positive semidefiniteness of the product locally periodic kernel**: for all
`σ, ℓ, p : Fin n → ℝ`, `productLocallyPeriodicKernel σ ℓ p` is positive semidefinite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem posSemidef_productLocallyPeriodicKernel {n : ℕ} (σ ℓ p : Fin n → ℝ) :
    Matrix.PosSemidef (productLocallyPeriodicKernel σ ℓ p) := by
  have heq : productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      ∏ k : Fin n, locallyPeriodicKernel1D (σ k) (ℓ k) (p k) (x k) (y k) :=
    funext fun x ↦ funext fun y ↦ productLocallyPeriodicKernel_eq_prod_1D σ ℓ p x y
  rw [heq]
  exact TauCeti.posSemidef_schur_finset_prod fun k _ ↦
    (posSemidef_locallyPeriodicKernel1D (σ k) (ℓ k) (p k)).submatrix
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x k)

/-- The restriction of `productLocallyPeriodicKernel σ ℓ p` to any subset
`S ⊆ EuclideanSpace ℝ (Fin n)` is positive semidefinite. -/
theorem posSemidef_productLocallyPeriodicKernel_on {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (σ ℓ p : Fin n → ℝ) :
    Matrix.PosSemidef (fun x y : S ↦ productLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (posSemidef_productLocallyPeriodicKernel σ ℓ p).submatrix Subtype.val

/-- **Strict positive definiteness of the product locally periodic kernel**: for all
`σ, ℓ : Fin n → ℝ` with `∀ k, 0 < σ k`, `∀ k, 0 < ℓ k`, and `p : Fin n → ℝ`,
`productLocallyPeriodicKernel σ ℓ p` is strictly positive definite on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictlyPosDef_productLocallyPeriodicKernel {n : ℕ} {σ ℓ : Fin n → ℝ}
    (hσ : ∀ k, 0 < σ k) (hℓ : ∀ k, 0 < ℓ k) (p : Fin n → ℝ) :
    Matrix.IsStrictlyPosDef (productLocallyPeriodicKernel σ ℓ p) := by
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (fun k : Fin n ↦ (ℓ k)⁻¹ * x k)
  have hT_inj : Function.Injective T := fun x y hxy ↦ by
    ext k; exact mul_left_cancel₀ (inv_ne_zero (hℓ k).ne')
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hxy)
  have hG : Matrix.IsStrictlyPosDef
      (fun x y : EuclideanSpace ℝ (Fin n) ↦ gaussianKernel (n := n) 1 (T x) (T y)) :=
    (isStrictlyPosDef_gaussianKernel n one_ne_zero).comp_injective hT_inj
  have hG_eq : (fun x y : EuclideanSpace ℝ (Fin n) ↦ gaussianKernel (n := n) 1 (T x) (T y)) =
      fun x y : EuclideanSpace ℝ (Fin n) ↦
        ∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2) := by
    ext x y
    rw [gaussianKernel_apply, one_pow, div_one, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hTk : (T x - T y) k = (ℓ k)⁻¹ * (x k - y k) := by simp [T, mul_sub]
    rw [PiLp.sub_apply] at hTk ⊢; rw [hTk, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y ↦ ∏ k : Fin n, periodicFactor1D (ℓ k) (p k) (x k) (y k)
  have hP_psd : Matrix.PosSemidef P := TauCeti.posSemidef_schur_finset_prod fun k _ ↦
    (posSemidef_periodicFactor1D (ℓ k) (p k)).submatrix (fun x : EuclideanSpace ℝ (Fin n) ↦ x k)
  have hprod : Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin n) ↦
      (∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2)) * P x y) :=
    (hG_eq ▸ hG).hadamard_posSemidef hP_psd fun x ↦ by
      rw [RCLike.re_to_real]; exact Finset.prod_pos fun k _ ↦ Real.exp_pos _
  have hc_pos : 0 < ∏ k : Fin n, σ k ^ 2 * Real.exp (- 1 / ℓ k ^ 2) :=
    Finset.prod_pos fun k _ ↦ mul_pos (sq_pos_of_pos (hσ k)) (Real.exp_pos _)
  have heq : productLocallyPeriodicKernel σ ℓ p = fun x y : EuclideanSpace ℝ (Fin n) ↦
      (∏ k : Fin n, σ k ^ 2 * Real.exp (- 1 / ℓ k ^ 2)) *
        ((∏ k : Fin n, Real.exp (- |x k - y k| ^ 2 / ℓ k ^ 2)) * P x y) := by
    ext x y
    rw [productLocallyPeriodicKernel_eq_prod_1D]
    simp_rw [locallyPeriodicKernel1D_eq_decomp]
    dsimp [P]; simp only [Finset.prod_mul_distrib, mul_assoc]
  exact heq ▸ hprod.const_mul_of_pos hc_pos

/-- For all `σ, ℓ > 0` and `p : Fin n → ℝ`, the restriction of
`productLocallyPeriodicKernel σ ℓ p` to any subset `S ⊆ EuclideanSpace ℝ (Fin n)` is strictly
positive definite. -/
theorem isStrictlyPosDef_productLocallyPeriodicKernel_on {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) {σ ℓ : Fin n → ℝ}
    (hσ : ∀ k, 0 < σ k) (hℓ : ∀ k, 0 < ℓ k) (p : Fin n → ℝ) :
    Matrix.IsStrictlyPosDef (fun x y : S ↦ productLocallyPeriodicKernel σ ℓ p x.1 y.1) :=
  (isStrictlyPosDef_productLocallyPeriodicKernel hσ hℓ p).comp_injective Subtype.val_injective

end LocallyPeriodicKernel

end Papers.arxiv_2311_12624
