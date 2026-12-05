module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Bilinear.Basic
public import PaperLib.Analysis.Fourier.Pseudomeasure.Defs
public import TauCeti.Algebra.Module.ZLattice.Summable

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries for the Kuramoto-Sivashinsky Equation with Singular Data

This module defines the Fourier-side symbols of the Kuramoto-Sivashinsky equation on the
$n$-dimensional rectangular torus $\mathbb{T}^n = \prod_{i=1}^n [0, L_i]$, the frequency
decomposition $\mathbb{Z}^n_* = \Omega_F \cup \Omega_I$, the constants $M_1, M_2, M_3$, the
mean-zero projection $\mathbb{P}$ on `Fourier.PeriodicDist`, the weighted Wiener Banach spaces
$Y^m$, Lemma 1 (`fixedpoint`), and the unified exponential-weight structure `KSWeight` used in
Sections 2--5 of Ambrose--Lopes Filho--Nussenzveig Lopes (`arXiv:2308.08078`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Time-Horizon Domain Helpers -/

/-- The open time integration domain `(0, T) ⊆ ℝ` for `T : ℝ≥0∞` (finite or `⊤`). -/
def timeIoo (T : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}

/-- Definitional unfolding of `timeIoo`. -/
theorem timeIoo_def (T : ℝ≥0∞) : timeIoo T = {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} := by rfl

@[simp] theorem mem_timeIoo {T : ℝ≥0∞} {t : ℝ} :
    t ∈ timeIoo T ↔ 0 < t ∧ ENNReal.ofReal t < T := by rfl

@[simp] theorem timeIoo_top : timeIoo ⊤ = Ioi 0 := by
  ext t; simp [timeIoo_def, ENNReal.ofReal_lt_top]

@[simp] theorem timeIoo_ofReal {T₀ : ℝ} (hT₀ : 0 < T₀) :
    timeIoo (ENNReal.ofReal T₀) = Ioo 0 T₀ := by
  ext t
  simp only [mem_timeIoo, mem_Ioo, and_congr_right_iff]
  intro _
  exact ENNReal.ofReal_lt_ofReal_iff hT₀

theorem measurableSet_timeIoo (T : ℝ≥0∞) : MeasurableSet (timeIoo T) := by
  rcases eq_or_ne T ⊤ with rfl | hT
  · rw [timeIoo_top]; exact measurableSet_Ioi
  · have hT0 : 0 ≤ T.toReal := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · have hTeq : T = 0 := by
        rw [← ENNReal.ofReal_toReal hT, ← h0, ENNReal.ofReal_zero]
      have : timeIoo T = ∅ := by ext t; simp [hTeq]
      rw [this]; exact MeasurableSet.empty
    · rw [← ENNReal.ofReal_toReal hT, timeIoo_ofReal hpos]
      exact measurableSet_Ioo

theorem timeIoo_subset_Ioi (T : ℝ≥0∞) : timeIoo T ⊆ Ioi 0 := fun _ ht ↦ ht.1

theorem Ioo_subset_timeIoo {T : ℝ≥0∞} {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) :
    Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := by
  intro s hs
  refine ⟨hs.1, ?_⟩
  have h1 : ENNReal.ofReal s < ENNReal.ofReal (t : ℝ) :=
    (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hs.2)).2 hs.2
  rw [ENNReal.ofReal_coe_nnreal] at h1
  exact h1.trans_le ht

theorem timeIoo_eq_Ioo_toReal {T : ℝ≥0∞} (hT0 : 0 < T) (hTfin : T < ⊤) :
    timeIoo T = Ioo 0 T.toReal := by
  have hpos : 0 < T.toReal := ENNReal.toReal_pos hT0.ne' hTfin.ne
  rw [← timeIoo_ofReal hpos, ENNReal.ofReal_toReal hTfin.ne]

/-! ### 2. Kuramoto-Sivashinsky Fourier Symbols and Frequency Decomposition -/

/-- Rescaled integer frequency vector `Λ k = ((2π / L_j) k_j)_j ∈ ℝ^n`. -/
def scaledIntVec {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ (2 * π / L j) * (k j : ℝ)

/-- Definitional unfolding of `scaledIntVec`. -/
theorem scaledIntVec_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    scaledIntVec L k = WithLp.toLp 2 fun j : Fin n ↦ (2 * π / L j) * (k j : ℝ) := by rfl

@[simp] theorem scaledIntVec_apply {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) (j : Fin n) :
    (scaledIntVec L k).ofLp j = (2 * π / L j) * (k j : ℝ) := by rfl

@[simp] theorem scaledIntVec_zero {n : ℕ} (L : Fin n → ℝ) :
    scaledIntVec L (0 : Fin n → ℤ) = 0 := by
  ext j; simp

@[simp] theorem scaledIntVec_add {n : ℕ} (L : Fin n → ℝ) (k m : Fin n → ℤ) :
    scaledIntVec L (k + m) = scaledIntVec L k + scaledIntVec L m := by
  ext j; simp [mul_add]

@[simp] theorem scaledIntVec_sub {n : ℕ} (L : Fin n → ℝ) (k m : Fin n → ℤ) :
    scaledIntVec L (k - m) = scaledIntVec L k - scaledIntVec L m := by
  ext j; simp [mul_sub]

/-- Squared physical frequency norm `|Λ k|^2 = ∑_j (2π / L_j)^2 k_j^2`. -/
def ksFreqSq {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  ∑ j : Fin n, (2 * π / L j) ^ 2 * (k j : ℝ) ^ 2

/-- Definitional unfolding of `ksFreqSq`. -/
theorem ksFreqSq_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksFreqSq L k = ∑ j : Fin n, (2 * π / L j) ^ 2 * (k j : ℝ) ^ 2 := by rfl

/-- Physical frequency norm `|Λ k| = √(∑_j (2π / L_j)^2 k_j^2)`, the symbol of `|D| = √(-Δ)`. -/
def ksFreqNorm {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  ‖scaledIntVec L k‖

/-- Definitional unfolding of `ksFreqNorm`. -/
theorem ksFreqNorm_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksFreqNorm L k = ‖scaledIntVec L k‖ := by rfl

theorem ksFreqNorm_sq {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksFreqNorm L k ^ 2 = ksFreqSq L k := by
  rw [ksFreqNorm_def, EuclideanSpace.norm_sq_eq, ksFreqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scaledIntVec_apply, Real.norm_eq_abs, sq_abs, mul_pow]

theorem ksFreqNorm_nonneg {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    0 ≤ ksFreqNorm L k := by
  rw [ksFreqNorm_def]; exact norm_nonneg _

theorem ksFreqNorm_eq_sqrt {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksFreqNorm L k = √(ksFreqSq L k) := by
  rw [← ksFreqNorm_sq, Real.sqrt_sq (ksFreqNorm_nonneg L k)]

@[simp] theorem ksFreqNorm_zero {n : ℕ} (L : Fin n → ℝ) :
    ksFreqNorm L (0 : Fin n → ℤ) = 0 := by
  simp [ksFreqNorm_def]

theorem ksFreqNorm_triangle {n : ℕ} (L : Fin n → ℝ) (k j : Fin n → ℤ) :
    ksFreqNorm L k ≤ ksFreqNorm L (k - j) + ksFreqNorm L j := by
  have h : scaledIntVec L k = scaledIntVec L (k - j) + scaledIntVec L j := by
    rw [← scaledIntVec_add, sub_add_cancel]
  simpa only [ksFreqNorm_def] using h ▸ norm_add_le (scaledIntVec L (k - j)) (scaledIntVec L j)

theorem ksFreqSq_nonneg {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : 0 ≤ ksFreqSq L k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

@[simp] theorem ksFreqSq_zero {n : ℕ} (L : Fin n → ℝ) : ksFreqSq L (0 : Fin n → ℤ) = 0 := by
  simp [ksFreqSq_def]

/-- Fourier symbol of the Laplacian `σ(Δ)(k) = -∑_j (2π / L_j)^2 k_j^2`. -/
def ksLaplacianSymbol {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ := -ksFreqSq L k

/-- Fourier symbol of the bi-Laplacian `σ(Δ^2)(k) = (∑_j (2π / L_j)^2 k_j^2)^2`. -/
def ksBiLaplacianSymbol {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ := (ksFreqSq L k) ^ 2

/-- Fourier symbol of `Δ^2 + Δ`, namely `σ(Δ^2 + Δ)(k) = |Λ k|^4 - |Λ k|^2`. -/
def ksSymbol {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) : ℝ :=
  ksBiLaplacianSymbol L k + ksLaplacianSymbol L k

theorem ksLaplacianSymbol_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksLaplacianSymbol L k = -ksFreqSq L k := by rfl

theorem ksBiLaplacianSymbol_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksBiLaplacianSymbol L k = (ksFreqSq L k) ^ 2 := by rfl

theorem ksSymbol_def {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksSymbol L k = (ksFreqSq L k) ^ 2 - ksFreqSq L k := by
  simp [ksSymbol, ksBiLaplacianSymbol, ksLaplacianSymbol, sub_eq_add_neg]

@[simp] theorem ksSymbol_zero {n : ℕ} (L : Fin n → ℝ) : ksSymbol L (0 : Fin n → ℤ) = 0 := by
  simp [ksSymbol_def]

theorem ksSymbol_eq_mul_sub_one {n : ℕ} (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksSymbol L k = ksFreqSq L k * (ksFreqSq L k - 1) := by
  rw [ksSymbol_def]; ring

/-- Maximum scaling factor `max_j (2π / L_j)^2` for `n ≥ 1`. -/
def ksScaleMax {n : ℕ} [NeZero n] (L : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin n ↦ (2 * π / L j) ^ 2

/-- Minimum scaling factor `min_j (2π / L_j)^2` for `n ≥ 1`. -/
def ksScaleMin {n : ℕ} [NeZero n] (L : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ (2 * π / L j) ^ 2

/-- Minimum side length `min_j L_j` for `n ≥ 1`. -/
def sideMin {n : ℕ} [NeZero n] (L : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty L

theorem sideMin_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) :
    0 < sideMin L := by
  rw [sideMin, Finset.lt_inf'_iff]; exact fun j _ ↦ hL j

theorem sideMin_le {n : ℕ} [NeZero n] (L : Fin n → ℝ) (j : Fin n) :
    sideMin L ≤ L j := Finset.inf'_le L (Finset.mem_univ j)

theorem ksScaleMax_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) :
    0 < ksScaleMax L := by
  have j0 : Fin n := ⟨0, NeZero.pos n⟩
  have h1 : 0 < (2 * π / L j0) ^ 2 := by have := hL j0; positivity
  exact h1.trans_le (Finset.le_sup' (fun j : Fin n ↦ (2 * π / L j) ^ 2) (Finset.mem_univ j0))

theorem le_ksScaleMax {n : ℕ} [NeZero n] (L : Fin n → ℝ) (j : Fin n) :
    (2 * π / L j) ^ 2 ≤ ksScaleMax L :=
  Finset.le_sup' (fun j : Fin n ↦ (2 * π / L j) ^ 2) (Finset.mem_univ j)

theorem ksScaleMin_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) :
    0 < ksScaleMin L := by
  rw [ksScaleMin, Finset.lt_inf'_iff]
  intro j _; have := hL j; positivity

theorem ksScaleMin_le {n : ℕ} [NeZero n] (L : Fin n → ℝ) (j : Fin n) :
    ksScaleMin L ≤ (2 * π / L j) ^ 2 :=
  Finset.inf'_le (fun j : Fin n ↦ (2 * π / L j) ^ 2) (Finset.mem_univ j)

theorem ksScaleMax_eq_two_pi_div_sideMin_sq {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) : ksScaleMax L = (2 * π / sideMin L) ^ 2 := by
  apply le_antisymm
  · rw [ksScaleMax, Finset.sup'_le_iff]
    intro j _
    have h1 : 2 * π / L j ≤ 2 * π / sideMin L :=
      div_le_div_of_nonneg_left Real.two_pi_pos.le (sideMin_pos hL) (sideMin_le L j)
    exact pow_le_pow_left₀ (by have := hL j; positivity) h1 2
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
    rw [show sideMin L = L j from hj]
    exact le_ksScaleMax L j

theorem ksScaleMin_mul_norm_sq_le_ksFreqSq {n : ℕ} [NeZero n] (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksScaleMin L * ‖intVec k‖ ^ 2 ≤ ksFreqSq L k := by
  rw [norm_intVec_sq, Finset.mul_sum, ksFreqSq_def]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ksScaleMin_le L j) (sq_nonneg _)

theorem ksFreqSq_le_ksScaleMax_mul_norm_sq {n : ℕ} [NeZero n] (L : Fin n → ℝ) (k : Fin n → ℤ) :
    ksFreqSq L k ≤ ksScaleMax L * ‖intVec k‖ ^ 2 := by
  rw [norm_intVec_sq, Finset.mul_sum, ksFreqSq_def]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (le_ksScaleMax L j) (sq_nonneg _)

theorem ksFreqNorm_le_two_pi_div_sideMin_mul_norm {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) (k : Fin n → ℤ) :
    ksFreqNorm L k ≤ (2 * π / sideMin L) * ‖intVec k‖ := by
  have h1 : ksFreqNorm L k ^ 2 ≤ ((2 * π / sideMin L) * ‖intVec k‖) ^ 2 := by
    rw [ksFreqNorm_sq, mul_pow, ← ksScaleMax_eq_two_pi_div_sideMin_sq hL]
    exact ksFreqSq_le_ksScaleMax_mul_norm_sq L k
  have h2 : 0 ≤ (2 * π / sideMin L) * ‖intVec k‖ := by
    have := sideMin_pos hL; positivity
  nlinarith [ksFreqNorm_nonneg L k]

/-- Cauchy-Schwarz bound on the weighted inner product appearing in the bilinear term. -/
theorem norm_sum_scaled_inner_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (k j : Fin n → ℤ) :
    ‖∑ i : Fin n, ((2 * π / L i) ^ 2 : ℂ) * (((k i - j i : ℤ) : ℂ) * (j i : ℂ))‖ ≤
      ksScaleMax L * ‖intVec (k - j)‖ * ‖intVec j‖ := by
  calc
    ‖∑ i : Fin n, ((2 * π / L i) ^ 2 : ℂ) * (((k i - j i : ℤ) : ℂ) * (j i : ℂ))‖
      ≤ ∑ i : Fin n, ‖((2 * π / L i) ^ 2 : ℂ) * (((k i - j i : ℤ) : ℂ) * (j i : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin n, (2 * π / L i) ^ 2 * (|(k i - j i : ℝ)| * |(j i : ℝ)|) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpos : 0 ≤ (2 * π / L i) ^ 2 := by positivity
        rw [norm_mul, norm_mul,
          show ((2 * π / L i) ^ 2 : ℂ) = (((2 * π / L i) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hpos,
          show (((k i - j i : ℤ) : ℂ)) = (((k i - j i : ℝ) : ℂ)) by push_cast; rfl,
          show ((j i : ℤ) : ℂ) = ((j i : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ksScaleMax L * (|(k i - j i : ℝ)| * |(j i : ℝ)|) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (le_ksScaleMax L i) (by positivity)
    _ = ksScaleMax L * ∑ i : Fin n, |(k i - j i : ℝ)| * |(j i : ℝ)| := by
        rw [Finset.mul_sum]
    _ ≤ ksScaleMax L * (√(∑ i : Fin n, |(k i - j i : ℝ)| ^ 2) *
          √(∑ i : Fin n, |(j i : ℝ)| ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (ksScaleMax_pos hL).le
        exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i ↦ |(k i - j i : ℝ)|) (fun i ↦ |(j i : ℝ)|)
    _ = ksScaleMax L * ‖intVec (k - j)‖ * ‖intVec j‖ := by
        have h1 : √(∑ i : Fin n, |(k i - j i : ℝ)| ^ 2) = ‖intVec (k - j)‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (intVec (k - j))), norm_intVec_sq]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
        have h2 : √(∑ i : Fin n, |(j i : ℝ)| ^ 2) = ‖intVec j‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (intVec j)), norm_intVec_sq]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
        rw [h1, h2, mul_assoc]

/-- The finite set of linearly non-decaying nonzero modes `Ω_F = {k ≠ 0 | σ(Δ^2 + Δ)(k) ≤ 0}`. -/
def omegaF {n : ℕ} (L : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {k : Fin n → ℤ | k ≠ 0 ∧ ksSymbol L k ≤ 0}

/-- The infinite set of linearly decaying nonzero modes `Ω_I = {k ≠ 0 | σ(Δ^2 + Δ)(k) > 0}`. -/
def omegaI {n : ℕ} (L : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {k : Fin n → ℤ | k ≠ 0 ∧ 0 < ksSymbol L k}

@[simp] theorem mem_omegaF {n : ℕ} {L : Fin n → ℝ} {k : Fin n → ℤ} :
    k ∈ omegaF L ↔ k ≠ 0 ∧ ksSymbol L k ≤ 0 := by rfl

@[simp] theorem mem_omegaI {n : ℕ} {L : Fin n → ℝ} {k : Fin n → ℤ} :
    k ∈ omegaI L ↔ k ≠ 0 ∧ 0 < ksSymbol L k := by rfl

/-- Case A of Section 2: all spatial periods satisfy `L_j < 2π`. -/
def IsCaseA {n : ℕ} (L : Fin n → ℝ) : Prop := ∀ j : Fin n, L j < 2 * π

theorem isCaseA_def {n : ℕ} (L : Fin n → ℝ) : IsCaseA L ↔ ∀ j : Fin n, L j < 2 * π := by rfl

theorem ksFreqSq_gt_one_of_isCaseA {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (hA : IsCaseA L) {k : Fin n → ℤ} (hk : k ≠ 0) : 1 < ksFreqSq L k := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, k j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  have h1 : (1 : ℝ) ≤ (k j₀ : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ |k j₀| := Int.one_le_abs hj₀
    have hr : (1 : ℝ) ≤ |(k j₀ : ℝ)| := by exact_mod_cast this
    nlinarith [sq_abs (k j₀ : ℝ)]
  have h2 : 1 < (2 * π / L j₀) ^ 2 := by
    have hgt : 1 < 2 * π / L j₀ := (one_lt_div (hL j₀)).2 (hA j₀)
    nlinarith
  have h3 : (2 * π / L j₀) ^ 2 * (k j₀ : ℝ) ^ 2 ≤ ksFreqSq L k :=
    Finset.single_le_sum (f := fun j ↦ (2 * π / L j) ^ 2 * (k j : ℝ) ^ 2)
      (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
  nlinarith

theorem ksSymbol_pos_of_isCaseA {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (hA : IsCaseA L) {k : Fin n → ℤ} (hk : k ≠ 0) : 0 < ksSymbol L k := by
  rw [ksSymbol_eq_mul_sub_one]
  have h := ksFreqSq_gt_one_of_isCaseA hL hA hk
  nlinarith

theorem omegaF_eq_empty_of_isCaseA {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (hA : IsCaseA L) : omegaF L = ∅ := by
  ext k; simp only [mem_omegaF, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun hk ↦ ksSymbol_pos_of_isCaseA hL hA hk

theorem mem_omegaI_of_isCaseA {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    (hA : IsCaseA L) {k : Fin n → ℤ} (hk : k ≠ 0) : k ∈ omegaI L :=
  ⟨hk, ksSymbol_pos_of_isCaseA hL hA hk⟩

private theorem finite_setOf_ksFreqSq_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) (R : ℝ) :
    {k : Fin n → ℤ | ksFreqSq L k ≤ R}.Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Set.toFinite _
  · have : NeZero n := ⟨hn.ne'⟩
    set B : ℕ := ⌈√(max R 0 / ksScaleMin L)⌉₊
    refine (Set.Finite.subset (s := ↑(Fintype.piFinset fun _ : Fin n ↦
        Finset.Icc (-(B : ℤ)) (B : ℤ))) (Finset.finite_toSet _) ?_)
    intro k hk
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have hmin := ksScaleMin_pos hL
    have hsq : ksScaleMin L * ‖intVec k‖ ^ 2 ≤ max R 0 :=
      (ksScaleMin_mul_norm_sq_le_ksFreqSq L k).trans (hk.trans (le_max_left R 0))
    have hkj : (k j : ℝ) ^ 2 ≤ ‖intVec k‖ ^ 2 := by
      rw [norm_intVec_sq]
      exact Finset.single_le_sum (f := fun i : Fin n ↦ (k i : ℝ) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hkj2 : (k j : ℝ) ^ 2 ≤ max R 0 / ksScaleMin L := by
      rw [le_div_iff₀ hmin, mul_comm]; exact (mul_le_mul_of_nonneg_left hkj hmin.le).trans hsq
    have habs : |(k j : ℝ)| ≤ (B : ℝ) := by
      have hsqrt : |(k j : ℝ)| ≤ √(max R 0 / ksScaleMin L) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hkj2
      exact hsqrt.trans (Nat.le_ceil _)
    have hint : |k j| ≤ (B : ℤ) := by exact_mod_cast habs
    exact abs_le.1 hint

/-- The set `Ω_F` of non-decaying nonzero modes is finite (Section 2). -/
theorem omegaF_finite {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) : (omegaF L).Finite := by
  refine (finite_setOf_ksFreqSq_le hL 1).subset ?_
  intro k hk
  have hsym := hk.2
  rw [ksSymbol_eq_mul_sub_one] at hsym
  by_contra hgt
  have hgt' : 1 < ksFreqSq L k := not_le.1 hgt
  have : 0 < ksFreqSq L k * (ksFreqSq L k - 1) := by nlinarith
  linarith

/-- Existence of `M₃ ≥ 0` bounding `|k| ≤ M₃` on `Ω_F` (equation \eqref{M3}). -/
theorem exists_M3 {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) :
    ∃ M₃ : ℝ, 0 ≤ M₃ ∧ ∀ k ∈ omegaF L, ‖intVec k‖ ≤ M₃ := by
  set S : Finset (Fin n → ℤ) := (omegaF_finite hL).toFinset
  by_cases hS : S.Nonempty
  · refine ⟨S.sup' hS (fun k ↦ ‖intVec k‖), ?_, fun k hk ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hS
      exact (norm_nonneg (intVec k₀)).trans (Finset.le_sup' (fun k ↦ ‖intVec k‖) hk₀)
    · exact Finset.le_sup' (fun k ↦ ‖intVec k‖) ((omegaF_finite hL).mem_toFinset.2 hk)
  · refine ⟨0, le_rfl, fun k hk ↦ ?_⟩
    exfalso; exact hS ⟨k, (omegaF_finite hL).mem_toFinset.2 hk⟩

/-- Existence of `M₂ > 0` with `σ(Δ^2 + Δ)(k) > M₂ |k|^4` for all `k ∈ Ω_I`
(equation \eqref{M2}). -/
theorem exists_M2 {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) :
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k := by
  have hfin : (omegaI L ∩ {k | ksFreqSq L k ≤ 2}).Finite :=
    (finite_setOf_ksFreqSq_le hL 2).subset inter_subset_right
  set F : Finset (Fin n → ℤ) := hfin.toFinset
  have hF_pos : ∀ k ∈ F, 0 < 1 - 1 / ksFreqSq L k := by
    intro k hk
    have hmem : k ∈ omegaI L ∧ ksFreqSq L k ≤ 2 := hfin.mem_toFinset.1 hk
    have hsym := hmem.1.2
    rw [ksSymbol_eq_mul_sub_one] at hsym
    have hgt1 : 1 < ksFreqSq L k := by nlinarith [ksFreqSq_nonneg L k]
    rw [sub_pos, div_lt_one (zero_lt_one.trans hgt1)]; exact hgt1
  set c : ℝ := if h : F.Nonempty then min (1 / 2) (F.inf' h fun k ↦ 1 - 1 / ksFreqSq L k)
    else 1 / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    split_ifs with h
    · exact lt_min (by norm_num) ((Finset.lt_inf'_iff h).2 hF_pos)
    · norm_num
  have hc_le : ∀ k ∈ omegaI L, c ≤ 1 - 1 / ksFreqSq L k := by
    intro k hk
    by_cases h2 : ksFreqSq L k ≤ 2
    · have hkF : k ∈ F := hfin.mem_toFinset.2 ⟨hk, h2⟩
      have hne : F.Nonempty := ⟨k, hkF⟩
      simp only [c, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun k ↦ 1 - 1 / ksFreqSq L k) hkF)
    · have h2' : 2 < ksFreqSq L k := not_le.1 h2
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / ksFreqSq L k := by
        have hpos : 0 < ksFreqSq L k := by linarith
        have hinv : 1 / ksFreqSq L k ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) h2'.le
        linarith
      dsimp only [c]
      split_ifs with h
      · exact (min_le_left _ _).trans hhalf
      · exact hhalf
  have hmin := ksScaleMin_pos hL
  refine ⟨(1 / 2) * c * ksScaleMin L ^ 2, by positivity, fun k hk ↦ ?_⟩
  have h1 : 1 < ksFreqSq L k := by
    have hsym := hk.2; rw [ksSymbol_eq_mul_sub_one] at hsym
    nlinarith [ksFreqSq_nonneg L k]
  have hpos : 0 < ksFreqSq L k := zero_lt_one.trans h1
  have hsym_eq : ksSymbol L k = (1 - 1 / ksFreqSq L k) * (ksFreqSq L k) ^ 2 := by
    rw [ksSymbol_def]; field_simp
  have hnorm_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk.1
  have hfreq_ge : ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4 ≤ (ksFreqSq L k) ^ 2 := by
    have hle := ksScaleMin_mul_norm_sq_le_ksFreqSq L k
    calc
      ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4 = (ksScaleMin L * ‖intVec k‖ ^ 2) ^ 2 := by ring
      _ ≤ (ksFreqSq L k) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hge : c * (ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4) ≤ ksSymbol L k := by
    rw [hsym_eq]
    exact mul_le_mul (hc_le k hk) hfreq_ge (by positivity) (by
      have := hc_le k hk; linarith)
  have hlt : (1 / 2) * c * ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4 <
      c * (ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4) := by
    have hpos4 : 0 < c * ksScaleMin L ^ 2 * ‖intVec k‖ ^ 4 := by positivity
    linarith
  exact hlt.trans_le hge

/-- Existence of `M₁ ≥ 1` bounding `e^{-t σ(Δ^2 + Δ)(k)} ≤ M₁` for `t ≤ T` and `k ≠ 0`
(equation \eqref{M1}). In Case A, `M₁ = 1` suffices even for `T = ⊤`. -/
theorem exists_M1 {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (hCase : T < ⊤ ∨ IsCaseA L) :
    ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ, k ≠ 0 →
      Real.exp (-(t : ℝ) * ksSymbol L k) ≤ M₁ := by
  rcases hCase with hTfin | hA
  · refine ⟨Real.exp (T.toReal / 4), Real.one_le_exp (by positivity), fun t ht k _ ↦ ?_⟩
    have ht_le : (t : ℝ) ≤ T.toReal := by
      have := ENNReal.toReal_mono hTfin.ne ht
      simpa using this
    have hsym : -(1 / 4 : ℝ) ≤ ksSymbol L k := by
      rw [ksSymbol_def]; nlinarith [sq_nonneg (ksFreqSq L k - 1 / 2)]
    apply Real.exp_le_exp.2
    nlinarith [t.coe_nonneg]
  · refine ⟨1, le_rfl, fun t _ k hk ↦ ?_⟩
    have hsym := (ksSymbol_pos_of_isCaseA hL hA hk).le
    exact Real.exp_le_one_iff.2 (by nlinarith [t.coe_nonneg])

/-! ### 3. Mean-Zero Projection $\mathbb{P}$ on Periodic Distributions -/

private theorem isTemperateFourier_single_zero {n : ℕ} (c₀ : ℂ) :
    IsTemperateFourier (fun k : Fin n → ℤ ↦ if k = 0 then c₀ else 0) :=
  ⟨‖c₀‖, 0, norm_nonneg _, fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, norm_nonneg]⟩

/-- The mean-zero projection $\mathbb{P} u = u - \hat{u}(0)$ on `PeriodicDist n ℂ`. -/
def meanZeroProj {n : ℕ} (u : PeriodicDist n ℂ) : PeriodicDist n ℂ :=
  u - PeriodicDist.ofFourierCoeffs (fun k ↦ if k = 0 then fourierCoeffDist u 0 else 0)
    (isTemperateFourier_single_zero (fourierCoeffDist u 0))

@[simp] theorem fourierCoeffDist_meanZeroProj {n : ℕ} (u : PeriodicDist n ℂ) (k : Fin n → ℤ) :
    fourierCoeffDist (meanZeroProj u) k = if k = 0 then 0 else fourierCoeffDist u k := by
  simp only [meanZeroProj, fourierCoeffDist_sub]
  rw [fourierCoeffDist_ofFourierCoeffs]
  split_ifs with hk
  · rw [hk, sub_self]
  · simp

theorem fourierCoeffDist_meanZeroProj_zero {n : ℕ} (u : PeriodicDist n ℂ) :
    fourierCoeffDist (meanZeroProj u) 0 = 0 := by simp

theorem fourierCoeffDist_meanZeroProj_of_ne {n : ℕ} (u : PeriodicDist n ℂ) {k : Fin n → ℤ}
    (hk : k ≠ 0) : fourierCoeffDist (meanZeroProj u) k = fourierCoeffDist u k := by
  simp [hk]

@[simp] theorem meanZeroProj_zero {n : ℕ} : meanZeroProj (0 : PeriodicDist n ℂ) = 0 := by
  apply PeriodicDist.ext_fourierCoeff; intro k; simp

theorem meanZeroProj_add {n : ℕ} (u v : PeriodicDist n ℂ) :
    meanZeroProj (u + v) = meanZeroProj u + meanZeroProj v := by
  apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [fourierCoeffDist_add, fourierCoeffDist_meanZeroProj]
  split_ifs <;> simp

theorem meanZeroProj_smul {n : ℕ} (c : ℂ) (u : PeriodicDist n ℂ) :
    meanZeroProj (c • u) = c • meanZeroProj u := by
  apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [fourierCoeffDist_smul, fourierCoeffDist_meanZeroProj]
  split_ifs <;> simp

theorem meanZeroProj_eq_self {n : ℕ} {u : PeriodicDist n ℂ} (hu : fourierCoeffDist u 0 = 0) :
    meanZeroProj u = u := by
  apply PeriodicDist.ext_fourierCoeff; intro k
  simp only [fourierCoeffDist_meanZeroProj]
  split_ifs with hk
  · rw [hk, hu]
  · rfl

@[simp] theorem meanZeroProj_idem {n : ℕ} (u : PeriodicDist n ℂ) :
    meanZeroProj (meanZeroProj u) = meanZeroProj u :=
  meanZeroProj_eq_self (fourierCoeffDist_meanZeroProj_zero u)

/-! ### 4. Weighted Wiener Spaces $Y^m$ and Zero-Mean $Y^m_0$ -/

/-- Strictly positive frequency weight equal to `1` at `k = 0` and `|k|^m` at `k ≠ 0`. -/
def freqWeight {n : ℕ} (m : ℝ) (k : Fin n → ℤ) : ℝ :=
  if k = 0 then 1 else ‖intVec k‖ ^ m

theorem freqWeight_def {n : ℕ} (m : ℝ) (k : Fin n → ℤ) :
    freqWeight m k = if k = 0 then 1 else ‖intVec k‖ ^ m := by rfl

@[simp] theorem freqWeight_zero {n : ℕ} (m : ℝ) : freqWeight m (0 : Fin n → ℤ) = 1 := by
  simp [freqWeight_def]

theorem freqWeight_of_ne_zero {n : ℕ} (m : ℝ) {k : Fin n → ℤ} (hk : k ≠ 0) :
    freqWeight m k = ‖intVec k‖ ^ m := by
  simp [freqWeight_def, hk]

theorem freqWeight_pos {n : ℕ} (m : ℝ) (k : Fin n → ℤ) : 0 < freqWeight m k := by
  rw [freqWeight_def]
  split_ifs with hk
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) m

theorem freqWeight_nonneg {n : ℕ} (m : ℝ) (k : Fin n → ℤ) : 0 ≤ freqWeight m k :=
  (freqWeight_pos m k).le

/-- Membership predicate for the weighted Wiener space `Y^m`:
`|\hat{u}(0)| + ∑_{k ∈ ℤ^n_*} |k|^m |\hat{u}(k)| < ∞`. -/
def MemWiener {n : ℕ} (m : ℝ) (u : PeriodicDist n ℂ) : Prop :=
  Summable fun k : Fin n → ℤ ↦ freqWeight m k * ‖fourierCoeffDist u k‖

theorem memWiener_def {n : ℕ} {m : ℝ} {u : PeriodicDist n ℂ} :
    MemWiener m u ↔ Summable fun k : Fin n → ℤ ↦ freqWeight m k * ‖fourierCoeffDist u k‖ := by
  rfl

/-- The `Y^m` norm `|\hat{u}(0)| + ∑_{k ∈ ℤ^n_*} |k|^m |\hat{u}(k)|`. -/
def wienerNorm {n : ℕ} (m : ℝ) (u : PeriodicDist n ℂ) : ℝ :=
  ∑' k : Fin n → ℤ, freqWeight m k * ‖fourierCoeffDist u k‖

theorem wienerNorm_def {n : ℕ} (m : ℝ) (u : PeriodicDist n ℂ) :
    wienerNorm m u = ∑' k : Fin n → ℤ, freqWeight m k * ‖fourierCoeffDist u k‖ := by rfl

theorem wienerNorm_nonneg {n : ℕ} (m : ℝ) (u : PeriodicDist n ℂ) : 0 ≤ wienerNorm m u :=
  tsum_nonneg fun k ↦ mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _)

theorem MemWiener.zero {n : ℕ} (m : ℝ) : MemWiener m (0 : PeriodicDist n ℂ) := by
  simp [MemWiener]

theorem MemWiener.neg {n : ℕ} {m : ℝ} {u : PeriodicDist n ℂ} (hu : MemWiener m u) :
    MemWiener m (-u) := by
  simpa [MemWiener] using hu

theorem MemWiener.add {n : ℕ} {m : ℝ} {u v : PeriodicDist n ℂ}
    (hu : MemWiener m u) (hv : MemWiener m v) : MemWiener m (u + v) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _))
    (fun k ↦ ?_) (Summable.add hu hv)
  rw [fourierCoeffDist_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (freqWeight_nonneg m k)

theorem MemWiener.sub {n : ℕ} {m : ℝ} {u v : PeriodicDist n ℂ}
    (hu : MemWiener m u) (hv : MemWiener m v) : MemWiener m (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem MemWiener.smul {n : ℕ} {m : ℝ} (c : ℂ) {u : PeriodicDist n ℂ} (hu : MemWiener m u) :
    MemWiener m (c • u) := by
  have h : Summable fun k ↦ ‖c‖ * (freqWeight m k * ‖fourierCoeffDist u k‖) :=
    Summable.mul_left ‖c‖ hu
  refine h.congr fun k ↦ ?_
  simp only [fourierCoeffDist_smul, norm_smul]; ring

theorem MemWiener.meanZeroProj {n : ℕ} {m : ℝ} {u : PeriodicDist n ℂ} (hu : MemWiener m u) :
    MemWiener m (meanZeroProj u) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _))
    (fun k ↦ ?_) hu
  simp only [fourierCoeffDist_meanZeroProj]
  split_ifs
  · simp [mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _)]
  · exact le_rfl

/-- The zero-mean weighted Wiener Banach space $Y^m_0(\mathbb{T}^n)$. -/
@[ext]
structure ZeroMeanWiener (n : ℕ) (m : ℝ) where
  /-- The underlying periodic distribution. -/
  toDist : PeriodicDist n ℂ
  /-- Vanishing of the zero-frequency mode. -/
  mean_zero : fourierCoeffDist toDist 0 = 0
  /-- Summability of `freqWeight m k * ‖fourierCoeffDist toDist k‖`. -/
  mem_wiener : MemWiener m toDist

namespace ZeroMeanWiener

variable {n : ℕ} {m : ℝ}

/-- Zero element of `ZeroMeanWiener n m`. -/
instance instZero : Zero (ZeroMeanWiener n m) := ⟨⟨0, rfl, .zero m⟩⟩
/-- Addition on `ZeroMeanWiener n m`. -/
instance instAdd : Add (ZeroMeanWiener n m) :=
  ⟨fun f g ↦ ⟨f.toDist + g.toDist, by simp [f.mean_zero, g.mean_zero],
    f.mem_wiener.add g.mem_wiener⟩⟩
/-- Negation on `ZeroMeanWiener n m`. -/
instance instNeg : Neg (ZeroMeanWiener n m) :=
  ⟨fun f ↦ ⟨-f.toDist, by simp [f.mean_zero], f.mem_wiener.neg⟩⟩
/-- Subtraction on `ZeroMeanWiener n m`. -/
instance instSub : Sub (ZeroMeanWiener n m) :=
  ⟨fun f g ↦ ⟨f.toDist - g.toDist, by simp [f.mean_zero, g.mean_zero],
    f.mem_wiener.sub g.mem_wiener⟩⟩
/-- Complex scalar multiplication on `ZeroMeanWiener n m`. -/
instance instSMulComplex : SMul ℂ (ZeroMeanWiener n m) :=
  ⟨fun c f ↦ ⟨c • f.toDist, by simp [f.mean_zero], f.mem_wiener.smul c⟩⟩

@[simp] theorem toDist_zero : (0 : ZeroMeanWiener n m).toDist = 0 := by rfl
@[simp] theorem toDist_add (f g : ZeroMeanWiener n m) :
    (f + g).toDist = f.toDist + g.toDist := by rfl
@[simp] theorem toDist_neg (f : ZeroMeanWiener n m) : (-f).toDist = -f.toDist := by rfl
@[simp] theorem toDist_sub (f g : ZeroMeanWiener n m) :
    (f - g).toDist = f.toDist - g.toDist := by rfl
@[simp] theorem toDist_smul (c : ℂ) (f : ZeroMeanWiener n m) :
    (c • f).toDist = c • f.toDist := by rfl

/-- Additive commutative group structure on `ZeroMeanWiener n m`. -/
instance instAddCommGroup : AddCommGroup (ZeroMeanWiener n m) where
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Complex module structure on `ZeroMeanWiener n m`. -/
instance instModuleComplex : Module ℂ (ZeroMeanWiener n m) where
  one_smul f := by ext1; exact one_smul ℂ f.toDist
  mul_smul c₁ c₂ f := by ext1; exact mul_smul c₁ c₂ f.toDist
  smul_zero c := by ext1; exact smul_zero c
  smul_add c f g := by ext1; exact smul_add c f.toDist g.toDist
  add_smul c₁ c₂ f := by ext1; exact add_smul c₁ c₂ f.toDist
  zero_smul f := by ext1; exact zero_smul ℂ f.toDist

/-- Norm on `ZeroMeanWiener n m`. -/
instance instNorm : Norm (ZeroMeanWiener n m) where
  norm f := wienerNorm m f.toDist

theorem norm_def (f : ZeroMeanWiener n m) :
    ‖f‖ = ∑' k : Fin n → ℤ, freqWeight m k * ‖fourierCoeffDist f.toDist k‖ := by rfl

theorem norm_eq_wienerNorm (f : ZeroMeanWiener n m) : ‖f‖ = wienerNorm m f.toDist := by rfl

theorem freqWeight_mul_norm_le_norm (f : ZeroMeanWiener n m) (k : Fin n → ℤ) :
    freqWeight m k * ‖fourierCoeffDist f.toDist k‖ ≤ ‖f‖ :=
  f.mem_wiener.le_tsum k fun j _ ↦ mul_nonneg (freqWeight_nonneg m j) (norm_nonneg _)

theorem rpow_mul_norm_le_norm (f : ZeroMeanWiener n m) {k : Fin n → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ^ m * ‖fourierCoeffDist f.toDist k‖ ≤ ‖f‖ := by
  simpa [freqWeight_of_ne_zero m hk] using freqWeight_mul_norm_le_norm f k

protected theorem normedSpaceCore : NormedSpace.Core ℂ (ZeroMeanWiener n m) where
  norm_nonneg f := wienerNorm_nonneg m f.toDist
  norm_eq_zero_iff f := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [norm_def]⟩
    ext1; apply PeriodicDist.ext_fourierCoeff; intro k
    have hle := freqWeight_mul_norm_le_norm f k
    rw [h] at hle
    have h0 : ‖fourierCoeffDist f.toDist k‖ = 0 := by
      have hpos := freqWeight_pos m k
      nlinarith [norm_nonneg (fourierCoeffDist f.toDist k)]
    exact norm_eq_zero.1 h0
  norm_smul c f := by
    rw [norm_def, norm_def, ← tsum_mul_left]
    congr 1; ext k; simp only [toDist_smul, fourierCoeffDist_smul, norm_smul]; ring
  norm_triangle f g := by
    have hf : Summable fun k ↦ freqWeight m k * ‖fourierCoeffDist f.toDist k‖ := f.mem_wiener
    have hg : Summable fun k ↦ freqWeight m k * ‖fourierCoeffDist g.toDist k‖ := g.mem_wiener
    have hfg : Summable fun k ↦ freqWeight m k * ‖fourierCoeffDist (f + g).toDist k‖ :=
      (f + g).mem_wiener
    rw [norm_def, norm_def, norm_def, ← hf.tsum_add hg]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hfg (hf.add hg)
    simp only [toDist_add, fourierCoeffDist_add]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (freqWeight_nonneg m k)

/-- Normed additive commutative group structure on `ZeroMeanWiener n m`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (ZeroMeanWiener n m) :=
  .ofCore ZeroMeanWiener.normedSpaceCore

/-- Complex normed space structure on `ZeroMeanWiener n m`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (ZeroMeanWiener n m) :=
  .ofCore ZeroMeanWiener.normedSpaceCore

/-- Fourier synthesis into `ZeroMeanWiener n m` from summable weighted zero-mean coefficients. -/
def ofSummableCoeffs (c : (Fin n → ℤ) → ℂ) (hc0 : c 0 = 0)
    (hc : Summable fun k : Fin n → ℤ ↦ freqWeight m k * ‖c k‖) : ZeroMeanWiener n m where
  toDist := PeriodicDist.ofFourierCoeffs c (isTemperateFourier_of_rpow_norm_le
    (a := m) (M := ∑' k, freqWeight m k * ‖c k‖) fun k hk ↦ by
      simpa [freqWeight_of_ne_zero m hk] using
        hc.le_tsum k fun j _ ↦ mul_nonneg (freqWeight_nonneg m j) (norm_nonneg _))
  mean_zero := by simp [fourierCoeffDist_ofFourierCoeffs, hc0]
  mem_wiener := by simpa [MemWiener, fourierCoeffDist_ofFourierCoeffs] using hc

@[simp] theorem fourierCoeffDist_ofSummableCoeffs (c : (Fin n → ℤ) → ℂ) (hc0 : c 0 = 0)
    (hc : Summable fun k : Fin n → ℤ ↦ freqWeight m k * ‖c k‖) (k : Fin n → ℤ) :
    fourierCoeffDist (ofSummableCoeffs c hc0 hc).toDist k = c k := by
  simp [ofSummableCoeffs]

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun j ↦ ∑ i ∈ s, f i j) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Banach completeness of `ZeroMeanWiener n m`. -/
instance instCompleteSpace : CompleteSpace (ZeroMeanWiener n m) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_k : ∀ k : Fin n → ℤ, CauchySeq fun j ↦ fourierCoeffDist (u j).toDist k := by
    intro k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (freqWeight m k * ε) (mul_pos (freqWeight_pos m k) hε)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    have h1 := freqWeight_mul_norm_le_norm (u a - u b) k
    have h2 : ‖u a - u b‖ < freqWeight m k * ε := by simpa [dist_eq_norm] using hN a ha b hb
    have h3 : freqWeight m k * ‖fourierCoeffDist (u a).toDist k -
        fourierCoeffDist (u b).toDist k‖ < freqWeight m k * ε := by
      simpa [fourierCoeffDist_sub] using h1.trans_lt h2
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left h3 (freqWeight_nonneg m k)
  choose c hc using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy_k k)
  have hc0 : c 0 = 0 := tendsto_nhds_unique (hc 0) (by simp [(u _).mean_zero])
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j, ‖u j‖ ≤ M := by
    obtain ⟨M, hM⟩ := hu.isBounded_range.subset_closedBall (0 : ZeroMeanWiener n m)
    exact ⟨M, fun j ↦ by simpa [dist_eq_norm, sub_zero] using hM ⟨j, rfl⟩⟩
  have hsum_c : Summable fun k : Fin n → ℤ ↦ freqWeight m k * ‖c k‖ := by
    refine summable_of_sum_le (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _))
      (c := max M 0) fun s ↦ ?_
    have htend : Tendsto (fun j ↦ ∑ k ∈ s, freqWeight m k * ‖fourierCoeffDist (u j).toDist k‖)
        atTop (𝓝 (∑ k ∈ s, freqWeight m k * ‖c k‖)) :=
      tendsto_finset_sum_real s fun k _ ↦ ((hc k).norm.const_mul (freqWeight m k))
    refine le_of_tendsto htend (Eventually.of_forall fun j ↦ ?_)
    exact ((u j).mem_wiener.sum_le_tsum s fun k _ ↦
      mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _)).trans ((hM j).trans (le_max_left M 0))
  set Llim : ZeroMeanWiener n m := ofSummableCoeffs c hc0 hsum_c
  refine ⟨Llim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun a ha ↦ ?_⟩
  have hle : ‖u a - Llim‖ ≤ ε / 2 := by
    rw [norm_def]
    refine Real.tsum_le_of_sum_le (fun k ↦ mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _))
      fun s ↦ ?_
    have htend : Tendsto (fun b ↦ ∑ k ∈ s, freqWeight m k *
          ‖fourierCoeffDist (u a).toDist k - fourierCoeffDist (u b).toDist k‖)
        atTop (𝓝 (∑ k ∈ s, freqWeight m k *
          ‖fourierCoeffDist (u a).toDist k - c k‖)) :=
      tendsto_finset_sum_real s fun k _ ↦
        ((tendsto_const_nhds.sub (hc k)).norm.const_mul (freqWeight m k))
    have hsub_eq : ∀ k, fourierCoeffDist (u a - Llim).toDist k =
        fourierCoeffDist (u a).toDist k - c k := fun k ↦ by
      simp [Llim, fourierCoeffDist_sub]
    simp_rw [hsub_eq]
    refine le_of_tendsto htend (eventually_atTop.2 ⟨N, fun b hb ↦ ?_⟩)
    have h1 : ∑ k ∈ s, freqWeight m k *
        ‖fourierCoeffDist (u a - u b).toDist k‖ ≤ ‖u a - u b‖ :=
      (u a - u b).mem_wiener.sum_le_tsum s fun k _ ↦
        mul_nonneg (freqWeight_nonneg m k) (norm_nonneg _)
    have h2 : ‖u a - u b‖ ≤ ε / 2 := (dist_eq_norm (u a) (u b) ▸ hN a ha b hb).le
    simpa [fourierCoeffDist_sub] using h1.trans h2
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end ZeroMeanWiener

/-! ### 5. Lemma 1: Bilinear Banach Fixed-Point Theorem -/

/-- **Lemma 1** (`\label{fixedpoint}` in `arXiv:2308.08078`, citing Cannone 1995 Lemma 1.2.6):
Let `(X, ‖·‖)` be a Banach space, `B : X →L[𝕜] X →L[𝕜] X` a continuous bilinear operator, and
`η > 0` with `‖B‖ ≤ η`. For any `x₀ ∈ X` with `4 η ‖x₀‖ < 1`, there exists a unique `x ∈ X`
solving `x = x₀ + B x x` with `‖x‖ < 1 / (2 η)`; moreover `‖x‖ ≤ 2 ‖x₀‖`. -/
theorem bilinear_fixed_point {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (B : X →L[𝕜] X →L[𝕜] X) {η : ℝ} (hη : 0 < η) (hB : ‖B‖ ≤ η)
    (x₀ : X) (hx₀ : 4 * η * ‖x₀‖ < 1) :
    (∃! x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η)) ∧
      ∃ x : X, x = x₀ + B x x ∧ ‖x‖ < 1 / (2 * η) ∧ ‖x‖ ≤ 2 * ‖x₀‖ := by
  set x : X := B.bilinearFixedPoint hη hB x₀ hx₀
  have hfix : x = x₀ + B x x := B.bilinearFixedPoint_eq hη hB x₀ hx₀
  have hlt : ‖x‖ < 1 / (2 * η) := B.norm_bilinearFixedPoint_lt hη hB x₀ hx₀
  have hle : ‖x‖ ≤ 2 * ‖x₀‖ := B.norm_bilinearFixedPoint_le hη hB x₀ hx₀
  exact ⟨⟨x, ⟨hfix, hlt⟩, fun y hy ↦ B.eq_bilinearFixedPoint_of_norm_lt hη hB hx₀ hy.1 hy.2⟩,
    ⟨x, hfix, hlt, hle⟩⟩

/-! ### 6. Unified Exponential Weight Structure `KSWeight` -/

/-- An admissible nonnegative Fourier weight `w(t, k)` for the weighted Kuramoto-Sivashinsky
mild formulation on `[0, T]`, unifying the unweighted existence proofs (`w = 0`, Sections 3--4)
and the exponentially weighted analyticity proofs (`g(t) = a t^{1/4}` and `g(t) = b t`,
Section 5). -/
structure KSWeight {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞) where
  /-- The nonnegative Fourier weight `w(t, k)`. -/
  w : NNReal → (Fin n → ℤ) → ℝ
  /-- The weight vanishes at `t = 0`. -/
  w_zero : ∀ k, w 0 k = 0
  /-- Nonnegativity of `w(t, k)`. -/
  w_nonneg : ∀ t k, 0 ≤ w t k
  /-- Subadditivity in frequency `w(s, k) ≤ w(s, k - j) + w(s, j)`. -/
  w_subadd : ∀ s k j, w s k ≤ w s (k - j) + w s j
  /-- Measurability of `t ↦ w(t, k)` for each mode `k`. -/
  w_measurable : ∀ k, Measurable fun t : ℝ ↦ w t.toNNReal k
  /-- Uniform kernel bound constant `C₁ > 0` for `0 ≤ s ≤ t ≤ T` and `k ≠ 0`. -/
  C₁ : ℝ
  /-- Positivity of `C₁`. -/
  C₁_pos : 0 < C₁
  /-- Uniform bound `exp(w(t, k) - w(s, k) - (t - s) σ(Δ^2 + Δ)(k)) ≤ C₁`. -/
  exp_bound : ∀ {s t : NNReal}, s ≤ t → (t : ℝ≥0∞) ≤ T → ∀ k ≠ 0,
    Real.exp (w t k - w s k - ((t : ℝ) - s) * ksSymbol L k) ≤ C₁
  /-- Additive constant `C₂ ≥ 0` in the `Ω_I` decay estimate. -/
  C₂ : ℝ
  /-- Nonnegativity of `C₂`. -/
  C₂_nonneg : 0 ≤ C₂
  /-- Fourth-order parabolic damping rate `δ > 0` on `Ω_I`. -/
  δ : ℝ
  /-- Positivity of `δ`. -/
  δ_pos : 0 < δ
  /-- Parabolic decay estimate on `Ω_I`:
  `w(t, k) - w(s, k) - (t - s) σ(Δ^2 + Δ)(k) ≤ C₂ - δ (t - s) |k|^4`. -/
  decay_omegaI : ∀ {s t : NNReal}, s ≤ t → (t : ℝ≥0∞) ≤ T → ∀ k ∈ omegaI L,
    w t k - w s k - ((t : ℝ) - s) * ksSymbol L k ≤ C₂ - δ * ((t : ℝ) - s) * ‖intVec k‖ ^ 4

namespace KSWeight

/-- Exponential bound on `Ω_I` derived from `decay_omegaI`. -/
theorem exp_decay_omegaI {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    {s t : NNReal} (hst : s ≤ t) (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    Real.exp (W.w t k - W.w s k - ((t : ℝ) - s) * ksSymbol L k) ≤
      Real.exp W.C₂ * Real.exp (-W.δ * ((t : ℝ) - s) * ‖intVec k‖ ^ 4) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h := W.decay_omegaI hst ht k hk
  linarith

/-- Linear-semigroup bound `exp(w(t, k) - t σ(Δ^2 + Δ)(k)) ≤ C₁` (setting `s = 0`). -/
theorem exp_lin_bound {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ≠ 0) :
    Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) ≤ W.C₁ := by
  simpa [W.w_zero k] using W.exp_bound (bot_le : (0 : NNReal) ≤ t) ht k hk

/-- Linear-semigroup decay on `Ω_I` (setting `s = 0`). -/
theorem exp_lin_decay_omegaI {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ∈ omegaI L) :
    Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) ≤
      Real.exp W.C₂ * Real.exp (-W.δ * (t : ℝ) * ‖intVec k‖ ^ 4) := by
  simpa [W.w_zero k] using W.exp_decay_omegaI (bot_le : (0 : NNReal) ≤ t) ht hk

/-- The unweighted (`w ≡ 0`) `KSWeight` instance for Sections 3 and 4, using constants `M₁` and
`M₂` from \eqref{M1} and \eqref{M2}. -/
def unweighted {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    {M₁ M₂ : ℝ} (hM₁_pos : 0 < M₁)
    (hM₁ : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k ≠ 0, Real.exp (-(t : ℝ) * ksSymbol L k) ≤ M₁)
    (hM₂_pos : 0 < M₂) (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k) :
    KSWeight L T where
  w _ _ := 0
  w_zero _ := rfl
  w_nonneg _ _ := le_rfl
  w_subadd _ _ _ := by norm_num
  w_measurable _ := measurable_const
  C₁ := M₁
  C₁_pos := hM₁_pos
  exp_bound := fun {s t} hst ht k hk ↦ by
    have hts : ((t - s : NNReal) : ℝ≥0∞) ≤ T := (ENNReal.coe_le_coe.2 tsub_le_self).trans ht
    have hsub : ((t - s : NNReal) : ℝ) = (t : ℝ) - s := NNReal.coe_sub hst
    have h := hM₁ (t - s) hts k hk
    rw [hsub] at h
    convert h using 2
    ring
  C₂ := 0
  C₂_nonneg := le_rfl
  δ := M₂
  δ_pos := hM₂_pos
  decay_omegaI := fun {s t} hst _ k hk ↦ by
    have hts : 0 ≤ (t : ℝ) - s := sub_nonneg.2 hst
    have hlt := (hM₂ k hk).le
    simp only [sub_self, zero_sub]
    nlinarith

@[simp] theorem unweighted_w {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞}
    {M₁ M₂ : ℝ} (hM₁_pos : 0 < M₁)
    (hM₁ : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k ≠ 0, Real.exp (-(t : ℝ) * ksSymbol L k) ≤ M₁)
    (hM₂_pos : 0 < M₂) (hM₂ : ∀ k ∈ omegaI L, M₂ * ‖intVec k‖ ^ 4 < ksSymbol L k)
    (t : NNReal) (k : Fin n → ℤ) :
    (unweighted hM₁_pos hM₁ hM₂_pos hM₂).w t k = 0 := by rfl

end KSWeight

end Papers.arxiv_2308_08078
