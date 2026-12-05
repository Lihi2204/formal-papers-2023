module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.Defs
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Point-Source Reconstruction Algorithms, Superposition, and Slepian Conditioning

This module formalizes the algorithmic and limited-angle conditioning components of Section 2
(`sec:reconstructions`) of Kaltenbacher & Rundell (`arXiv:2303.09796`, `BB16.tex` lines 206–287
and `reconstructions.tex` lines 1–245):

1. **Algorithm PDAP (`PDAPState`, `pdapResidualFunctional`)**: active point-source support and
   weights `(S_1, …, S_n, λ_1, …, λ_n)` and least-squares step-3 objective
   `j(λ⃗) = ‖∑_{k=1}^n λ_k F(δ_{S_k}) - g‖²` (`BB16.tex`, lines 213–220).
2. **Equivalent-Disc Clustering (`mergeDiscPair`, `clusterTotalWeight`, `clusterCentroid`)**:
   nonempty-intersection cluster merging and weight-averaged centroid initialization for step 3 of
   Algorithms 0 and 1 (`BB16.tex`, lines 241–259, 280–286).
3. **Fundamental-Solution Decomposition (`helmholtz_superposition_pde`,
   `helmholtz_superposition_impedance`)**: interior PDE and impedance-boundary superposition
   `u = u^{ℝ²} + u^d` (`reconstructions.tex`, lines 3–15).
4. **Slepian's Partial-Data Conditioning Exponent (`slepianConditionExponent_nonneg`,
   `slepianConditionExponent_pos`)**: nonnegativity and strict positivity of
   `γ(α) = log((√2 + √(1 + cos α)) / (√2 - √(1 + cos α)))` for `α ∈ (0, 2π)` (`reconstructions.tex`,
   Eq. (13)).
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

namespace Papers.arxiv_2303_09796

public section

/-- Active point-source state `(S_1, …, S_n)` and weights `(λ_1, …, λ_n)` in Algorithm PDAP
(`BB16.tex`, lines 213–220). -/
structure PDAPState (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Active point-source locations `S_k ∈ Ω`. -/
  support : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Real point-source weights `λ_k ∈ ℝ`. -/
  weights : Fin n → ℝ
  support_mem : ∀ k : Fin n, support k ∈ Ω

/-- Least-squares objective `j(λ⃗) = ‖∑_{k=1}^n λ_k F(δ_{S_k}) - g‖²` minimized over `λ⃗ ∈ ℝⁿ`
in step 3 of Algorithm PDAP (`BB16.tex`, line 218). -/
noncomputable def pdapResidualFunctional {d n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [Module ℝ Y]
    (F_point : EuclideanSpace ℝ (Fin d) → Y) (g : Y)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (lam : Fin n → ℝ) : ℝ :=
  ‖(∑ k : Fin n, lam k • F_point (S k)) - g‖ ^ 2

@[simp]
theorem pdapResidualFunctional_apply {d n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [Module ℝ Y]
    (F_point : EuclideanSpace ℝ (Fin d) → Y) (g : Y)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (lam : Fin n → ℝ) :
    pdapResidualFunctional F_point g S lam =
      ‖(∑ k : Fin n, lam k • F_point (S k)) - g‖ ^ 2 := by
  simp [pdapResidualFunctional]

theorem pdapResidualFunctional_nonneg {d n : ℕ} {Y : Type*}
    [SeminormedAddCommGroup Y] [Module ℝ Y]
    (F_point : EuclideanSpace ℝ (Fin d) → Y) (g : Y)
    (S : Fin n → EuclideanSpace ℝ (Fin d)) (lam : Fin n → ℝ) :
    0 ≤ pdapResidualFunctional F_point g S lam :=
  sq_nonneg _

/-- Disc-merging adjacency predicate in step 2 of Algorithms 0 and 1 (`BB16.tex`, lines 242, 281):
two equivalent balls belong to the same object cluster when their intersection is nonempty. -/
def mergeDiscPair {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) : Prop :=
  (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂).Nonempty

theorem mergeDiscPair_iff {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (r₁ r₂ : ℝ) :
    mergeDiscPair x₁ x₂ r₁ r₂ ↔ (Metric.ball x₁ r₁ ∩ Metric.ball x₂ r₂).Nonempty :=
  Iff.rfl

theorem mergeDiscPair_symm {d : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ : ℝ}
    (h : mergeDiscPair x₁ x₂ r₁ r₂) : mergeDiscPair x₂ x₁ r₂ r₁ := by
  simpa [mergeDiscPair, inter_comm] using h

/-- Total weight `∑_{j ∈ C} λ_j` of a cluster `C` of equivalent discs in step 2 of Algorithms 0
and 1 (`BB16.tex`, lines 259, 286). -/
def clusterTotalWeight {n : ℕ} (C : Finset (Fin n)) (lam : Fin n → ℝ) : ℝ :=
  ∑ j ∈ C, lam j

theorem clusterTotalWeight_def {n : ℕ} (C : Finset (Fin n)) (lam : Fin n → ℝ) :
    clusterTotalWeight C lam = ∑ j ∈ C, lam j := by
  simp [clusterTotalWeight]

/-- Weight-averaged centroid `(∑_{j ∈ C} λ_j S_j) / (∑_{j ∈ C} λ_j)` used as the initial center
for the `ℓ`-th object in step 3 of Algorithms 0 and 1 (`BB16.tex`, lines 259, 286). -/
noncomputable def clusterCentroid {d n : ℕ} (C : Finset (Fin n)) (lam : Fin n → ℝ)
    (center : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (clusterTotalWeight C lam)⁻¹ • ∑ j ∈ C, lam j • center j

theorem clusterCentroid_def {d n : ℕ} (C : Finset (Fin n)) (lam : Fin n → ℝ)
    (center : Fin n → EuclideanSpace ℝ (Fin d)) :
    clusterCentroid C lam center =
      (clusterTotalWeight C lam)⁻¹ • ∑ j ∈ C, lam j • center j := by
  simp [clusterCentroid]

/-- **Fundamental-solution interior superposition** (`reconstructions.tex`, lines 3–15):
if `u_free` solves `(Δ + κ̃²) u_free = f` and `u_corr` solves the homogeneous Helmholtz equation
`(Δ + κ̃²) u_corr = 0` at `x`, then `u = u_free + u_corr` solves `(Δ + κ̃²) u = f` at `x`. -/
theorem helmholtz_superposition_pde {d : ℕ}
    {u_free u_corr f : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hfree_cd : ContDiffAt ℝ 2 u_free x) (hcorr_cd : ContDiffAt ℝ 2 u_corr x)
    (κ : ℝ)
    (hfree : Laplacian.laplacian u_free x + (κ : ℂ) ^ 2 * u_free x = f x)
    (hcorr : Laplacian.laplacian u_corr x + (κ : ℂ) ^ 2 * u_corr x = 0) :
    Laplacian.laplacian (u_free + u_corr) x + (κ : ℂ) ^ 2 * (u_free + u_corr) x = f x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u_free) x :=
    (hfree_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fderiv ℝ u_corr) x :=
    (hcorr_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (u_free + u_corr) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u_free y + fderiv ℝ u_corr y := by
    filter_upwards [(hfree_cd.eventually (by norm_num)),
      (hcorr_cd.eventually (by norm_num))] with y hy1 hy2
    exact fderiv_add (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  have hadd : Laplacian.laplacian (u_free + u_corr) x =
      Laplacian.laplacian u_free x + Laplacian.laplacian u_corr x := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _)
          ((h1.add h2).congr_of_eventuallyEq hev),
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _) h1,
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ _) h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_i : (fun y ↦ fderiv ℝ (u_free + u_corr) y (stdOrthonormalBasis ℝ _ i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ u_free y (stdOrthonormalBasis ℝ _ i) +
          fderiv ℝ u_corr y (stdOrthonormalBasis ℝ _ i) :=
      hev.mono fun y hy ↦ by simp [hy]
    rw [hev_i.fderiv_eq, fderiv_fun_add (h1.clm_apply (differentiableAt_const _))
      (h2.clm_apply (differentiableAt_const _)), add_apply]
  simp only [Pi.add_apply, hadd]
  linear_combination hfree + hcorr

/-- **Fundamental-solution impedance boundary cancellation** (`reconstructions.tex`, lines 11–15):
if `∂_ν u_corr + i κ̃ u_corr = -(∂_ν u_free + i κ̃ u_free)` at `x`, then `u = u_free + u_corr`
satisfies the homogeneous impedance boundary condition `∂_ν u + i κ̃ u = 0` at `x`. -/
theorem helmholtz_superposition_impedance {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u_free u_corr : EuclideanSpace ℝ (Fin d) → ℂ} {x : EuclideanSpace ℝ (Fin d)}
    (hfree_d : DifferentiableAt ℝ u_free x) (hcorr_d : DifferentiableAt ℝ u_corr x)
    (κ : ℝ)
    (hbc : normalDerivComplex Ω u_corr x + Complex.I * (κ : ℂ) * u_corr x =
      -(normalDerivComplex Ω u_free x + Complex.I * (κ : ℂ) * u_free x)) :
    normalDerivComplex Ω (u_free + u_corr) x +
      Complex.I * (κ : ℂ) * (u_free + u_corr) x = 0 := by
  have hfd : normalDerivComplex Ω (u_free + u_corr) x =
      normalDerivComplex Ω u_free x + normalDerivComplex Ω u_corr x := by
    simp only [normalDerivComplex_def, fderiv_add hfree_d hcorr_d, add_apply]
  simp only [Pi.add_apply, hfd]
  linear_combination hbc

private lemma cos_lt_one_of_Ioo_two_pi {α : ℝ} (hα₀ : 0 < α) (hα₂π : α < 2 * Real.pi) :
    Real.cos α < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one α) fun heq ↦ ?_
  have hcos_eq : Real.cos α = Real.cos 0 := by rw [Real.cos_zero, heq]
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_eq
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [Real.pi_pos]
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.pi_pos]
  · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      nlinarith [Real.pi_pos]
    · simp at hk; linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.pi_pos]

/-- Nonnegativity of Slepian's conditioning exponent `γ(α) ≥ 0` for all `α ∈ (0, 2π)`
(`reconstructions.tex`, Eq. (13)). -/
theorem slepianConditionExponent_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₂π : α < 2 * Real.pi) :
    0 ≤ slepianConditionExponent α := by
  have hcos_lt := cos_lt_one_of_Ioo_two_pi hα₀ hα₂π
  have hcos_ge := Real.neg_one_le_cos α
  have hs_nn : 0 ≤ Real.sqrt (1 + Real.cos α) := Real.sqrt_nonneg _
  have hs_lt : Real.sqrt (1 + Real.cos α) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hden_pos : 0 < Real.sqrt 2 - Real.sqrt (1 + Real.cos α) := sub_pos.mpr hs_lt
  rw [slepianConditionExponent_def]
  refine Real.log_nonneg ?_
  rw [one_le_div hden_pos]
  linarith

/-- Strict positivity of Slepian's conditioning exponent `γ(α) > 0` for all `α ∈ (0, 2π) \ {π}`
(`reconstructions.tex`, Eq. (13)). -/
theorem slepianConditionExponent_pos {α : ℝ} (hα₀ : 0 < α) (hα₂π : α < 2 * Real.pi)
    (hαπ : α ≠ Real.pi) :
    0 < slepianConditionExponent α := by
  have hcos_lt := cos_lt_one_of_Ioo_two_pi hα₀ hα₂π
  have hcos_gt : -1 < Real.cos α := by
    refine lt_of_le_of_ne (Real.neg_one_le_cos α) fun heq ↦ hαπ ?_
    have hcos_eq : Real.cos α = Real.cos Real.pi := by rw [Real.cos_pi, ← heq]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_eq
    · rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [Real.pi_pos]
      · simp at hk; exact hk.symm
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [Real.pi_pos]
    · rcases le_or_gt k 0 with hk0 | hk_pos
      · have h1 : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
        have h2 : 2 * (k : ℝ) * Real.pi ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two h1)
            Real.pi_pos.le
        linarith
      · rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
        · simp at hk; linarith
        · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith [Real.pi_pos]
  have hs_pos : 0 < Real.sqrt (1 + Real.cos α) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : Real.sqrt (1 + Real.cos α) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hden_pos : 0 < Real.sqrt 2 - Real.sqrt (1 + Real.cos α) := sub_pos.mpr hs_lt
  rw [slepianConditionExponent_def]
  refine Real.log_pos ?_
  rw [one_lt_div hden_pos]
  linarith

end

end Papers.arxiv_2303_09796
