module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Michael J. Carley, "A Fast Multipole Method for axisymmetric
domains", arXiv:2301.01179 (2023), https://arxiv.org/abs/2301.01179v1. Original
paper copyright (c) 2023 Michael J. Carley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01179.Derivatives

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.ParameterSeries

/-!
# Convergent Trivariate Taylor Series and Geometric Error Bounds for Modal Green's Functions

This module formalizes the trivariate Taylor expansion (, lines
1028–1037) of Michael J. Carley, "A Fast Multipole Method for axisymmetric domains"
(`arXiv:2301.01179`), together with mean-value remainder bounds on segments in `greensDomain`,
complex analyticity of the affine modal Green's slice, pointwise convergence of the trivariate
Taylor series on a mode-uniform neighborhood of every point in `greensDomain`, and a uniform
geometric Taylor truncation bound for well-separated FMM box pairs.

## Main declarations

* `Papers.arxiv_2301_01179.trivariateTaylorReal`,
  `Papers.arxiv_2301_01179.trivariateTaylorHomog`,
  `Papers.arxiv_2301_01179.trivariateTaylorReal_eq_sum_trivariateTaylorHomog`: truncated
  trivariate Taylor polynomials and their total-degree homogeneous decomposition.
* `Papers.arxiv_2301_01179.iteratedDeriv_modalGreensVec_slice`,
  `Papers.arxiv_2301_01179.iteratedDeriv_modalGreensVec_slice_div_factorial`: exact
  identification of iterated directional derivatives along affine slices in `greensDomain` with
  homogeneous trivariate Taylor polynomials in `gnbar`.
* `Papers.arxiv_2301_01179.abs_trivariateTaylorReal_sub_modalGreens_le_of_segment`:
  Lagrange/mean-value Taylor remainder bound on line segments contained in `greensDomain`.
* `Papers.arxiv_2301_01179.cylRadicandC`,
  `Papers.arxiv_2301_01179.modalGreensSliceC`,
  `Papers.arxiv_2301_01179.modalGreensSliceC_ofReal`,
  `Papers.arxiv_2301_01179.differentiableOn_modalGreensSliceC`,
  `Papers.arxiv_2301_01179.norm_modalGreensSliceC_le`: complexified modal Green's slice,
  holomorphy on positive-real-part radicand domains, and uniform integral norm bound.
* `Papers.arxiv_2301_01179.hasSum_trivariateTaylor_modalGreens`: convergence of the trivariate
  Taylor series on a mode-uniform ball around every
  `p₀ ∈ greensDomain`.
* `Papers.arxiv_2301_01179.hasSum_trivariateTaylor_modalGreens_of_fmm_sep`,
  `Papers.arxiv_2301_01179.abs_trivariateTaylorReal_sub_modalGreens_le_of_fmm_sep`: uniform
  geometric Taylor error bound across all azimuthal modes `n : ℤ` and truncation orders `M : ℕ`
  for well-separated FMM box pairs.

## Source correspondence

* `carley2023.tex` (`arXiv:2301.01179`, Appendix A,
  , lines 1028–1037):
  - `Papers.arxiv_2301_01179.trivariateTaylorHomog`,
    `Papers.arxiv_2301_01179.trivariateTaylorReal`,
    `Papers.arxiv_2301_01179.hasSum_trivariateTaylor_modalGreens`,
    `Papers.arxiv_2301_01179.abs_trivariateTaylorReal_sub_modalGreens_le_of_fmm_sep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01179

open MeasureTheory intervalIntegral Metric
open scoped ContDiff Topology NNReal ENNReal

/-! ### Trivariate Taylor polynomials and homogeneous degree decomposition -/

/-- Truncated trivariate Taylor polynomial of total degree at most `M`:
`∑_{k + i + m ≤ M} G k i m * (Δr ^ k * Δr₁ ^ i * Δx ^ m)`. -/
def trivariateTaylorReal (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1 - k),
    ∑ m ∈ Finset.range (M + 1 - (k + i)), G k i m * (Δr ^ k * Δr₁ ^ i * Δx ^ m)

/-- Unfolding identity for `Papers.arxiv_2301_01179.trivariateTaylorReal`. -/
theorem trivariateTaylorReal_def (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    trivariateTaylorReal M G Δr Δr₁ Δx =
      ∑ k ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (M + 1 - k),
        ∑ m ∈ Finset.range (M + 1 - (k + i)), G k i m * (Δr ^ k * Δr₁ ^ i * Δx ^ m) :=
  rfl

/-- Homogeneous total-degree `d` component of the trivariate Taylor expansion:
`∑_{k + i + m = d} G k i m * (Δr ^ k * Δr₁ ^ i * Δx ^ m)`. -/
def trivariateTaylorHomog (d : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - k),
    G k i (d - (k + i)) * (Δr ^ k * Δr₁ ^ i * Δx ^ (d - (k + i)))

/-- Unfolding identity for `Papers.arxiv_2301_01179.trivariateTaylorHomog`. -/
theorem trivariateTaylorHomog_def (d : ℕ) (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    trivariateTaylorHomog d G Δr Δr₁ Δx =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - k),
        G k i (d - (k + i)) * (Δr ^ k * Δr₁ ^ i * Δx ^ (d - (k + i))) :=
  rfl

/-- Degree-`0` homogeneous Taylor component evaluates to `G 0 0 0`. -/
@[simp, grind =]
theorem trivariateTaylorHomog_zero (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    trivariateTaylorHomog 0 G Δr Δr₁ Δx = G 0 0 0 := by
  simp [trivariateTaylorHomog_def]

/-- Degree-`0` truncated trivariate Taylor polynomial evaluates to `G 0 0 0`. -/
@[simp, grind =]
theorem trivariateTaylorReal_zero (G : ℕ → ℕ → ℕ → ℝ) (Δr Δr₁ Δx : ℝ) :
    trivariateTaylorReal 0 G Δr Δr₁ Δx = G 0 0 0 := by
  simp [trivariateTaylorReal_def]

/-- Total-degree decomposition of `Papers.arxiv_2301_01179.trivariateTaylorReal`:
summing all multi-indices `k + i + m ≤ M` equals summing the homogeneous degree `d` slices over
`d = 0, …, M`. -/
theorem trivariateTaylorReal_eq_sum_trivariateTaylorHomog (M : ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (Δr Δr₁ Δx : ℝ) :
    trivariateTaylorReal M G Δr Δr₁ Δx =
      ∑ d ∈ Finset.range (M + 1), trivariateTaylorHomog d G Δr Δr₁ Δx := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    conv_lhs => rw [trivariateTaylorReal_def, Finset.sum_range_succ]
    conv_rhs =>
      rw [trivariateTaylorReal_def]
      arg 2
      rw [trivariateTaylorHomog_def, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Finset.range_one, Finset.sum_singleton, add_zero,
      Nat.sub_self]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show M + 2 - k = (M + 1 - k) + 1 by omega]
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => arg 2; rw [Finset.sum_range_succ]
    rw [show M + 2 - (k + (M + 1 - k)) = 1 by omega, show M + 1 - (k + (M + 1 - k)) = 0 by omega,
      Finset.range_one, Finset.sum_singleton, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < M + 1 - k := Finset.mem_range.mp hi
    rw [show M + 2 - (k + i) = (M + 1 - (k + i)) + 1 by omega, Finset.sum_range_succ]

/-! ### Directional derivatives along affine slices in `greensDomain` -/

private lemma vec_eq_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
  ext idx; fin_cases idx <;> simp

private lemma hasDerivAt_coord_line (p : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ p + (s - p j) • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) (p j) := by
  simpa using (((hasDerivAt_id (p j)).sub_const (p j)).smul_const
    (EuclideanSpace.single (𝕜 := ℝ) j 1)).const_add p

private lemma fderiv_gijkVec_single (n : ℤ) (a b c : ℕ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ greensDomain) :
    fderiv ℝ (gijkVec n a b c) p (EuclideanSpace.single 0 1) = gijkVec n (a + 1) b c p ∧
    fderiv ℝ (gijkVec n a b c) p (EuclideanSpace.single 1 1) = gijkVec n a (b + 1) c p ∧
    fderiv ℝ (gijkVec n a b c) p (EuclideanSpace.single 2 1) = gijkVec n a b (c + 1) p := by
  have hdiff : DifferentiableAt ℝ (gijkVec n a b c) p :=
    ((contDiffOn_gijkVec n a b c 1).differentiableOn one_ne_zero).differentiableAt
      (isOpen_greensDomain.mem_nhds hp)
  have hcomp (j : Fin 3) :
      HasDerivAt (fun s : ℝ ↦ gijkVec n a b c (p + (s - p j) • EuclideanSpace.single j 1))
        (fderiv ℝ (gijkVec n a b c) p (EuclideanSpace.single j 1)) (p j) := by
    have hd : HasFDerivAt (gijkVec n a b c) (fderiv ℝ (gijkVec n a b c) p)
        (p + (p j - p j) • EuclideanSpace.single j 1) := by
      simpa using hdiff.hasFDerivAt
    exact hd.comp_hasDerivAt (p j) (hasDerivAt_coord_line p j)
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun s : ℝ ↦ gijkVec n a b c (p + (s - p 0) • EuclideanSpace.single 0 1)) =
        fun s ↦ gijk n a b c s (p 1) (p 2) := funext fun s ↦ by
      rw [← gijkVec_toLp]; congr 1; ext idx; fin_cases idx <;> simp
    rw [gijkVec_eq_gijk]
    exact (heq ▸ hcomp 0).unique (hasDerivAt_gijk_r n a b c hp.1 hp.2.1 hp.2.2)
  · have heq : (fun s : ℝ ↦ gijkVec n a b c (p + (s - p 1) • EuclideanSpace.single 1 1)) =
        fun s ↦ gijk n a b c (p 0) s (p 2) := funext fun s ↦ by
      rw [← gijkVec_toLp]; congr 1; ext idx; fin_cases idx <;> simp
    rw [gijkVec_eq_gijk]
    exact (heq ▸ hcomp 1).unique (hasDerivAt_gijk_r1 n a b c hp.1 hp.2.1 hp.2.2)
  · have heq : (fun s : ℝ ↦ gijkVec n a b c (p + (s - p 2) • EuclideanSpace.single 2 1)) =
        fun s ↦ gijk n a b c (p 0) (p 1) s := funext fun s ↦ by
      rw [← gijkVec_toLp]; congr 1; ext idx; fin_cases idx <;> simp
    rw [gijkVec_eq_gijk]
    exact (heq ▸ hcomp 2).unique (hasDerivAt_gijk_x n a b c hp.1 hp.2.1 hp.2.2)

private lemma hasDerivAt_gnbarVec_slice (n : ℤ) (a b c : ℕ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (hmem : p₀ + t₀ • Δ ∈ greensDomain) :
    HasDerivAt (fun t : ℝ ↦ gnbarVec n a b c (p₀ + t • Δ))
      (((a + 1 : ℕ) : ℝ) * Δ 0 * gnbarVec n (a + 1) b c (p₀ + t₀ • Δ) +
        ((b + 1 : ℕ) : ℝ) * Δ 1 * gnbarVec n a (b + 1) c (p₀ + t₀ • Δ) +
        ((c + 1 : ℕ) : ℝ) * Δ 2 * gnbarVec n a b (c + 1) (p₀ + t₀ • Δ)) t₀ := by
  have hdiff : DifferentiableAt ℝ (gijkVec n a b c) (p₀ + t₀ • Δ) :=
    ((contDiffOn_gijkVec n a b c 1).differentiableOn one_ne_zero).differentiableAt
      (isOpen_greensDomain.mem_nhds hmem)
  have hγ : HasDerivAt (fun t : ℝ ↦ p₀ + t • Δ) Δ t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const Δ).const_add p₀
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t₀ hγ
  obtain ⟨h0, h1, h2⟩ := fderiv_gijkVec_single n a b c hmem
  have hval : fderiv ℝ (gijkVec n a b c) (p₀ + t₀ • Δ) Δ =
      Δ 0 * gijkVec n (a + 1) b c (p₀ + t₀ • Δ) +
        Δ 1 * gijkVec n a (b + 1) c (p₀ + t₀ • Δ) +
        Δ 2 * gijkVec n a b (c + 1) (p₀ + t₀ • Δ) := by
    let L := fderiv ℝ (gijkVec n a b c) (p₀ + t₀ • Δ)
    change L Δ = _
    conv_lhs => rw [vec_eq_sum_single Δ]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [L, h0, h1, h2, smul_eq_mul]
  rw [hval] at hcomp
  have hscaled := hcomp.const_mul (((a.factorial * b.factorial * c.factorial : ℕ) : ℝ)⁻¹)
  dsimp only [Function.comp_def] at hscaled
  have hfun : (fun t : ℝ ↦ gnbarVec n a b c (p₀ + t • Δ)) =
      fun t ↦ (((a.factorial * b.factorial * c.factorial : ℕ) : ℝ)⁻¹) *
        gijkVec n a b c (p₀ + t • Δ) := funext fun t ↦ gnbarVec_def n a b c (p₀ + t • Δ)
  rw [← hfun] at hscaled
  convert hscaled using 1
  simp only [gnbarVec_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ha : (a + 1 : ℝ) ≠ 0 := by positivity
  have hb : (b + 1 : ℝ) ≠ 0 := by positivity
  have hc : (c + 1 : ℝ) ≠ 0 := by positivity
  have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hbf : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  have hcf : (c.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
  field_simp [ha, hb, hc, haf, hbf, hcf]

private lemma sum_trivariate_homog_step (m : ℕ) (T : ℕ → ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - k),
        (((k + 1 : ℕ) : ℝ) * T (k + 1) i (m - (k + i)) +
          ((i + 1 : ℕ) : ℝ) * T k (i + 1) (m - (k + i)) +
          (((m - (k + i)) + 1 : ℕ) : ℝ) * T k i ((m - (k + i)) + 1))) =
      ((m + 1 : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 2 - k),
          T k i (m + 1 - (k + i)) := by
  have h1 :
      (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - k),
          ((k + 1 : ℕ) : ℝ) * T (k + 1) i (m - (k + i))) =
        ∑ k ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 2 - k),
          (k : ℝ) * T k i (m + 1 - (k + i)) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show m + 2 - (k + 1) = m + 1 - k by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show m + 1 - (k + 1 + i) = m - (k + i) by omega]
  have h2 :
      (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - k),
          ((i + 1 : ℕ) : ℝ) * T k (i + 1) (m - (k + i))) =
        ∑ k ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 2 - k),
          (i : ℝ) * T k i (m + 1 - (k + i)) := by
    symm
    rw [Finset.sum_range_succ, show m + 2 - (m + 1) = 1 by omega]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show m + 1 - (k + (i + 1)) = m - (k + i) by omega]
  have h3 :
      (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - k),
          (((m - (k + i)) + 1 : ℕ) : ℝ) * T k i ((m - (k + i)) + 1)) =
        ∑ k ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 2 - k),
          ((m + 1 - (k + i) : ℕ) : ℝ) * T k i (m + 1 - (k + i)) := by
    symm
    rw [Finset.sum_range_succ, show m + 2 - (m + 1) = 1 by omega]
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, Nat.sub_self, Nat.cast_zero,
      zero_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Finset.sum_range_succ,
      show m + 1 - (k + (m + 1 - k)) = 0 by omega]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m + 1 - k := Finset.mem_range.mp hi
    rw [show m - (k + i) + 1 = m + 1 - (k + i) by omega]
  simp_rw [Finset.sum_add_distrib]
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < m + 2 - k := Finset.mem_range.mp hi
  have hsum : (k : ℝ) + (i : ℝ) + ((m + 1 - (k + i) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k + i + (m + 1 - (k + i)) = m + 1 by omega)
  linear_combination hsum * T k i (m + 1 - (k + i))

private lemma hasDerivAt_trivariateTaylorHomog_slice (n : ℤ) (m : ℕ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (hmem : p₀ + t₀ • Δ ∈ greensDomain) :
    HasDerivAt
      (fun t : ℝ ↦
        trivariateTaylorHomog m (fun a b c ↦ gnbarVec n a b c (p₀ + t • Δ)) (Δ 0) (Δ 1) (Δ 2))
      (((m + 1 : ℕ) : ℝ) *
        trivariateTaylorHomog (m + 1)
          (fun a b c ↦ gnbarVec n a b c (p₀ + t₀ • Δ)) (Δ 0) (Δ 1) (Δ 2)) t₀ := by
  have hderiv := HasDerivAt.fun_sum (u := Finset.range (m + 1)) fun k _ ↦
    HasDerivAt.fun_sum (u := Finset.range (m + 1 - k)) fun i _ ↦
      (hasDerivAt_gnbarVec_slice n k i (m - (k + i)) p₀ Δ hmem).mul_const
        (Δ 0 ^ k * Δ 1 ^ i * Δ 2 ^ (m - (k + i)))
  have hfun : (fun t : ℝ ↦
        trivariateTaylorHomog m (fun a b c ↦ gnbarVec n a b c (p₀ + t • Δ)) (Δ 0) (Δ 1) (Δ 2)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1 - k),
        gnbarVec n k i (m - (k + i)) (p₀ + t • Δ) *
          (Δ 0 ^ k * Δ 1 ^ i * Δ 2 ^ (m - (k + i))) :=
    funext fun t ↦ trivariateTaylorHomog_def _ _ _ _ _
  rw [hfun]
  convert hderiv using 1
  let T : ℕ → ℕ → ℕ → ℝ := fun a b c ↦
    gnbarVec n a b c (p₀ + t₀ • Δ) * (Δ 0 ^ a * Δ 1 ^ b * Δ 2 ^ c)
  rw [trivariateTaylorHomog_def, ← sum_trivariate_homog_step m T]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [T]; rw [pow_succ, pow_succ, pow_succ]; ring

/-- Exact iterated directional derivative formula along an affine slice in `greensDomain`:
for every `m : ℕ` and `t₀ : ℝ` with `p₀ + t₀ • Δ ∈ greensDomain`,
`iteratedDeriv m (fun t ↦ modalGreensVec n (p₀ + t • Δ)) t₀ = m! * trivariateTaylorHomog m ...`. -/
theorem iteratedDeriv_modalGreensVec_slice (n : ℤ) (m : ℕ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (hmem : p₀ + t₀ • Δ ∈ greensDomain) :
    iteratedDeriv m (fun t : ℝ ↦ modalGreensVec n (p₀ + t • Δ)) t₀ =
      (m.factorial : ℝ) *
        trivariateTaylorHomog m
          (fun a b c ↦ gnbarVec n a b c (p₀ + t₀ • Δ)) (Δ 0) (Δ 1) (Δ 2) := by
  induction m generalizing t₀ with
  | zero => simp [gnbarVec_eq_gnbar]
  | succ m ih =>
    have hopen : IsOpen {t : ℝ | p₀ + t • Δ ∈ greensDomain} :=
      isOpen_greensDomain.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hev : iteratedDeriv m (fun t : ℝ ↦ modalGreensVec n (p₀ + t • Δ)) =ᶠ[𝓝 t₀]
        fun t : ℝ ↦ (m.factorial : ℝ) *
          trivariateTaylorHomog m
            (fun a b c ↦ gnbarVec n a b c (p₀ + t • Δ)) (Δ 0) (Δ 1) (Δ 2) :=
      Filter.Eventually.mono (hopen.mem_nhds hmem) fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_trivariateTaylorHomog_slice n m p₀ Δ hmem).const_mul (m.factorial : ℝ)).deriv,
      Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Factorial-normalized directional slice derivative identity at `t₀ = 0`:
for `p₀ = WithLp.toLp 2 ![r₀, r₁₀, x₀] ∈ greensDomain` and `Δ = WithLp.toLp 2 ![Δr, Δr₁, Δx]`,
`iteratedDeriv m (fun t ↦ modalGreensVec n (p₀ + t • Δ)) 0 / m!` equals
`trivariateTaylorHomog m (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx`. -/
theorem iteratedDeriv_modalGreensVec_slice_div_factorial (n : ℤ) (m : ℕ)
    {r₀ r₁₀ x₀ : ℝ} (hr₀ : 0 < r₀) (hr₁₀ : 0 < r₁₀) (hsep : 0 < (r₀ - r₁₀) ^ 2 + x₀ ^ 2)
    (Δr Δr₁ Δx : ℝ) :
    iteratedDeriv m
        (fun t : ℝ ↦
          modalGreensVec n (WithLp.toLp 2 ![r₀, r₁₀, x₀] + t • WithLp.toLp 2 ![Δr, Δr₁, Δx])) 0 /
        (m.factorial : ℝ) =
      trivariateTaylorHomog m (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r₀, r₁₀, x₀]
  let Δ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Δr, Δr₁, Δx]
  have hmem : p₀ + (0 : ℝ) • Δ ∈ greensDomain := by
    simpa [p₀] using (toLp_mem_greensDomain_iff r₀ r₁₀ x₀).mpr ⟨hr₀, hr₁₀, hsep⟩
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [iteratedDeriv_modalGreensVec_slice n m p₀ Δ hmem, mul_div_cancel_left₀ _ hm]
  simp [p₀, Δ]

/-! ### Lagrange / mean-value Taylor remainder bound on segments in `greensDomain` -/

/-- Mean-value Taylor remainder bound on any closed segment in `greensDomain`:
if `p₀ + t • Δ ∈ greensDomain` for all `t ∈ [0, 1]` and the homogeneous degree `M + 1` slice term
is bounded by `B` along the segment, then the degree-`M` trivariate Taylor approximation at `p₀ + Δ`
has error at most `B`. -/
theorem abs_trivariateTaylorReal_sub_modalGreens_le_of_segment (n : ℤ) (M : ℕ)
    {r₀ r₁₀ x₀ Δr Δr₁ Δx B : ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 ![r₀, r₁₀, x₀] + t • WithLp.toLp 2 ![Δr, Δr₁, Δx] ∈ greensDomain)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |trivariateTaylorHomog (M + 1)
        (fun a b c ↦
          gnbarVec n a b c (WithLp.toLp 2 ![r₀, r₁₀, x₀] + t • WithLp.toLp 2 ![Δr, Δr₁, Δx]))
        Δr Δr₁ Δx| ≤ B) :
    |trivariateTaylorReal M (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx -
        modalGreens n (r₀ + Δr) (r₁₀ + Δr₁) (x₀ + Δx)| ≤ B := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r₀, r₁₀, x₀]
  let Δ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Δr, Δr₁, Δx]
  let f : ℝ → ℝ := fun t ↦ modalGreensVec n (p₀ + t • Δ)
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ p₀ + t • Δ) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf_at : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f t := fun t ht ↦ by
    change ContDiffAt ℝ (⊤ : ℕ∞) (modalGreensVec n ∘ fun s : ℝ ↦ p₀ + s • Δ) t
    exact ((contDiffOn_modalGreensVec n ⊤).contDiffAt
      (isOpen_greensDomain.mem_nhds (hseg t ht))).comp t hline.contDiffAt
  have hf_on : ContDiffOn ℝ (((M : ℕ) + 1 : ℕ∞)) f (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro t ht
    exact ((hf_at t ht).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have htaylor_eq : taylorWithinEval f M (Set.uIcc (0 : ℝ) 1) 0 1 =
      trivariateTaylorReal M (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), taylor_within_apply,
      trivariateTaylorReal_eq_sum_trivariateTaylorHomog]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
      ((hf_at 0 (by simp)).of_le (WithTop.coe_le_coe.mpr le_top)) (by simp)]
    have hslice := iteratedDeriv_modalGreensVec_slice n k p₀ Δ (hseg 0 (by simp))
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul, f]
    rw [hslice, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    simp [p₀, Δ]
  obtain ⟨t', ht', hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x₀ := 0) (x := 1) (n := M)
      (by norm_num) hf_on
  rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht'
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht'
  have hM1 : (((M + 1).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hval1 : f 1 = modalGreens n (r₀ + Δr) (r₁₀ + Δr₁) (x₀ + Δx) := by simp [f, p₀, Δ]
  rw [htaylor_eq, hval1, sub_zero, one_pow, mul_one,
    iteratedDeriv_modalGreensVec_slice n (M + 1) p₀ Δ (hseg t' ht'_Icc),
    mul_div_cancel_left₀ _ hM1] at hlag
  rw [abs_sub_comm, hlag]
  simpa [p₀, Δ] using hB t' ht'_Icc

/-! ### Complexified modal Green's slice, holomorphy, and uniform norm bound -/

/-- Complexified squared cylindrical distance along the affine slice `t ↦ p₀ + t • Δ` at angle
`θ₁`. -/
noncomputable def cylRadicandC (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) (θ₁ : ℝ) : ℂ :=
  ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) ^ 2 + ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) ^ 2 -
    2 * ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) * ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) * (Real.cos θ₁ : ℂ) +
    ((p₀ 2 : ℂ) + t * (Δ 2 : ℂ)) ^ 2

/-- Unfolding identity for `Papers.arxiv_2301_01179.cylRadicandC`. -/
theorem cylRadicandC_def (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) (θ₁ : ℝ) :
    cylRadicandC p₀ Δ t θ₁ =
      ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) ^ 2 + ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) ^ 2 -
        2 * ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) * ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) * (Real.cos θ₁ : ℂ) +
        ((p₀ 2 : ℂ) + t * (Δ 2 : ℂ)) ^ 2 :=
  rfl

/-- Complexified modal Green's function along the affine slice `t ↦ p₀ + t • Δ`. -/
noncomputable def modalGreensSliceC (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) : ℂ :=
  ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
    (Real.cos ((n : ℝ) * θ₁) : ℂ) /
      ((4 * Real.pi : ℂ) * (cylRadicandC p₀ Δ t θ₁) ^ (1 / 2 : ℂ))

/-- Unfolding identity for `Papers.arxiv_2301_01179.modalGreensSliceC`. -/
theorem modalGreensSliceC_def (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) :
    modalGreensSliceC n p₀ Δ t =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ((n : ℝ) * θ₁) : ℂ) /
          ((4 * Real.pi : ℂ) * (cylRadicandC p₀ Δ t θ₁) ^ (1 / 2 : ℂ)) :=
  rfl

private lemma cylRadicandC_ofReal (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (s θ₁ : ℝ) :
    cylRadicandC p₀ Δ (s : ℂ) θ₁ =
      (((p₀ 0 + s * Δ 0) ^ 2 + (p₀ 1 + s * Δ 1) ^ 2 -
          2 * (p₀ 0 + s * Δ 0) * (p₀ 1 + s * Δ 1) * Real.cos θ₁ +
          (p₀ 2 + s * Δ 2) ^ 2 : ℝ) : ℂ) := by
  rw [cylRadicandC_def]; push_cast; ring

/-- Along real parameters `s : ℝ` where the cylindrical radicand is nonnegative for all `θ₁`,
`modalGreensSliceC n p₀ Δ (s : ℂ)` agrees with `(modalGreensVec n (p₀ + s • Δ) : ℂ)`. -/
theorem modalGreensSliceC_ofReal (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {s : ℝ}
    (hnonneg : ∀ θ₁ : ℝ, 0 ≤ (cylRadicandC p₀ Δ (s : ℂ) θ₁).re) :
    modalGreensSliceC n p₀ Δ (s : ℂ) = (modalGreensVec n (p₀ + s • Δ) : ℂ) := by
  rw [modalGreensSliceC_def, modalGreensVec_def, modalGreens_def,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun θ₁ _ ↦ ?_
  have hrad := cylRadicandC_ofReal p₀ Δ s θ₁
  have hre := hnonneg θ₁
  rw [hrad, Complex.ofReal_re] at hre
  have hpow : (cylRadicandC p₀ Δ (s : ℂ) θ₁) ^ (1 / 2 : ℂ) =
      (Real.sqrt ((p₀ 0 + s * Δ 0) ^ 2 + (p₀ 1 + s * Δ 1) ^ 2 -
          2 * (p₀ 0 + s * Δ 0) * (p₀ 1 + s * Δ 1) * Real.cos θ₁ +
          (p₀ 2 + s * Δ 2) ^ 2) : ℂ) := by
    rw [hrad, Real.sqrt_eq_rpow, Complex.ofReal_cpow hre]; norm_num
  rw [hpow]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast; rfl

private noncomputable def cylRadicandCDeriv (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) (θ₁ : ℝ) :
    ℂ :=
  2 * ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) * (Δ 0 : ℂ) +
    2 * ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) * (Δ 1 : ℂ) -
    2 * ((Δ 0 : ℂ) * ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) +
      ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) * (Δ 1 : ℂ)) * (Real.cos θ₁ : ℂ) +
    2 * ((p₀ 2 : ℂ) + t * (Δ 2 : ℂ)) * (Δ 2 : ℂ)

private noncomputable def integrandC (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3))
    (z : ℂ) (θ₁ : ℝ) : ℂ :=
  (Real.cos ((n : ℝ) * θ₁) : ℂ) / ((4 * Real.pi : ℂ) * (cylRadicandC p₀ Δ z θ₁) ^ (1 / 2 : ℂ))

private noncomputable def integrandCDeriv (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3))
    (z : ℂ) (θ₁ : ℝ) : ℂ :=
  (Real.cos ((n : ℝ) * θ₁) : ℂ) / (4 * Real.pi : ℂ) *
    (-(1 / 2 : ℂ) * (cylRadicandC p₀ Δ z θ₁) ^ (-(3 / 2 : ℂ)) * cylRadicandCDeriv p₀ Δ z θ₁)

private lemma hasDerivAt_cylRadicandC (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (t : ℂ) (θ₁ : ℝ) :
    HasDerivAt (fun z : ℂ ↦ cylRadicandC p₀ Δ z θ₁) (cylRadicandCDeriv p₀ Δ t θ₁) t := by
  have hlin (j : Fin 3) :
      HasDerivAt (fun z : ℂ ↦ (p₀ j : ℂ) + z * (Δ j : ℂ)) (Δ j : ℂ) t := by
    simpa using ((hasDerivAt_id t).mul_const (Δ j : ℂ)).const_add (p₀ j : ℂ)
  have hsq (j : Fin 3) :
      HasDerivAt (fun z : ℂ ↦ ((p₀ j : ℂ) + z * (Δ j : ℂ)) ^ 2)
        (2 * ((p₀ j : ℂ) + t * (Δ j : ℂ)) * (Δ j : ℂ)) t := by
    simpa [pow_one, mul_assoc] using (hlin j).fun_pow 2
  have hcross :
      HasDerivAt (fun z : ℂ ↦
          2 * ((p₀ 0 : ℂ) + z * (Δ 0 : ℂ)) * ((p₀ 1 : ℂ) + z * (Δ 1 : ℂ)) * (Real.cos θ₁ : ℂ))
        (2 * ((Δ 0 : ℂ) * ((p₀ 1 : ℂ) + t * (Δ 1 : ℂ)) +
          ((p₀ 0 : ℂ) + t * (Δ 0 : ℂ)) * (Δ 1 : ℂ)) * (Real.cos θ₁ : ℂ)) t := by
    have hmul := (((hlin 0).fun_mul (hlin 1)).const_mul (2 : ℂ)).mul_const (Real.cos θ₁ : ℂ)
    convert hmul using 1
    ext z; ring
  exact (((hsq 0).fun_add (hsq 1)).fun_sub hcross).fun_add (hsq 2)

private lemma hasDerivAt_integrandC (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t : ℂ} {θ₁ : ℝ}
    (hre : 0 < (cylRadicandC p₀ Δ t θ₁).re) :
    HasDerivAt (fun z : ℂ ↦ integrandC n p₀ Δ z θ₁) (integrandCDeriv n p₀ Δ t θ₁) t := by
  have hslit : cylRadicandC p₀ Δ t θ₁ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hcomp := (hasDerivAt_cylRadicandC p₀ Δ t θ₁).cpow_const (c := -(1 / 2 : ℂ)) hslit
  have hmul := hcomp.const_mul ((Real.cos ((n : ℝ) * θ₁) : ℂ) / (4 * Real.pi : ℂ))
  have hfun : (fun z : ℂ ↦ integrandC n p₀ Δ z θ₁) =
      fun z : ℂ ↦ (Real.cos ((n : ℝ) * θ₁) : ℂ) / (4 * Real.pi : ℂ) *
        (cylRadicandC p₀ Δ z θ₁) ^ (-(1 / 2 : ℂ)) := funext fun z ↦ by
    rw [integrandC, Complex.cpow_neg, div_mul_eq_div_div, div_eq_mul_inv]
  rw [hfun]
  convert hmul using 1
  rw [integrandCDeriv, show (-(1 / 2 : ℂ) - 1) = -(3 / 2 : ℂ) by norm_num]

private lemma continuous_cylRadicandC_prod (p₀ Δ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun q : ℂ × ℝ ↦ cylRadicandC p₀ Δ q.1 q.2) := by
  have hl (j : Fin 3) : Continuous (fun q : ℂ × ℝ ↦ (p₀ j : ℂ) + q.1 * (Δ j : ℂ)) :=
    continuous_const.add (continuous_fst.mul continuous_const)
  have hcos : Continuous (fun q : ℂ × ℝ ↦ (Real.cos q.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  exact (((((hl 0).pow 2).add ((hl 1).pow 2)).sub
    (((continuous_const.mul (hl 0)).mul (hl 1)).mul hcos)).add ((hl 2).pow 2))

private lemma continuous_cylRadicandCDeriv_prod (p₀ Δ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun q : ℂ × ℝ ↦ cylRadicandCDeriv p₀ Δ q.1 q.2) := by
  have hl (j : Fin 3) : Continuous (fun q : ℂ × ℝ ↦ (p₀ j : ℂ) + q.1 * (Δ j : ℂ)) :=
    continuous_const.add (continuous_fst.mul continuous_const)
  have hcos : Continuous (fun q : ℂ × ℝ ↦ (Real.cos q.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  exact (((((continuous_const.mul (hl 0)).mul continuous_const).add
      ((continuous_const.mul (hl 1)).mul continuous_const)).sub
    ((continuous_const.mul ((continuous_const.mul (hl 1)).add
      ((hl 0).mul continuous_const))).mul hcos)).add
    ((continuous_const.mul (hl 2)).mul continuous_const))

private lemma continuous_cylRadicandC_angle (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    Continuous (fun θ₁ : ℝ ↦ cylRadicandC p₀ Δ z θ₁) := by
  have hcos : Continuous (fun θ₁ : ℝ ↦ (Real.cos θ₁ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  exact ((continuous_const.sub (continuous_const.mul hcos)).add continuous_const)

private lemma continuous_cylRadicandCDeriv_angle (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (z : ℂ) :
    Continuous (fun θ₁ : ℝ ↦ cylRadicandCDeriv p₀ Δ z θ₁) := by
  have hcos : Continuous (fun θ₁ : ℝ ↦ (Real.cos θ₁ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  exact ((continuous_const.sub (continuous_const.mul hcos)).add continuous_const)

private lemma continuous_integrandC (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {z : ℂ}
    (hpos : ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ z θ₁).re) :
    Continuous (fun θ₁ : ℝ ↦ integrandC n p₀ Δ z θ₁) := by
  have hrad := continuous_cylRadicandC_angle p₀ Δ z
  have hpow : Continuous (fun θ₁ : ℝ ↦ (cylRadicandC p₀ Δ z θ₁) ^ (1 / 2 : ℂ)) :=
    continuous_iff_continuousAt.mpr fun θ₁ ↦
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
        (f := fun θ : ℝ ↦ cylRadicandC p₀ Δ z θ)
        (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos θ₁))))
        hrad.continuousAt
  have hnum : Continuous (fun θ₁ : ℝ ↦ (Real.cos ((n : ℝ) * θ₁) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  refine Continuous.div hnum (continuous_const.mul hpow) fun θ₁ ↦ ?_
  have hne : cylRadicandC p₀ Δ z θ₁ ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos θ₁)))
  have h4pi : (4 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos).ne'
  exact mul_ne_zero h4pi ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hne)

private lemma continuous_integrandCDeriv_angle (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {z : ℂ}
    (hpos : ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ z θ₁).re) :
    Continuous (fun θ₁ : ℝ ↦ integrandCDeriv n p₀ Δ z θ₁) := by
  have hrad := continuous_cylRadicandC_angle p₀ Δ z
  have hrad' := continuous_cylRadicandCDeriv_angle p₀ Δ z
  have hpow : Continuous (fun θ₁ : ℝ ↦ (cylRadicandC p₀ Δ z θ₁) ^ (-(3 / 2 : ℂ))) :=
    continuous_iff_continuousAt.mpr fun θ₁ ↦
      ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-(3 / 2 : ℂ)))
        (f := fun θ : ℝ ↦ cylRadicandC p₀ Δ z θ)
        (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos θ₁))))
        hrad.continuousAt
  have hnum : Continuous (fun θ₁ : ℝ ↦ (Real.cos ((n : ℝ) * θ₁) : ℂ) / (4 * Real.pi : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const _
  exact hnum.mul ((continuous_const.mul hpow).mul hrad')

private lemma continuousOn_integrandCDeriv (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3))
    {K : Set (ℂ × ℝ)} (hpos : ∀ q ∈ K, 0 < (cylRadicandC p₀ Δ q.1 q.2).re) :
    ContinuousOn (fun q : ℂ × ℝ ↦ integrandCDeriv n p₀ Δ q.1 q.2) K := by
  have hrad := continuous_cylRadicandC_prod p₀ Δ
  have hrad' := continuous_cylRadicandCDeriv_prod p₀ Δ
  have hnum : Continuous (fun q : ℂ × ℝ ↦ (Real.cos ((n : ℝ) * q.2) : ℂ) / (4 * Real.pi : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).div_const _
  intro q hq
  have hc2 : ContinuousAt (fun q : ℂ × ℝ ↦ (cylRadicandC p₀ Δ q.1 q.2) ^ (-(3 / 2 : ℂ))) q :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (-(3 / 2 : ℂ)))
      (f := fun q : ℂ × ℝ ↦ cylRadicandC p₀ Δ q.1 q.2)
      (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos q hq))))
      hrad.continuousAt
  exact (hnum.continuousAt.mul
    ((continuousAt_const.mul hc2).mul hrad'.continuousAt)).continuousWithinAt

/-- Complex holomorphy of `Papers.arxiv_2301_01179.modalGreensSliceC` on any open set `U ⊆ ℂ`
where the complexified cylindrical radicand has strictly positive real part for all `θ₁ : ℝ`. -/
theorem differentiableOn_modalGreensSliceC (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3))
    {U : Set ℂ} (hU : IsOpen U)
    (hpos : ∀ t ∈ U, ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re) :
    DifferentiableOn ℂ (modalGreensSliceC n p₀ Δ) U := by
  intro t₀ ht₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε
  have hclosed : closedBall t₀ r ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hK : IsCompact (closedBall t₀ r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isCompact_closedBall t₀ r).prod isCompact_Icc
  have hcont_F' := continuousOn_integrandCDeriv n p₀ Δ
    (K := closedBall t₀ r ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) fun q hq ↦ hpos q.1 (hclosed hq.1) q.2
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont_F'
  have hderiv_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := integrandC n p₀ Δ) (F' := integrandCDeriv n p₀ Δ)
    (bound := fun _ ↦ B) (ball_mem_nhds t₀ hr_pos)
    (Filter.Eventually.mono (ball_mem_nhds t₀ hr_pos) fun z hz ↦
      (continuous_integrandC n p₀ Δ fun θ₁ ↦
        hpos z (hclosed (ball_subset_closedBall hz)) θ₁).aestronglyMeasurable)
    ((continuous_integrandC n p₀ Δ fun θ₁ ↦ hpos t₀ ht₀ θ₁).intervalIntegrable _ _)
    (continuous_integrandCDeriv_angle n p₀ Δ (hpos t₀ ht₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ₁ hθ₁ z hz ↦ by
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ₁
      exact hB (z, θ₁) ⟨ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ₁⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun θ₁ _ z hz ↦
      hasDerivAt_integrandC n p₀ Δ (hpos z (hclosed (ball_subset_closedBall hz)) θ₁))
  exact hderiv_int.2.differentiableAt

/-- Uniform norm bound on `Papers.arxiv_2301_01179.modalGreensSliceC`:
if `0 < δ ≤ (cylRadicandC p₀ Δ t θ₁).re` for all `θ₁ : ℝ`, then
`‖modalGreensSliceC n p₀ Δ t‖ ≤ 1 / (2 * Real.sqrt δ)`. -/
theorem norm_modalGreensSliceC_le (n : ℤ) (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hre : ∀ θ₁ : ℝ, δ ≤ (cylRadicandC p₀ Δ t θ₁).re) :
    ‖modalGreensSliceC n p₀ Δ t‖ ≤ 1 / (2 * Real.sqrt δ) := by
  rw [modalGreensSliceC_def]
  have hbound : ∀ θ₁ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖(Real.cos ((n : ℝ) * θ₁) : ℂ) /
          ((4 * Real.pi : ℂ) * (cylRadicandC p₀ Δ t θ₁) ^ (1 / 2 : ℂ))‖ ≤
        1 / (4 * Real.pi * Real.sqrt δ) := by
    intro θ₁ _
    have hw_re : δ ≤ (cylRadicandC p₀ Δ t θ₁).re := hre θ₁
    have hw_ne : cylRadicandC p₀ Δ t θ₁ ≠ 0 :=
      Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hδ hw_re)))
    have hnorm_w : δ ≤ ‖cylRadicandC p₀ Δ t θ₁‖ := hw_re.trans (Complex.re_le_norm _)
    have hnorm_pow : ‖(cylRadicandC p₀ Δ t θ₁) ^ (1 / 2 : ℂ)‖ =
        Real.sqrt ‖cylRadicandC p₀ Δ t θ₁‖ := by
      rw [Complex.norm_cpow_of_ne_zero hw_ne,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
        mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_pow,
      show ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi by
        rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_w) (by positivity))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hint
  refine hint.trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne]; ring

/-! ### Complex-to-real iterated derivative bridge and Cauchy series convergence -/

private lemma hasDerivAt_ofReal_eq {h : ℝ → ℝ} {c : ℂ} {t : ℝ}
    (hc : HasDerivAt (fun s : ℝ ↦ (h s : ℂ)) c t) :
    c = ((deriv h t : ℝ) : ℂ) := by
  have hre : HasDerivAt h c.re t := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have him : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) c.im t := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  apply Complex.ext
  · simp [hre.deriv]
  · simp [him.unique (hasDerivAt_const t (0 : ℝ))]

private lemma iteratedDeriv_eq_ofReal_on_ball {f : ℂ → ℂ} {g : ℝ → ℝ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hfg : ∀ s ∈ ball (0 : ℝ) R, f (s : ℂ) = (g s : ℂ)) (m : ℕ) :
    ∀ s ∈ ball (0 : ℝ) R, iteratedDeriv m f (s : ℂ) = ((iteratedDeriv m g s : ℝ) : ℂ) := by
  have hsmooth : ContDiffOn ℂ (⊤ : ℕ∞) f (ball 0 R) := hf.contDiffOn isOpen_ball
  induction m with
  | zero => intro s hs; simpa using hfg s hs
  | succ m ih =>
    intro s hs
    have hsC : (s : ℂ) ∈ ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hs
    have hdiff_within :
        DifferentiableOn ℂ (iteratedDerivWithin m f (ball 0 R)) (ball 0 R) :=
      hsmooth.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top m)) isOpen_ball.uniqueDiffOn
    have hdiff_m : DifferentiableAt ℂ (iteratedDeriv m f) (s : ℂ) := by
      refine (hdiff_within.congr fun z hz ↦ ?_).differentiableAt (isOpen_ball.mem_nhds hsC)
      exact (iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn
        ((hsmooth.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top))
        hz).symm
    have hdR : HasDerivAt (fun u : ℝ ↦ iteratedDeriv m f (u : ℂ))
        (iteratedDeriv (m + 1) f (s : ℂ)) s := by
      rw [iteratedDeriv_succ]; exact hdiff_m.hasDerivAt.comp_ofReal
    have hev : (fun u : ℝ ↦ ((iteratedDeriv m g u : ℝ) : ℂ)) =ᶠ[𝓝 s]
        fun u : ℝ ↦ iteratedDeriv m f (u : ℂ) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hs) fun u hu ↦ (ih u hu).symm
    rw [iteratedDeriv_succ (f := g)]
    exact hasDerivAt_ofReal_eq (hdR.congr_of_eventuallyEq hev)

private lemma cauchyPowerSeries_modalGreensSliceC_apply_one (n : ℤ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (hp₀ : p₀ ∈ greensDomain)
    {R : ℝ≥0} {R' : ℝ} (hR : 0 < R) (hRR' : (R : ℝ) < R')
    (hpos : ∀ t ∈ ball (0 : ℂ) R', ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re) (m : ℕ) :
    cauchyPowerSeries (modalGreensSliceC n p₀ Δ) 0 R m (fun _ ↦ 1) =
      (trivariateTaylorHomog m
        (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2) : ℂ) := by
  have hdiff : DifferentiableOn ℂ (modalGreensSliceC n p₀ Δ) (ball 0 R') :=
    differentiableOn_modalGreensSliceC n p₀ Δ isOpen_ball hpos
  have hps := (hdiff.mono (closedBall_subset_ball hRR')).hasFPowerSeriesOnBall hR
  have hit : iteratedDeriv m (modalGreensSliceC n p₀ Δ) 0 =
      (m.factorial : ℂ) * cauchyPowerSeries (modalGreensSliceC n p₀ Δ) 0 R m (fun _ ↦ 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hps.factorial_smul (1 : ℂ) m, nsmul_eq_mul]
  have hreal : iteratedDeriv m (modalGreensSliceC n p₀ Δ) 0 =
      ((iteratedDeriv m (fun t : ℝ ↦ modalGreensVec n (p₀ + t • Δ)) 0 : ℝ) : ℂ) := by
    have hR'_pos : 0 < R' := lt_trans (NNReal.coe_pos.mpr hR) hRR'
    have hfg : ∀ s ∈ ball (0 : ℝ) R',
        modalGreensSliceC n p₀ Δ (s : ℂ) = (modalGreensVec n (p₀ + s • Δ) : ℂ) := fun s hs ↦
      modalGreensSliceC_ofReal n p₀ Δ fun θ₁ ↦
        (hpos (s : ℂ) (by simpa [Metric.mem_ball] using hs) θ₁).le
    simpa using iteratedDeriv_eq_ofReal_on_ball hdiff hfg m 0 (mem_ball_self hR'_pos)
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  apply mul_left_cancel₀ hm_ne
  rw [← hit, hreal, iteratedDeriv_modalGreensVec_slice n m p₀ Δ (by simpa using hp₀)]
  simp [gnbarVec_eq_gnbar]

private lemma hasSum_trivariateTaylor_of_ball (n : ℤ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (hp₀ : p₀ ∈ greensDomain)
    {R : ℝ≥0} {R' : ℝ} (hR1 : (1 : ℝ) < (R : ℝ)) (hRR' : (R : ℝ) < R')
    (hpos : ∀ t ∈ ball (0 : ℂ) R', ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re) :
    HasSum
      (fun m : ℕ ↦
        trivariateTaylorHomog m
          (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2))
      (modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2)) := by
  have hR_pos : 0 < R := by exact_mod_cast (lt_trans zero_lt_one hR1)
  have hps := ((differentiableOn_modalGreensSliceC n p₀ Δ isOpen_ball hpos).mono
    (closedBall_subset_ball hRR')).hasFPowerSeriesOnBall hR_pos
  have h1_mem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one]
    exact ENNReal.one_lt_coe_iff.mpr (by exact_mod_cast hR1)
  have hsumC := hps.hasSum_sub h1_mem
  have hterm : (fun m : ℕ ↦ cauchyPowerSeries (modalGreensSliceC n p₀ Δ) 0 R m fun _ ↦ 1 - 0) =
      fun m : ℕ ↦
        (trivariateTaylorHomog m
          (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2) : ℂ) := by
    ext m
    simpa only [sub_zero] using
      cauchyPowerSeries_modalGreensSliceC_apply_one n p₀ Δ hp₀ hR_pos hRR' hpos m
  have hval1 : modalGreensSliceC n p₀ Δ 1 =
      (modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2) : ℂ) := by
    have h1_ball : (1 : ℂ) ∈ ball (0 : ℂ) R' := by simp [Metric.mem_ball, lt_trans hR1 hRR']
    simpa [modalGreensVec_def] using
      modalGreensSliceC_ofReal n p₀ Δ (s := 1) fun θ₁ ↦ (hpos 1 h1_ball θ₁).le
  rw [hterm, hval1] at hsumC
  exact Complex.hasSum_ofReal.mp hsumC

private lemma abs_trivariateTaylorReal_sub_modalGreens_le_of_ball (n : ℤ) (M : ℕ)
    (p₀ Δ : EuclideanSpace ℝ (Fin 3)) (hp₀ : p₀ ∈ greensDomain)
    {R : ℝ≥0} {R' δ : ℝ} (hR1 : (1 : ℝ) < (R : ℝ)) (hRR' : (R : ℝ) < R') (hδ : 0 < δ)
    (hpos : ∀ t ∈ ball (0 : ℂ) R', ∀ θ₁ : ℝ, δ ≤ (cylRadicandC p₀ Δ t θ₁).re) :
    |trivariateTaylorReal M
          (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2) -
        modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2)| ≤
      (1 / (2 * Real.sqrt δ)) * (((R : ℝ)⁻¹) ^ (M + 1) / (1 - (R : ℝ)⁻¹)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_trans zero_lt_one hR1
  have hR_nn_pos : 0 < R := by exact_mod_cast hR_pos
  have hpos_strict : ∀ t ∈ ball (0 : ℂ) R', ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re :=
    fun t ht θ₁ ↦ lt_of_lt_of_le hδ (hpos t ht θ₁)
  let a : ℕ → ℝ := fun m ↦
    trivariateTaylorHomog m
      (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2)
  have hsum : HasSum a (modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2)) :=
    hasSum_trivariateTaylor_of_ball n p₀ Δ hp₀ hR1 hRR' hpos_strict
  have ha_bound : ∀ m : ℕ, |a m| ≤ (1 / (2 * Real.sqrt δ)) * ((R : ℝ)⁻¹) ^ m := by
    intro m
    have hc := cauchyPowerSeries_modalGreensSliceC_apply_one n p₀ Δ hp₀ hR_nn_pos hRR' hpos_strict m
    rw [show |a m| = ‖cauchyPowerSeries (modalGreensSliceC n p₀ Δ) 0 R m (fun _ ↦ 1)‖ by
      rw [hc, Complex.norm_real, Real.norm_eq_abs]]
    have hbound_sphere : ∀ z ∈ sphere (0 : ℂ) (R : ℝ),
        ‖modalGreensSliceC n p₀ Δ z‖ ≤ 1 / (2 * Real.sqrt δ) := fun z hz ↦
      norm_modalGreensSliceC_le n p₀ Δ hδ fun θ₁ ↦
        hpos z (sphere_subset_closedBall.trans (closedBall_subset_ball hRR') hz) θ₁
    simpa [one_div] using TauCeti.norm_cauchyPowerSeries_apply_le_of_bound (r := 1) hR_pos
      hbound_sphere (by simp : (1 : ℂ) ∈ closedBall (0 : ℂ) 1) m
  have hRinv_nonneg : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr hR_pos.le
  have hRinv_lt : (R : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR1
  have hgeom : Summable (fun k : ℕ ↦ (1 / (2 * Real.sqrt δ)) * ((R : ℝ)⁻¹) ^ (k + (M + 1))) := by
    have hg := (summable_geometric_of_lt_one hRinv_nonneg hRinv_lt).mul_left
      ((1 / (2 * Real.sqrt δ)) * ((R : ℝ)⁻¹) ^ (M + 1))
    exact hg.congr fun k ↦ by rw [pow_add]; ring
  have htail_eq :
      modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2) -
          trivariateTaylorReal M
            (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2) =
        ∑' k : ℕ, a (k + (M + 1)) := by
    rw [trivariateTaylorReal_eq_sum_trivariateTaylorHomog, ← hsum.tsum_eq]
    have hsplit := hsum.summable.sum_add_tsum_nat_add (M + 1)
    dsimp only [a] at hsplit ⊢
    linarith
  rw [abs_sub_comm, htail_eq]
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖a (k + (M + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact ha_bound (k + (M + 1))) hgeom
  have h1 : |∑' k : ℕ, a (k + (M + 1))| ≤ ∑' k : ℕ, ‖a (k + (M + 1))‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm_norm
  have h2 : (∑' k : ℕ, ‖a (k + (M + 1))‖) ≤
      ∑' k : ℕ, (1 / (2 * Real.sqrt δ)) * ((R : ℝ)⁻¹) ^ (k + (M + 1)) :=
    hsumm_norm.tsum_le_tsum (fun k ↦ by rw [Real.norm_eq_abs]; exact ha_bound (k + (M + 1))) hgeom
  refine (h1.trans h2).trans_eq ?_
  have hpull : (∑' k : ℕ, (1 / (2 * Real.sqrt δ)) * ((R : ℝ)⁻¹) ^ (k + (M + 1))) =
      (1 / (2 * Real.sqrt δ)) * (((R : ℝ)⁻¹) ^ (M + 1) * ∑' k : ℕ, ((R : ℝ)⁻¹) ^ k) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [pow_add]; ring
  rw [hpull, tsum_geometric_of_lt_one hRinv_nonneg hRinv_lt]; ring

/-! ### Convergent trivariate Taylor series on `greensDomain` -/

private lemma norm_cylRadicandC_sub_zero_le (p₀ Δ : EuclideanSpace ℝ (Fin 3)) {t : ℂ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht : ‖t‖ * ‖Δ‖ ≤ η) (θ₁ : ℝ) :
    ‖cylRadicandC p₀ Δ t θ₁ - cylRadicandC p₀ Δ 0 θ₁‖ ≤
      (4 * |p₀ 0| + 4 * |p₀ 1| + 2 * |p₀ 2| + 5) * η := by
  have hcoord (j : Fin 3) : ‖t * (Δ j : ℂ)‖ ≤ η := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le Δ j) (norm_nonneg t)).trans ht
  have hterm (j : Fin 3) :
      ‖2 * (p₀ j : ℂ) * (t * (Δ j : ℂ)) + (t * (Δ j : ℂ)) ^ 2‖ ≤ 2 * |p₀ j| * η + η ^ 2 := by
    have h1 := norm_add_le (2 * (p₀ j : ℂ) * (t * (Δ j : ℂ))) ((t * (Δ j : ℂ)) ^ 2)
    have h2 : ‖2 * (p₀ j : ℂ) * (t * (Δ j : ℂ))‖ ≤ 2 * |p₀ j| * η := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hcoord j) (by positivity)
    have h3 : ‖(t * (Δ j : ℂ)) ^ 2‖ ≤ η ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2
    linarith
  have hcross :
      ‖2 * ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
          (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))) * (Real.cos θ₁ : ℂ)‖ ≤
        2 * |p₀ 0| * η + 2 * |p₀ 1| * η + 2 * η ^ 2 := by
    have h01 : ‖(p₀ 0 : ℂ) * (t * (Δ 1 : ℂ))‖ ≤ |p₀ 0| * η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hcoord 1
    have h10 : ‖(p₀ 1 : ℂ) * (t * (Δ 0 : ℂ))‖ ≤ |p₀ 1| * η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact hcoord 0
    have hprod : ‖(t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))‖ ≤ η ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul (hcoord 0) (hcoord 1) (norm_nonneg _) hη0
    have hsum : ‖(p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
        (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))‖ ≤ |p₀ 0| * η + |p₀ 1| * η + η ^ 2 := by
      linarith [norm_add_le ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)))
          ((t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))),
        norm_add_le ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ))) ((p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)))]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    have hcos : |Real.cos θ₁| ≤ 1 := Real.abs_cos_le_one θ₁
    nlinarith [norm_nonneg ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
      (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))), abs_nonneg (Real.cos θ₁)]
  have hdiff_eq :
      cylRadicandC p₀ Δ t θ₁ - cylRadicandC p₀ Δ 0 θ₁ =
        (2 * (p₀ 0 : ℂ) * (t * (Δ 0 : ℂ)) + (t * (Δ 0 : ℂ)) ^ 2) +
          (2 * (p₀ 1 : ℂ) * (t * (Δ 1 : ℂ)) + (t * (Δ 1 : ℂ)) ^ 2) -
          2 * ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
            (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))) * (Real.cos θ₁ : ℂ) +
          (2 * (p₀ 2 : ℂ) * (t * (Δ 2 : ℂ)) + (t * (Δ 2 : ℂ)) ^ 2) := by
    rw [cylRadicandC_def, cylRadicandC_def]; ring
  rw [hdiff_eq]
  have htri1 := norm_add_le
    ((2 * (p₀ 0 : ℂ) * (t * (Δ 0 : ℂ)) + (t * (Δ 0 : ℂ)) ^ 2) +
      (2 * (p₀ 1 : ℂ) * (t * (Δ 1 : ℂ)) + (t * (Δ 1 : ℂ)) ^ 2) -
      2 * ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
        (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))) * (Real.cos θ₁ : ℂ))
    (2 * (p₀ 2 : ℂ) * (t * (Δ 2 : ℂ)) + (t * (Δ 2 : ℂ)) ^ 2)
  have htri2 := norm_sub_le
    ((2 * (p₀ 0 : ℂ) * (t * (Δ 0 : ℂ)) + (t * (Δ 0 : ℂ)) ^ 2) +
      (2 * (p₀ 1 : ℂ) * (t * (Δ 1 : ℂ)) + (t * (Δ 1 : ℂ)) ^ 2))
    (2 * ((p₀ 0 : ℂ) * (t * (Δ 1 : ℂ)) + (p₀ 1 : ℂ) * (t * (Δ 0 : ℂ)) +
      (t * (Δ 0 : ℂ)) * (t * (Δ 1 : ℂ))) * (Real.cos θ₁ : ℂ))
  have htri3 := norm_add_le
    (2 * (p₀ 0 : ℂ) * (t * (Δ 0 : ℂ)) + (t * (Δ 0 : ℂ)) ^ 2)
    (2 * (p₀ 1 : ℂ) * (t * (Δ 1 : ℂ)) + (t * (Δ 1 : ℂ)) ^ 2)
  nlinarith [hterm 0, hterm 1, hterm 2, hcross]

/-- Convergent trivariate Taylor series for `modalGreens`: for every `p₀ ∈ greensDomain`,
there exists a radius `ρ > 0` (independent of the azimuthal mode `n : ℤ`) such that for every
displacement `Δ` with `‖Δ‖ < ρ` and every `n : ℤ`, the homogeneous trivariate Taylor series in
`gnbar n` converges to `modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2)`. -/
theorem hasSum_trivariateTaylor_modalGreens {p₀ : EuclideanSpace ℝ (Fin 3)}
    (hp₀ : p₀ ∈ greensDomain) :
    ∃ ρ > 0, ∀ (n : ℤ) (Δ : EuclideanSpace ℝ (Fin 3)), ‖Δ‖ < ρ →
      HasSum
        (fun m : ℕ ↦
          trivariateTaylorHomog m
            (fun a b c ↦ gnbar n a b c (p₀ 0) (p₀ 1) (p₀ 2)) (Δ 0) (Δ 1) (Δ 2))
        (modalGreens n (p₀ 0 + Δ 0) (p₀ 1 + Δ 1) (p₀ 2 + Δ 2)) := by
  let c₀ : ℝ := (p₀ 0 - p₀ 1) ^ 2 + p₀ 2 ^ 2
  have hc₀ : 0 < c₀ := hp₀.2.2
  let L : ℝ := 4 * |p₀ 0| + 4 * |p₀ 1| + 2 * |p₀ 2| + 5
  have hL : 0 < L := by positivity
  let ρ : ℝ := min (1 / 2) (c₀ / (4 * L))
  refine ⟨ρ, lt_min (by norm_num) (by positivity), fun n Δ hΔ ↦ ?_⟩
  have hΔ_half : ‖Δ‖ < 1 / 2 := lt_of_lt_of_le hΔ (min_le_left _ _)
  have hΔ_L : ‖Δ‖ < c₀ / (4 * L) := lt_of_lt_of_le hΔ (min_le_right _ _)
  have hpos : ∀ t ∈ ball (0 : ℂ) 2, ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re := by
    intro t ht θ₁
    have ht_norm : ‖t‖ < 2 := by simpa [Metric.mem_ball] using ht
    let η : ℝ := 2 * ‖Δ‖
    have hdiff := norm_cylRadicandC_sub_zero_le p₀ Δ (η := η) (by positivity)
      (by dsimp [η]; linarith) (mul_le_mul_of_nonneg_right ht_norm.le (norm_nonneg Δ)) θ₁
    have hbase : c₀ ≤ (cylRadicandC p₀ Δ 0 θ₁).re := by
      have h0 : cylRadicandC p₀ Δ 0 θ₁ =
          ((p₀ 0 ^ 2 + p₀ 1 ^ 2 - 2 * p₀ 0 * p₀ 1 * Real.cos θ₁ + p₀ 2 ^ 2 : ℝ) : ℂ) := by
        simpa using cylRadicandC_ofReal p₀ Δ 0 θ₁
      rw [h0, Complex.ofReal_re]
      have hcos : 0 ≤ 2 * p₀ 0 * p₀ 1 * (1 - Real.cos θ₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hp₀.1.le) hp₀.2.1.le)
          (sub_nonneg.mpr (Real.cos_le_one θ₁))
      dsimp [c₀]; linarith
    have hLη : L * η < c₀ / 2 := by
      have hmul := mul_lt_mul_of_pos_left hΔ_L (by positivity : (0 : ℝ) < 2 * L)
      have heq : 2 * L * (c₀ / (4 * L)) = c₀ / 2 := by field_simp [hL.ne']; ring
      dsimp [η]; linarith
    have hre_diff : |(cylRadicandC p₀ Δ t θ₁).re - (cylRadicandC p₀ Δ 0 θ₁).re| ≤
        ‖cylRadicandC p₀ Δ t θ₁ - cylRadicandC p₀ Δ 0 θ₁‖ := by
      simpa using Complex.abs_re_le_norm (cylRadicandC p₀ Δ t θ₁ - cylRadicandC p₀ Δ 0 θ₁)
    linarith [(abs_le.mp (hre_diff.trans hdiff)).1]
  exact hasSum_trivariateTaylor_of_ball n p₀ Δ hp₀ (R := ⟨3 / 2, by norm_num⟩) (R' := 2)
    (show (1 : ℝ) < 3 / 2 by norm_num) (show (3 / 2 : ℝ) < 2 by norm_num) hpos

/-! ### Uniform geometric Taylor error bound for well-separated FMM box pairs -/

private lemma mem_greensDomain_of_fmm_sep {h r₀ r₁₀ x₀ : ℝ} (hh : 0 < h)
    (hr₀ : h / 2 ≤ r₀) (hr₁₀ : h / 2 ≤ r₁₀) (hsep : 2 * h ≤ max |r₀ - r₁₀| |x₀|) :
    WithLp.toLp 2 ![r₀, r₁₀, x₀] ∈ greensDomain := by
  refine (toLp_mem_greensDomain_iff r₀ r₁₀ x₀).mpr ⟨by linarith, by linarith, ?_⟩
  rcases le_max_iff.mp hsep with h1 | h2
  · have : 0 < |r₀ - r₁₀| := by linarith
    nlinarith [sq_abs (r₀ - r₁₀), sq_nonneg x₀]
  · have : 0 < |x₀| := by linarith
    nlinarith [sq_abs x₀, sq_nonneg (r₀ - r₁₀)]

private lemma re_sq_add_sq_ge_of_fmm_sep {h u₀ v₀ du dv : ℝ} {t : ℂ}
    (hh : 0 < h) (hsep : 2 * h ≤ max |u₀| |v₀|) (hdu : |du| ≤ h) (hdv : |dv| ≤ h)
    (ht : ‖t‖ ≤ 11 / 10) :
    (74 / 300 : ℝ) * h ^ 2 ≤
      (((u₀ : ℂ) + t * (du : ℂ)) ^ 2 + ((v₀ : ℂ) + t * (dv : ℂ)) ^ 2).re := by
  have hre_eq :
      (((u₀ : ℂ) + t * (du : ℂ)) ^ 2 + ((v₀ : ℂ) + t * (dv : ℂ)) ^ 2).re =
        (u₀ + t.re * du) ^ 2 + (v₀ + t.re * dv) ^ 2 - t.im ^ 2 * (du ^ 2 + dv ^ 2) := by
    simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add]
    ring
  rw [hre_eq]
  have hab : t.re ^ 2 + t.im ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by
    have hns : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    rw [hns]; nlinarith [norm_nonneg t]
  have hre_le : |t.re| ≤ 11 / 10 := (Complex.abs_re_le_norm t).trans ht
  have hdu_sq : du ^ 2 ≤ h ^ 2 := by nlinarith [abs_le.mp hdu, hh]
  have hdv_sq : dv ^ 2 ≤ h ^ 2 := by nlinarith [abs_le.mp hdv, hh]
  have hpoly : (74 / 300 : ℝ) ≤ (2 - |t.re|) ^ 2 - 2 * t.im ^ 2 := by
    nlinarith [sq_nonneg (|t.re| - 2 / 3), sq_abs t.re]
  have hquad : ∀ {w₀ dw : ℝ}, 2 * h ≤ |w₀| → |dw| ≤ h →
      (2 - |t.re|) ^ 2 * h ^ 2 ≤ (w₀ + t.re * dw) ^ 2 := by
    intro w₀ dw hw₀ hdw
    have htri : |w₀| - |t.re * dw| ≤ |w₀ + t.re * dw| := by
      simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub w₀ (-(t.re * dw))
    have hmul : |t.re * dw| ≤ |t.re| * h := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdw (abs_nonneg _)
    have hnonneg : 0 ≤ (2 - |t.re|) * h := mul_nonneg (by linarith) hh.le
    nlinarith [sq_abs (w₀ + t.re * dw)]
  rcases le_max_iff.mp hsep with hu | hv
  · nlinarith [hquad hu hdu, sq_nonneg (v₀ + t.re * dv), sq_nonneg t.im]
  · nlinarith [hquad hv hdv, sq_nonneg (u₀ + t.re * du), sq_nonneg t.im]

private lemma cylRadicandC_re_ge_of_fmm_sep {h r₀ r₁₀ x₀ Δr Δr₁ Δx : ℝ} {t : ℂ}
    (hh : 0 < h) (hr₀ : h / 2 ≤ r₀) (hr₁₀ : h / 2 ≤ r₁₀)
    (hsep : 2 * h ≤ max |r₀ - r₁₀| |x₀|)
    (hΔr : |Δr| ≤ h / 2) (hΔr₁ : |Δr₁| ≤ h / 2) (hΔx : |Δx| ≤ h)
    (ht : ‖t‖ ≤ 11 / 10) (θ₁ : ℝ) :
    (74 / 300 : ℝ) * h ^ 2 ≤
      (cylRadicandC (WithLp.toLp 2 ![r₀, r₁₀, x₀]) (WithLp.toLp 2 ![Δr, Δr₁, Δx]) t θ₁).re := by
  let rC : ℂ := (r₀ : ℂ) + t * (Δr : ℂ)
  let r₁C : ℂ := (r₁₀ : ℂ) + t * (Δr₁ : ℂ)
  let xC : ℂ := (x₀ : ℂ) + t * (Δx : ℂ)
  have hconv :
      cylRadicandC (WithLp.toLp 2 ![r₀, r₁₀, x₀]) (WithLp.toLp 2 ![Δr, Δr₁, Δx]) t θ₁ =
        ((rC - r₁C) ^ 2 + xC ^ 2) * (((1 + Real.cos θ₁) / 2 : ℝ) : ℂ) +
          ((rC + r₁C) ^ 2 + xC ^ 2) * (((1 - Real.cos θ₁) / 2 : ℝ) : ℂ) := by
    rw [cylRadicandC_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_div,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
    dsimp [rC, r₁C, xC]; ring
  rw [hconv, Complex.add_re, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
  have hsep_plus : 2 * h ≤ max |r₀ + r₁₀| |x₀| := by
    have hle : |r₀ - r₁₀| ≤ |r₀ + r₁₀| := by
      rw [abs_of_pos (by linarith : 0 < r₀ + r₁₀), abs_le]; constructor <;> linarith
    exact hsep.trans (max_le_max_right _ hle)
  have hA : (74 / 300 : ℝ) * h ^ 2 ≤ ((rC - r₁C) ^ 2 + xC ^ 2).re := by
    rw [show rC - r₁C = ((r₀ - r₁₀ : ℝ) : ℂ) + t * ((Δr - Δr₁ : ℝ) : ℂ) by
      dsimp [rC, r₁C]; push_cast; ring]
    exact re_sq_add_sq_ge_of_fmm_sep hh hsep ((abs_sub Δr Δr₁).trans (by linarith)) hΔx ht
  have hB : (74 / 300 : ℝ) * h ^ 2 ≤ ((rC + r₁C) ^ 2 + xC ^ 2).re := by
    rw [show rC + r₁C = ((r₀ + r₁₀ : ℝ) : ℂ) + t * ((Δr + Δr₁ : ℝ) : ℂ) by
      dsimp [rC, r₁C]; push_cast; ring]
    exact re_sq_add_sq_ge_of_fmm_sep hh hsep_plus ((abs_add_le Δr Δr₁).trans (by linarith)) hΔx ht
  nlinarith [Real.neg_one_le_cos θ₁, Real.cos_le_one θ₁]

/-- Convergence of the trivariate Taylor series for well-separated FMM box pairs across all
azimuthal modes `n : ℤ`. -/
theorem hasSum_trivariateTaylor_modalGreens_of_fmm_sep
    {h r₀ r₁₀ x₀ Δr Δr₁ Δx : ℝ} (hh : 0 < h) (hr₀ : h / 2 ≤ r₀) (hr₁₀ : h / 2 ≤ r₁₀)
    (hsep : 2 * h ≤ max |r₀ - r₁₀| |x₀|)
    (hΔr : |Δr| ≤ h / 2) (hΔr₁ : |Δr₁| ≤ h / 2) (hΔx : |Δx| ≤ h) (n : ℤ) :
    HasSum
      (fun m : ℕ ↦ trivariateTaylorHomog m (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx)
      (modalGreens n (r₀ + Δr) (r₁₀ + Δr₁) (x₀ + Δx)) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r₀, r₁₀, x₀]
  let Δ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Δr, Δr₁, Δx]
  have hp₀ : p₀ ∈ greensDomain := mem_greensDomain_of_fmm_sep hh hr₀ hr₁₀ hsep
  have hδ : 0 < (74 / 300 : ℝ) * h ^ 2 := by positivity
  have hpos : ∀ t ∈ ball (0 : ℂ) (11 / 10), ∀ θ₁ : ℝ, 0 < (cylRadicandC p₀ Δ t θ₁).re :=
    fun t ht θ₁ ↦ lt_of_lt_of_le hδ
      (cylRadicandC_re_ge_of_fmm_sep hh hr₀ hr₁₀ hsep hΔr hΔr₁ hΔx
        (by simpa [Metric.mem_ball] using ht : ‖t‖ < 11 / 10).le θ₁)
  simpa [p₀, Δ] using
    hasSum_trivariateTaylor_of_ball n p₀ Δ hp₀ (R := ⟨21 / 20, by norm_num⟩) (R' := 11 / 10)
      (show (1 : ℝ) < 21 / 20 by norm_num) (show (21 / 20 : ℝ) < 11 / 10 by norm_num) hpos

/-- Uniform geometric Taylor truncation error bound for well-separated FMM box pairs:
whenever `0 < h`, `h / 2 ≤ r₀`, `h / 2 ≤ r₁₀`, `2 * h ≤ max |r₀ - r₁₀| |x₀|`,
`|Δr| ≤ h / 2`, `|Δr₁| ≤ h / 2`, and `|Δx| ≤ h`, the degree-`M` trivariate Taylor approximation
converges geometrically with rate `20 / 21` uniformly across all azimuthal modes `n : ℤ`. -/
theorem abs_trivariateTaylorReal_sub_modalGreens_le_of_fmm_sep
    {h r₀ r₁₀ x₀ Δr Δr₁ Δx : ℝ} (hh : 0 < h) (hr₀ : h / 2 ≤ r₀) (hr₁₀ : h / 2 ≤ r₁₀)
    (hsep : 2 * h ≤ max |r₀ - r₁₀| |x₀|)
    (hΔr : |Δr| ≤ h / 2) (hΔr₁ : |Δr₁| ≤ h / 2) (hΔx : |Δx| ≤ h)
    (n : ℤ) (M : ℕ) :
    |trivariateTaylorReal M (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx -
        modalGreens n (r₀ + Δr) (r₁₀ + Δr₁) (x₀ + Δx)| ≤
      (21 / (2 * Real.sqrt ((74 / 300) * h ^ 2))) * (20 / 21 : ℝ) ^ (M + 1) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r₀, r₁₀, x₀]
  let Δ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Δr, Δr₁, Δx]
  have hp₀ : p₀ ∈ greensDomain := mem_greensDomain_of_fmm_sep hh hr₀ hr₁₀ hsep
  have hδ : 0 < (74 / 300 : ℝ) * h ^ 2 := by positivity
  have hpos : ∀ t ∈ ball (0 : ℂ) (11 / 10), ∀ θ₁ : ℝ,
      (74 / 300 : ℝ) * h ^ 2 ≤ (cylRadicandC p₀ Δ t θ₁).re :=
    fun t ht θ₁ ↦ cylRadicandC_re_ge_of_fmm_sep hh hr₀ hr₁₀ hsep hΔr hΔr₁ hΔx
      (by simpa [Metric.mem_ball] using ht : ‖t‖ < 11 / 10).le θ₁
  let R : ℝ≥0 := ⟨21 / 20, by norm_num⟩
  have hbound := abs_trivariateTaylorReal_sub_modalGreens_le_of_ball n M p₀ Δ hp₀
    (R := R) (R' := 11 / 10) (δ := (74 / 300) * h ^ 2)
    (show (1 : ℝ) < 21 / 20 by norm_num) (show (21 / 20 : ℝ) < 11 / 10 by norm_num) hδ hpos
  have hbound' :
      |trivariateTaylorReal M (fun a b c ↦ gnbar n a b c r₀ r₁₀ x₀) Δr Δr₁ Δx -
          modalGreens n (r₀ + Δr) (r₁₀ + Δr₁) (x₀ + Δx)| ≤
        (1 / (2 * Real.sqrt ((74 / 300) * h ^ 2))) *
          (((R : ℝ)⁻¹) ^ (M + 1) / (1 - (R : ℝ)⁻¹)) := by
    simpa [p₀, Δ] using hbound
  refine hbound'.trans_eq ?_
  have hRinv : ((R : ℝ)⁻¹) = (20 / 21 : ℝ) := by change (21 / 20 : ℝ)⁻¹ = 20 / 21; norm_num
  rw [hRinv]
  ring

end Papers.arxiv_2301_01179
