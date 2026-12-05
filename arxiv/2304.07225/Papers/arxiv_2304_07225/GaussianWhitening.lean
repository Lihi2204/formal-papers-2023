/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07225.Defs

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Cholesky Whitening Nesting, Single-Agent LLR Recursion, and Innovation Independence

This module formalizes Section 5.1 (single-agent log-likelihood ratio motivation and recursive
Cholesky whitening decomposition) and the general Gaussian whitening independence foundation used
in Section 6.1 (Theorem 3) of João Domingos and João Xavier,
*"Distributed detection of ARMA signals"* (`arXiv:2304.07225v1`).

## Main declarations

* `Papers.arxiv_2304_07225.choleskyFactor_submatrix_castLE`,
  `Papers.arxiv_2304_07225.whitenVec_castLE`, `Papers.arxiv_2304_07225.whitenVec_eq_whitenStep`:
  leading-principal nesting of `choleskyFactor` and horizon consistency of `whitenVec`.
* `Papers.arxiv_2304_07225.singleAgentLLR`,
  `Papers.arxiv_2304_07225.singleAgentLLR_eq_whitened`,
  `Papers.arxiv_2304_07225.singleAgentLLR_succ`,
  `Papers.arxiv_2304_07225.rcdUpdate_fin_one_eq_singleAgentLLR`: exact equivalence between the
  single-agent quadratic log-likelihood statistic, its whitened inner-product form, its scalar
  innovation recursion, and the $N = 1$ RCD detector.
* `Papers.arxiv_2304_07225.sum_whitenVec_dotProduct_self_eq`: cumulative whitened network energy
  identity $\sum_{i=1}^N \|\widehat{\pmb{\theta}}_i(k)\|^2 = \sum_{m=0}^k \sum_{i=1}^N
  \widehat{\theta}_i(m)^2$.
* `Papers.arxiv_2304_07225.whitenStep_iIndepFun_gaussianReal`,
  `Papers.arxiv_2304_07225.whitenStep_isStandardGaussianWGN`: Cholesky whitening transforms any
  process-level spatially independent zero-mean positive-definite Gaussian noise into i.i.d.
  $\mathcal{N}(0, 1)$ innovations across agents and time.

## Source correspondence

* Section 5.1, eqs. (498)–(567): `singleAgentLLR`, `singleAgentLLR_eq_whitened`,
  `choleskyFactor_submatrix_castLE`, `whitenVec_castLE`, `whitenVec_eq_whitenStep`,
  `singleAgentLLR_zero`, `singleAgentLLR_succ`, `rcdUpdate_fin_one_eq_singleAgentLLR`.
* Section 6, eqs. (722), (809), (979): `sum_whitenVec_dotProduct_self_eq`,
  `whitenStep_iIndepFun_gaussianReal`, `whitenStep_isStandardGaussianWGN`.

## Formalization Notes

None in Section 5.1; for Section 6.1 eq. (809), `HasSpatiallyIndepGaussianNoise` provides the
process-level spatial independence across agents needed for `whitenStep_isStandardGaussianWGN`
(see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_07225

open MeasureTheory Matrix ProbabilityTheory
open scoped Topology NNReal

/-! ### 1. Projections and Nesting of Cholesky Whitening Operators -/

/-- Agent-wise independence projection of `HasSpatiallyIndepGaussianNoise`. -/
theorem HasSpatiallyIndepGaussianNoise.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) :
    iIndepFun (fun i ω k ↦ n i k ω) P := by
  rw [hasSpatiallyIndepGaussianNoise_def] at hn; exact hn.1

/-- Finite-horizon Gaussian law projection of `HasSpatiallyIndepGaussianNoise`. -/
theorem HasSpatiallyIndepGaussianNoise.hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (i : Fin N) (k : ℕ) : HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ n i r ω) P := by
  rw [hasSpatiallyIndepGaussianNoise_def] at hn; exact hn.2.1 i k

/-- Zero-mean projection of `HasSpatiallyIndepGaussianNoise`. -/
theorem HasSpatiallyIndepGaussianNoise.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (i : Fin N) (k : ℕ) : ∫ ω, n i k ω ∂P = 0 := by
  rw [hasSpatiallyIndepGaussianNoise_def] at hn; exact hn.2.2.1 i k

/-- Covariance positive-definiteness projection of `HasSpatiallyIndepGaussianNoise`. -/
theorem HasSpatiallyIndepGaussianNoise.posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (i : Fin N) (k : ℕ) : (noiseCov P n i k).PosDef := by
  rw [hasSpatiallyIndepGaussianNoise_def] at hn; exact hn.2.2.2 i k

/-- Leading principal submatrices of positive-definite noise covariances stay positive definite.
-/
theorem noiseCov_posDef_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} {i : Fin N} {k k' : ℕ}
    (hpd' : (noiseCov P n i k').PosDef) (hk : k ≤ k') :
    (noiseCov P n i k).PosDef := by
  have hsub : (noiseCov P n i k').submatrix
      (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)) =
      noiseCov P n i k := by ext r s; simp only [Matrix.submatrix_apply, noiseCov_apply]; rfl
  rw [← hsub]; exact hpd'.submatrix (Fin.castLE_injective _)

/-- **Cholesky nesting**: the leading $(k + 1) \times (k + 1)$ submatrix of `choleskyFactor` at
horizon $k' \ge k$ coincides with `choleskyFactor` at horizon $k$ (eq. (526)). -/
theorem choleskyFactor_submatrix_castLE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) {k k' : ℕ} (hk : k ≤ k')
    (hpd' : (noiseCov P n i k').PosDef) (hpd : (noiseCov P n i k).PosDef) :
    (choleskyFactor P n i k' hpd').submatrix
        (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)) =
      choleskyFactor P n i k hpd := by
  let L' := choleskyFactor P n i k' hpd'
  have hL' := choleskyFactor_isPosDiagLowerTriangular P n i k' hpd'
  have hgram : (L'.submatrix (Fin.castLE (Nat.succ_le_succ hk))
        (Fin.castLE (Nat.succ_le_succ hk))) *
      (L'.submatrix (Fin.castLE (Nat.succ_le_succ hk))
        (Fin.castLE (Nat.succ_le_succ hk)))ᵀ = noiseCov P n i k := by
    rw [← Matrix.IsLowerTriangular.submatrix_castLE_mul_transpose hL'.isLowerTriangular
      (Nat.succ_le_succ hk), choleskyFactor_mul_transpose]
    ext r s; simp only [Matrix.submatrix_apply, noiseCov_apply]; rfl
  exact eq_choleskyFactor_of_isPosDiagLowerTriangular P n i k hpd
    (hL'.submatrix (fun _ _ h ↦ h)) hgram

/-- Additivity of `whitenVec` in the input trajectory (`y = θ + n` under $H_1$). -/
theorem whitenVec_add {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℕ → ℝ) :
    whitenVec L (fun t ↦ x t + y t) = whitenVec L x + whitenVec L y := by
  simp only [whitenVec_def]
  exact Matrix.mulVec_add L⁻¹ (fun r : Fin (k + 1) ↦ x r) (fun r : Fin (k + 1) ↦ y r)

/-- Additivity of `whitenStep` in the input trajectory (`y = θ + n` under $H_1$). -/
theorem whitenStep_add {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (x y : ℕ → ℝ) :
    whitenStep L (fun t ↦ x t + y t) = whitenStep L x + whitenStep L y := by
  simp only [whitenStep_def]
  exact congrFun (Matrix.mulVec_add L⁻¹ (fun r : Fin (k + 1) ↦ x r) (fun r : Fin (k + 1) ↦ y r))
    (Fin.last k)

/-- Restriction of `whitenVec` to a leading principal submatrix agrees with leading coordinates. -/
theorem whitenVec_submatrix_castLE {k k' : ℕ} (hk : k ≤ k')
    {L' : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℝ} (hL' : L'.IsPosDiagLowerTriangular)
    (z : ℕ → ℝ) (r : Fin (k + 1)) :
    whitenVec (L'.submatrix (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)))
        z r =
      whitenVec L' z (Fin.castLE (Nat.succ_le_succ hk) r) := by
  let e : Fin (k + 1) → Fin (k' + 1) := Fin.castLE (Nat.succ_le_succ hk)
  let L := L'.submatrix e e
  have hL : L.IsPosDiagLowerTriangular := hL'.submatrix (fun _ _ h ↦ h)
  have hLmul : L *ᵥ (fun s : Fin (k + 1) ↦ whitenVec L' z (e s)) = fun s : Fin (k + 1) ↦ z s := by
    ext a
    have ha : (L' *ᵥ whitenVec L' z) (e a) = z a := by
      rw [whitenVec_def, Matrix.mulVec_mulVec, hL'.mul_inv, Matrix.one_mulVec]; rfl
    rw [← ha]; simp only [Matrix.mulVec, dotProduct, L, Matrix.submatrix_apply]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun c _ hc ↦ by
        have hle : k + 1 ≤ c.1 := by
          by_contra hlt
          exact hc (Finset.mem_image.mpr ⟨⟨c.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        have hlt_ea : e a < c := Fin.lt_def.mpr (by have := a.2; dsimp [e]; omega)
        rw [show L' (e a) c = 0 from
          hL'.isLowerTriangular (OrderDual.toDual_lt_toDual.mpr hlt_ea), zero_mul],
      Finset.sum_image (fun _ _ _ _ hxy ↦ Fin.castLE_injective _ hxy)]
  have hvec : whitenVec L z = fun s : Fin (k + 1) ↦ whitenVec L' z (e s) := by
    rw [whitenVec_def, ← hLmul, Matrix.mulVec_mulVec, hL.inv_mul, Matrix.one_mulVec]
  exact congrFun hvec r

/-- Consistency of `whitenVec` across horizons $k \le k'$ (eqs. (530)–(535)). -/
theorem whitenVec_castLE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) {k k' : ℕ} (hk : k ≤ k')
    (hpd' : (noiseCov P n i k').PosDef) (hpd : (noiseCov P n i k).PosDef)
    (z : ℕ → ℝ) (r : Fin (k + 1)) :
    whitenVec (choleskyFactor P n i k hpd) z r =
      whitenVec (choleskyFactor P n i k' hpd') z (Fin.castLE (Nat.succ_le_succ hk) r) := by
  rw [← choleskyFactor_submatrix_castLE P n i hk hpd' hpd]
  exact whitenVec_submatrix_castLE hk (choleskyFactor_isPosDiagLowerTriangular P n i k' hpd') z r

/-- Coordinate $r$ of `whitenVec` coincides with scalar innovation `whitenStep` (eqs. (552)–(557)).
-/
theorem whitenVec_eq_whitenStep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) {k : ℕ}
    (hpd : (noiseCov P n i k).PosDef) (z : ℕ → ℝ) (r : Fin (k + 1)) :
    whitenVec (choleskyFactor P n i k hpd) z r =
      whitenStep (choleskyFactor P n i r.1 (noiseCov_posDef_of_le hpd (Nat.le_of_lt_succ r.2)))
        z := by
  have hle : r.1 ≤ k := Nat.le_of_lt_succ r.2
  have hlast : Fin.castLE (Nat.succ_le_succ hle) (Fin.last r.1) = r := Fin.ext rfl
  rw [whitenStep_def, ← whitenVec_def, ← hlast]
  exact (whitenVec_castLE P n i hle hpd (noiseCov_posDef_of_le hpd hle) z (Fin.last r.1)).symm

/-! ### 2. Single-Agent Log-Likelihood Statistic and Cumulative Whitened Energy -/

/-- Exact single-agent Gaussian log-likelihood ratio statistic at horizon $k$ (Section 5.1,
eq. (498)):
$l_i(k) = \pmb{\theta}_i(k)^T \pmb{\Sigma}_i(k)^{-1} \pmb{y}_i(k)
  - \frac{1}{2}\pmb{\theta}_i(k)^T \pmb{\Sigma}_i(k)^{-1} \pmb{\theta}_i(k)$. -/
def singleAgentLLR {k : ℕ} (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (θ y : ℕ → ℝ) : ℝ :=
  (fun r : Fin (k + 1) ↦ θ r) ⬝ᵥ (S⁻¹ *ᵥ fun r : Fin (k + 1) ↦ y r) -
    ((fun r : Fin (k + 1) ↦ θ r) ⬝ᵥ (S⁻¹ *ᵥ fun r : Fin (k + 1) ↦ θ r)) / 2

/-- Definitional unfolding of `singleAgentLLR`. -/
theorem singleAgentLLR_def {k : ℕ} (S : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (θ y : ℕ → ℝ) :
    singleAgentLLR S θ y =
      (fun r : Fin (k + 1) ↦ θ r) ⬝ᵥ (S⁻¹ *ᵥ fun r : Fin (k + 1) ↦ y r) -
        ((fun r : Fin (k + 1) ↦ θ r) ⬝ᵥ (S⁻¹ *ᵥ fun r : Fin (k + 1) ↦ θ r)) / 2 := by rfl

/-- Whitened inner-product form of the single-agent log-likelihood ratio (Section 5.1, eq. (510)):
$l_i(k) = \widehat{\pmb{\theta}}_i(k)^T \widehat{\pmb{y}}_i(k)
  - \frac{1}{2}\widehat{\pmb{\theta}}_i(k)^T \widehat{\pmb{\theta}}_i(k)$. -/
theorem singleAgentLLR_eq_whitened {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (hpd : (noiseCov P n i k).PosDef)
    (θ y : ℕ → ℝ) :
    singleAgentLLR (noiseCov P n i k) θ y =
      whitenVec (choleskyFactor P n i k hpd) θ ⬝ᵥ whitenVec (choleskyFactor P n i k hpd) y -
        (whitenVec (choleskyFactor P n i k hpd) θ ⬝ᵥ
          whitenVec (choleskyFactor P n i k hpd) θ) / 2 := by
  let L := choleskyFactor P n i k hpd
  have hL := choleskyFactor_isPosDiagLowerTriangular P n i k hpd
  have hquad : ∀ u v : Fin (k + 1) → ℝ,
      u ⬝ᵥ ((noiseCov P n i k)⁻¹ *ᵥ v) = (L⁻¹ *ᵥ u) ⬝ᵥ (L⁻¹ *ᵥ v) := by
    intro u v
    rw [← choleskyFactor_mul_transpose P n i k hpd, hL.transpose_inv_mul_inv,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [singleAgentLLR_def, hquad, hquad, whitenVec_def, whitenVec_def]

/-- Sum-of-innovations expansion of `singleAgentLLR` over $0 \le m \le k$. -/
theorem singleAgentLLR_eq_sum_whitenStep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : ∀ m, (noiseCov P n i m).PosDef) (θ y : ℕ → ℝ) :
    singleAgentLLR (noiseCov P n i k) θ y =
      ∑ m ∈ Finset.range (k + 1),
        (whitenStep (choleskyFactor P n i m (hpd m)) θ *
            whitenStep (choleskyFactor P n i m (hpd m)) y -
          (whitenStep (choleskyFactor P n i m (hpd m)) θ) ^ 2 / 2) := by
  rw [singleAgentLLR_eq_whitened P n i k (hpd k) θ y]
  simp only [dotProduct, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hθ := whitenVec_eq_whitenStep P n i (hpd k) θ r
  have hy := whitenVec_eq_whitenStep P n i (hpd k) y r
  have hch : choleskyFactor P n i r.1 (noiseCov_posDef_of_le (hpd k) (Nat.le_of_lt_succ r.2)) =
      choleskyFactor P n i r.1 (hpd r.1) := by
    simp [choleskyFactor_def]
  rw [hθ, hy, hch, sq]

/-- Base step $k = 0$ of the single-agent LLR recursion (Section 5.1, eq. (538)). -/
theorem singleAgentLLR_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (hpd : ∀ m, (noiseCov P n i m).PosDef) (θ y : ℕ → ℝ) :
    singleAgentLLR (noiseCov P n i 0) θ y =
      whitenStep (choleskyFactor P n i 0 (hpd 0)) θ *
          whitenStep (choleskyFactor P n i 0 (hpd 0)) y -
        (whitenStep (choleskyFactor P n i 0 (hpd 0)) θ) ^ 2 / 2 := by
  simpa using singleAgentLLR_eq_sum_whitenStep P n i 0 hpd θ y

/-- Recursive update of the single-agent log-likelihood statistic (Section 5.1, eq. (538)):
$l_i(k + 1) = l_i(k) + \widehat{\theta}_i(k + 1)\,\widehat{y}_i(k + 1)
  - \frac{1}{2}\widehat{\theta}_i(k + 1)^2$. -/
theorem singleAgentLLR_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (hpd : ∀ m, (noiseCov P n i m).PosDef)
    (θ y : ℕ → ℝ) (k : ℕ) :
    singleAgentLLR (noiseCov P n i (k + 1)) θ y =
      singleAgentLLR (noiseCov P n i k) θ y +
        (whitenStep (choleskyFactor P n i (k + 1) (hpd (k + 1))) θ *
            whitenStep (choleskyFactor P n i (k + 1) (hpd (k + 1))) y -
          (whitenStep (choleskyFactor P n i (k + 1) (hpd (k + 1))) θ) ^ 2 / 2) := by
  rw [singleAgentLLR_eq_sum_whitenStep P n i (k + 1) hpd θ y, Finset.sum_range_succ,
    ← singleAgentLLR_eq_sum_whitenStep P n i k hpd θ y]

/-- For a single-agent network ($N = 1$, $W = I_1$), `rcdUpdate` coincides identically with the
exact Gaussian log-likelihood ratio statistic `singleAgentLLR` (Section 5.1, L556). -/
theorem rcdUpdate_fin_one_eq_singleAgentLLR {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : Fin 1 → ℕ → Ω → ℝ) (hpd : ∀ i m, (noiseCov P n i m).PosDef)
    (θ y : Fin 1 → ℕ → ℝ) (k : ℕ) :
    rcdUpdate (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun m i ↦ whitenStep (choleskyFactor P n i m (hpd i m)) (θ i))
        (fun m i ↦ whitenStep (choleskyFactor P n i m (hpd i m)) (y i)) k 0 =
      singleAgentLLR (noiseCov P n 0 k) (θ 0) (y 0) := by
  induction k with
  | zero =>
    rw [rcdUpdate_zero, singleAgentLLR_zero P n 0 (hpd 0) (θ 0) (y 0)]
  | succ k ih =>
    rw [rcdUpdate_succ, Matrix.one_mulVec, Pi.add_apply, ih,
      singleAgentLLR_succ P n 0 (hpd 0) (θ 0) (y 0) k]

/-- Cumulative whitened network energy identity (Section 6, eqs. (722) & (979)):
$\sum_{i=1}^N \|\widehat{\pmb{\theta}}_i(k)\|^2
  = \sum_{m=0}^k \sum_{i=1}^N \widehat{\theta}_i(m)^2$. -/
theorem sum_whitenVec_dotProduct_self_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (hpd : ∀ i m, (noiseCov P n i m).PosDef)
    (θ : Fin N → ℕ → ℝ) (k : ℕ) :
    (∑ i : Fin N,
        whitenVec (choleskyFactor P n i k (hpd i k)) (θ i) ⬝ᵥ
          whitenVec (choleskyFactor P n i k (hpd i k)) (θ i)) =
      ∑ m ∈ Finset.range (k + 1), ∑ i : Fin N,
        (whitenStep (choleskyFactor P n i m (hpd i m)) (θ i)) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hθ := whitenVec_eq_whitenStep P n i (hpd i k) (θ i) r
  have hch : choleskyFactor P n i r.1 (noiseCov_posDef_of_le (hpd i k) (Nat.le_of_lt_succ r.2)) =
      choleskyFactor P n i r.1 (hpd i r.1) := by
    simp [choleskyFactor_def]
  rw [hθ, hch, sq]

/-! ### 3. Whitened Innovation Independence and Standard Normal Law -/

/-- Zero mean of the whitened finite-horizon noise vector under `HasSpatiallyIndepGaussianNoise`.
-/
theorem whitenVec_vecMean_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (i : Fin N) (k : ℕ) :
    vecMean P (fun ω ↦ whitenVec (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ n i t ω)) =
      0 := by
  let L := choleskyFactor P n i k (hn.posDef i k)
  have hmean0 : vecMean P (fun ω (r : Fin (k + 1)) ↦ n i r.1 ω) = 0 := by
    ext r; exact hn.integral_eq_zero i r.1
  have hvec : (fun ω ↦ whitenVec L (fun t ↦ n i t ω)) =
      fun ω ↦ L⁻¹ *ᵥ (fun r : Fin (k + 1) ↦ n i r.1 ω) := by ext ω r; rw [whitenVec_def]
  rw [hvec, vecMean_mulVec L⁻¹ (fun r ↦ ((hn.hasGaussianLaw i k).eval r).integrable),
    hmean0, Matrix.mulVec_zero]

/-- Identity covariance of a single agent's whitened finite-horizon noise vector. -/
theorem whitenVec_vecCov_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (i : Fin N) (k : ℕ) :
    vecCov P (fun ω ↦ whitenVec (choleskyFactor P n i k (hn.posDef i k)) (fun t ↦ n i t ω)) =
      1 := by
  let L := choleskyFactor P n i k (hn.posDef i k)
  have hL := choleskyFactor_isPosDiagLowerTriangular P n i k (hn.posDef i k)
  let : IsProbabilityMeasure P := (hn.hasGaussianLaw i k).isProbabilityMeasure
  have hvec : (fun ω ↦ whitenVec L (fun t ↦ n i t ω)) =
      fun ω ↦ L⁻¹ *ᵥ (fun r : Fin (k + 1) ↦ n i r.1 ω) := by ext ω r; rw [whitenVec_def]
  have hLt : Lᵀ * (L⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hL.inv_mul, Matrix.transpose_one]
  rw [hvec, vecCov_mulVec L⁻¹ (fun r ↦ ((hn.hasGaussianLaw i k).eval r).memLp_two),
    ← noiseCov_def P n i k, ← choleskyFactor_mul_transpose P n i k (hn.posDef i k)]
  calc L⁻¹ * (L * Lᵀ) * (L⁻¹)ᵀ = (L⁻¹ * L) * (Lᵀ * (L⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL.inv_mul, hLt, Matrix.one_mul]

/-- Zero mean of the scalar whitened innovation $\widehat{n}_i(r)$. -/
theorem whitenStep_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (i : Fin N) (r : ℕ) :
    ∫ ω, whitenStep (choleskyFactor P n i r (hn.posDef i r)) (fun t ↦ n i t ω) ∂P = 0 := by
  have h := congrFun (whitenVec_vecMean_eq_zero hn i r) (Fin.last r)
  simp only [vecMean_apply, whitenVec_def, Pi.zero_apply] at h; simpa only [whitenStep_def] using h

private lemma hasSpatiallyIndepGaussianNoise_joint_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n)
    (k : ℕ) : HasGaussianLaw (fun ω (i : Fin N) (r : Fin (k + 1)) ↦ n i r.1 ω) P :=
  iIndepFun.hasGaussianLaw (fun i ↦ hn.hasGaussianLaw i k) <|
    hn.iIndepFun.comp (fun _ (f : ℕ → ℝ) (r : Fin (k + 1)) ↦ f r.1)
      (fun _ ↦ measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)

/-- Joint Gaussian law of the stacked whitened innovation vector across `Fin N × Fin (k + 1)`. -/
theorem whitenStep_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (k : ℕ) :
    HasGaussianLaw (fun ω (p : Fin N × Fin (k + 1)) ↦
      whitenStep (choleskyFactor P n p.1 p.2.1 (hn.posDef p.1 p.2.1)) (fun t ↦ n p.1 t ω)) P := by
  let T : (Fin N → Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin N × Fin (k + 1) → ℝ) :=
    { toFun := fun x p ↦ ((choleskyFactor P n p.1 k (hn.posDef p.1 k))⁻¹ *ᵥ x p.1) p.2
      map_add' := fun _ _ ↦ by ext _; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext _; simp [Matrix.mulVec_smul] }
  have hfun : (T.toContinuousLinearMap ∘ fun ω (i : Fin N) (r : Fin (k + 1)) ↦ n i r.1 ω) =
      fun ω (p : Fin N × Fin (k + 1)) ↦
        whitenStep (choleskyFactor P n p.1 p.2.1 (hn.posDef p.1 p.2.1)) (fun t ↦ n p.1 t ω) := by
    ext ω ⟨i, r⟩
    have h := whitenVec_eq_whitenStep P n i (hn.posDef i k) (fun t ↦ n i t ω) r
    rw [whitenVec_def] at h; exact h
  rw [← hfun]
  exact (hasSpatiallyIndepGaussianNoise_joint_hasGaussianLaw hn k).map T.toContinuousLinearMap

/-- Covariance matrix of the stacked whitened innovation vector is the identity matrix. -/
theorem whitenStep_vecCov_diag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (k : ℕ) :
    vecCov P (fun ω (p : Fin N × Fin (k + 1)) ↦
      whitenStep (choleskyFactor P n p.1 p.2.1 (hn.posDef p.1 p.2.1)) (fun t ↦ n p.1 t ω)) = 1 := by
  have hG := whitenStep_hasGaussianLaw hn k
  ext ⟨i, r⟩ ⟨j, s⟩; rw [vecCov_apply]
  by_cases hij : i = j
  · subst hij
    have hcov := congrFun (congrFun (whitenVec_vecCov_eq_one hn i k) r) s
    simp only [vecCov_apply, Matrix.one_apply, whitenVec_eq_whitenStep P n i (hn.posDef i k)]
      at hcov
    simpa [Matrix.one_apply] using hcov
  · rw [Matrix.one_apply_ne (fun h ↦ hij (congrArg Prod.fst h))]
    let φ : (a : Fin N) → (m : ℕ) → (ℕ → ℝ) → ℝ :=
      fun a m x ↦ whitenStep (choleskyFactor P n a m (hn.posDef a m)) x
    have hφ : ∀ a m, Measurable (φ a m) := fun a m ↦ by
      simp only [φ, whitenStep_def, Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun t _ ↦ measurable_const.mul (measurable_pi_apply t.1)
    exact ((hn.iIndepFun.indepFun hij).comp (hφ i r.1) (hφ j s.1)).covariance_eq_zero
      ((hG.eval (i, r)).memLp_two) ((hG.eval (j, s)).memLp_two)

/-- **Whitening independence and standard normal marginals**: the whitened innovations
$\widehat{n}_i(r)$ are independent across $(i, r) \in \mathrm{Fin}\,N \times \mathrm{Fin}(k + 1)$
with $\mathcal{N}(0, 1)$ marginals. -/
theorem whitenStep_iIndepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) (k : ℕ) :
    iIndepFun (fun (p : Fin N × Fin (k + 1)) ω ↦
        whitenStep (choleskyFactor P n p.1 p.2.1 (hn.posDef p.1 p.2.1)) (fun t ↦ n p.1 t ω)) P ∧
      ∀ (i : Fin N) (r : ℕ),
        HasLaw (fun ω ↦ whitenStep (choleskyFactor P n i r (hn.posDef i r)) (fun t ↦ n i t ω))
          (gaussianReal 0 1) P := by
  have hG := whitenStep_hasGaussianLaw hn k; have hcov := whitenStep_vecCov_diag hn k
  refine ⟨hG.iIndepFun_of_covariance_eq_zero fun p q hpq ↦ by
    simpa [vecCov_apply, Matrix.one_apply, hpq] using congrFun (congrFun hcov p) q, fun i r ↦ ?_⟩
  have hGe : HasGaussianLaw (fun ω ↦
      whitenStep (choleskyFactor P n i r (hn.posDef i r)) (fun t ↦ n i t ω)) P :=
    (whitenStep_hasGaussianLaw hn r).eval (i, Fin.last r)
  have hvar : Var[fun ω ↦
      whitenStep (choleskyFactor P n i r (hn.posDef i r)) (fun t ↦ n i t ω); P] = 1 := by
    have hc := congrFun (congrFun (whitenStep_vecCov_diag hn r) (i, Fin.last r)) (i, Fin.last r)
    simpa [vecCov_apply, covariance_self hGe.aemeasurable] using hc
  refine ⟨hGe.aemeasurable, ?_⟩
  rw [hGe.map_eq_gaussianReal, whitenStep_integral_eq_zero hn i r, hvar, Real.toNNReal_one]

/-- Process-level whitening equivalence: the whitened innovation process satisfies
`IsStandardGaussianWGN`. -/
theorem whitenStep_isStandardGaussianWGN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {n : Fin N → ℕ → Ω → ℝ} (hn : HasSpatiallyIndepGaussianNoise P n) :
    IsStandardGaussianWGN P
      (fun i r ω ↦ whitenStep (choleskyFactor P n i r (hn.posDef i r)) (fun t ↦ n i t ω)) := by
  rw [isStandardGaussianWGN_def]
  refine ⟨?_, fun i r ↦ (whitenStep_iIndepFun_gaussianReal hn r).2 i r⟩
  rw [iIndepFun_iff_finset]; intro s
  let K : ℕ := s.sup Prod.snd
  let g : s → Fin N × Fin (K + 1) :=
    fun p ↦ (p.1.1, ⟨p.1.2, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) p.2)⟩)
  exact (whitenStep_iIndepFun_gaussianReal hn K).1.precomp (g := g) fun a b hab ↦
    Subtype.ext (Prod.ext (congrArg (fun x ↦ x.1) hab) (congrArg (fun x ↦ x.2.1) hab))

end Papers.arxiv_2304_07225
