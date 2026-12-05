module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.PeriodicDuhamel

import PaperLib.Analysis.Fourier.PeriodicSobolev.Embeddings
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Molecular Beam Epitaxy Spectral Differential Operators, Potentials, and Free Energy Coercivity

This module formalizes the periodic spectral differential operators ($\partial_{x_j}$, $\nabla$,
$\nabla \cdot$, $\partial_{x_i}\partial_{x_j}$, $\Delta^2$), the Molecular Beam Epitaxy (MBE)
gradient potentials with and without slope selection, their Fréchet Riesz fluxes and monotonicity
bounds, and the MBE free energy functional with integrability and global coercivity lower bounds
from Section 3.1 of Dianming Hou, Lili Ju, and Zhonghua Qiao, *Energy-Dissipative Spectral
Renormalization Exponential Integrator Method for Gradient Flow Problems* (`arXiv:2310.00824`,
`ETD-TDSR.tex`, lines 442--462) on periodic tori $[0, L]^d$
(`UnitAddTorus.PeriodicSobolev d L m`, `0 < L`).

## Main declarations

* **Spectral partial derivatives, gradient, divergence, Hessian, and biharmonic operator**:
  `periodicFreqCoord`, `periodicPartialDerivL`, `norm_periodicPartialDerivL_le`,
  `inner_toL2_periodicPartialDerivL_skew`, `periodicGradVec`,
  `integral_norm_sq_periodicGradVec_eq_periodicGradEnergy`, `periodicDivL`,
  `inner_neg_toL2_periodicDivL_eq_sum_inner_periodicPartialDerivL`, `periodicHessianEntry`,
  `periodicBiharmonicL`, `periodicLaplacianL_comp_periodicLaplacianL`,
  `inner_toL2_periodicBiharmonicL_eq_inner_periodicLaplacianL`,
  `periodicGradEnergy_le_mul_norm_sq_periodicLaplacianL`.
* **MBE gradient potentials, fluxes, monotonicity, and free energy coercivity**:
  `mbeSlopePotential`, `mbeSlopePotential_eq_zero_iff`, `mbeSlopeFlux`,
  `hasFDerivAt_mbeSlopePotential`, `mbeSlopeFlux_oneSidedLipschitz`, `mbeNoSlopePotential`,
  `mbeNoSlopePotential_bounds`, `mbeNoSlopeFlux`, `hasFDerivAt_mbeNoSlopePotential`,
  `norm_mbeNoSlopeFlux_sub_le`, `mbeNoSlopeFlux_oneSidedLipschitz`, `mbeFreeEnergy`,
  `mbeFreeEnergy_const`, `mbe_integrable_slopePotential_periodicGradVec`,
  `mbeFreeEnergy_slope_nonneg`, `mbe_integrable_noSlopePotential_periodicGradVec`,
  `mbeFreeEnergy_noSlope_lower_bound`, `mbeFreeEnergy_noSlope_ge_neg_half_gradEnergy`.

## Source correspondence

* `ETD-TDSR.tex`:
  * Section 3.1, `\label{MBE_p}` (lines 442--462):
    `periodicPartialDerivL`, `periodicGradVec`, `periodicDivL`, `periodicBiharmonicL`,
    `inner_toL2_periodicBiharmonicL_eq_inner_periodicLaplacianL`,
    `periodicGradEnergy_le_mul_norm_sq_periodicLaplacianL`, `mbeSlopePotential`, `mbeSlopeFlux`,
    `hasFDerivAt_mbeSlopePotential`, `mbeNoSlopePotential`, `mbeNoSlopePotential_bounds`,
    `mbeNoSlopeFlux`, `hasFDerivAt_mbeNoSlopePotential`, `mbeFreeEnergy`,
    `mbeFreeEnergy_slope_nonneg`, `mbeFreeEnergy_noSlope_lower_bound`,
    `mbeFreeEnergy_noSlope_ge_neg_half_gradEnergy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_00824

open Filter MeasureTheory Metric NumericalAnalysis Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Spectral Partial Derivatives, Gradient, Divergence, Hessian, and Biharmonic -/

/-- Scaled $j$-th Fourier wavevector coordinate $\xi_{k, j} = 2\pi k_j / L$ on $[0, L]^d$. -/
def periodicFreqCoord {d : ℕ} (L : ℝ) (j : Fin d) (k : Fin d → ℤ) : ℝ :=
  2 * Real.pi * (k j : ℝ) / L

/-- Definitional unfolding of `periodicFreqCoord`. -/
theorem periodicFreqCoord_def {d : ℕ} (L : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    periodicFreqCoord L j k = 2 * Real.pi * (k j : ℝ) / L := by rfl

@[simp] theorem periodicFreqCoord_zero {d : ℕ} (L : ℝ) (j : Fin d) :
    periodicFreqCoord L j (0 : Fin d → ℤ) = 0 := by simp [periodicFreqCoord_def]

@[simp] theorem periodicFreqCoord_neg {d : ℕ} (L : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    periodicFreqCoord L j (-k) = -periodicFreqCoord L j k := by
  simp [periodicFreqCoord_def, neg_div]

/-- Each squared coordinate frequency is bounded above by `periodicFreqSq L k`. -/
theorem periodicFreqCoord_sq_le_periodicFreqSq {d : ℕ} (L : ℝ) (j : Fin d) (k : Fin d → ℤ) :
    periodicFreqCoord L j k ^ 2 ≤ periodicFreqSq L k := by
  rw [periodicFreqCoord_def, periodicFreqSq_def]
  exact Finset.single_le_sum (f := fun i : Fin d ↦ (2 * Real.pi * (k i : ℝ) / L) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Euclidean sum of squared coordinate frequencies equals `periodicFreqSq L k`. -/
theorem sum_sq_periodicFreqCoord {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    ∑ j : Fin d, periodicFreqCoord L j k ^ 2 = periodicFreqSq L k := by
  rw [periodicFreqSq_def]; rfl

private theorem periodicPartialDeriv_term_le {d : ℕ} (L : ℝ) (m : ℕ) (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    (1 + periodicFreqSq L k) ^ m * ((-periodicFreqCoord L j k * torusSinCoeff u.val k) ^ 2 +
        (periodicFreqCoord L j k * torusCosCoeff u.val k) ^ 2) ≤
      (1 + periodicFreqSq L k) ^ (m + 1) *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
  have h1 : periodicFreqCoord L j k ^ 2 ≤ 1 + periodicFreqSq L k := by
    linarith [periodicFreqCoord_sq_le_periodicFreqSq L j k]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (one_add_periodicFreqSq_pow_pos L m k).le)
    (show 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 by positivity) using 1 <;> ring

/-- Continuous linear $j$-th spectral coordinate partial derivative
$\partial_{x_j} : H^{m+1}_{\mathrm{per}}([0, L]^d) \to H^m_{\mathrm{per}}([0, L]^d)$. -/
def periodicPartialDerivL (d : ℕ) (L : ℝ) [hL : Fact (0 < L)] (m : ℕ) (j : Fin d) :
    PeriodicSobolev d L (m + 1) →L[ℝ] PeriodicSobolev d L m :=
  let f : PeriodicSobolev d L (m + 1) → PeriodicSobolev d L m := fun u ↦
    PeriodicSobolev.ofRealFourierCoeffs
      (fun k ↦ -periodicFreqCoord L j k * torusSinCoeff u.val k)
      (fun k ↦ periodicFreqCoord L j k * torusCosCoeff u.val k)
      (fun k ↦ by rw [periodicFreqCoord_neg, torusSinCoeff_neg]; ring)
      (fun k ↦ by rw [periodicFreqCoord_neg, torusCosCoeff_neg]; ring)
      (Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L m k).le (by positivity))
        (periodicPartialDeriv_term_le L m j u) ((memPeriodicSobolev_iff L (m + 1) u.val).1 u.mem))
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by
          simp only [f, PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
            torusSinCoeff_add_periodic hL.out, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
          ring)
        (fun k ↦ by
          simp only [f, PeriodicSobolev.val_add, torusSinCoeff_add_periodic hL.out,
            torusCosCoeff_add_periodic hL.out, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
          ring)
      map_smul' := fun r u ↦ PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
          torusCosCoeff_smul_periodic hL.out, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          torusSinCoeff_smul_periodic hL.out]; ring)
        (fun k ↦ by simp only [f, RingHom.id_apply, PeriodicSobolev.val_smul,
          torusSinCoeff_smul_periodic hL.out, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
          torusCosCoeff_smul_periodic hL.out]; ring) }
    1 fun u ↦ by
      rw [one_mul]; change ‖f u‖ ≤ ‖u‖
      have hsq : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := hasSum_le (fun k ↦ by
        simp only [f, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]; rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (periodicPartialDeriv_term_le L m j u k)
          (pow_nonneg hL.out.le d))
        (PeriodicSobolev.hasSum_norm_sq (f u)) (PeriodicSobolev.hasSum_norm_sq u)
      nlinarith [norm_nonneg (f u), norm_nonneg u]

/-- Sobolev norm contraction `‖periodicPartialDerivL d L m j u‖ ≤ ‖u‖`. -/
theorem norm_periodicPartialDerivL_le {d : ℕ} (L : ℝ) [Fact (0 < L)] (m : ℕ) (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) : ‖periodicPartialDerivL d L m j u‖ ≤ ‖u‖ := by
  have hop : ‖periodicPartialDerivL d L m j‖ ≤ 1 := by
    unfold periodicPartialDerivL; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((periodicPartialDerivL d L m j).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg u)).trans_eq (one_mul _))

/-- Periodic divergence $\nabla \cdot G = \sum_{j=1}^d \partial_{x_j} G_j$. -/
def periodicDivL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (G : Fin d → PeriodicSobolev d L (m + 1)) : PeriodicSobolev d L m :=
  ∑ j : Fin d, periodicPartialDerivL d L m j (G j)

/-- Second-order spectral Hessian entry $\partial_{x_i} \partial_{x_j} \phi \in
H^2_{\mathrm{per}}([0, L]^d)$ for $\phi \in H^4_{\mathrm{per}}([0, L]^d)$. -/
def periodicHessianEntry (d : ℕ) (L : ℝ) [Fact (0 < L)] (i j : Fin d) :
    PeriodicSobolev d L 4 →L[ℝ] PeriodicSobolev d L 2 :=
  (periodicPartialDerivL d L 2 i).comp (periodicPartialDerivL d L 3 j)

@[simp] theorem periodicHessianEntry_apply {d : ℕ} {L : ℝ} [Fact (0 < L)] (i j : Fin d)
    (φ : PeriodicSobolev d L 4) :
    periodicHessianEntry d L i j φ =
      periodicPartialDerivL d L 2 i (periodicPartialDerivL d L 3 j φ) := by rfl

/-- Fourth-order periodic biharmonic operator $\Delta^2 : H^{m+4}_{\mathrm{per}}([0, L]^d) \to
H^m_{\mathrm{per}}([0, L]^d)$ with Fourier symbol $|2\pi k / L|^4$. -/
def periodicBiharmonicL (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    PeriodicSobolev d L (m + 4) →L[ℝ] PeriodicSobolev d L m :=
  periodicMultiplierCLM (d := d) (L := L) (m := m) (s := 2) (fun k ↦ (periodicFreqSq L k) ^ 2)
    (fun _ ↦ by simp) ⟨1, fun k ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact pow_le_pow_left₀ (periodicFreqSq_nonneg L k) (by linarith) 2⟩

section SpectralCalculus
variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

@[simp] theorem torusCosCoeff_periodicPartialDerivL {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusCosCoeff (periodicPartialDerivL d L m j u).val k =
      -periodicFreqCoord L j k * torusSinCoeff u.val k := by
  unfold periodicPartialDerivL
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp] theorem torusSinCoeff_periodicPartialDerivL {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) (k : Fin d → ℤ) :
    torusSinCoeff (periodicPartialDerivL d L m j u).val k =
      periodicFreqCoord L j k * torusCosCoeff u.val k := by
  unfold periodicPartialDerivL
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `periodicPartialDerivL` commutes with `PeriodicSobolev.toLower`. -/
theorem periodicPartialDerivL_toLower {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (j : Fin d)
    (u : PeriodicSobolev d L (m₂ + 1)) :
    periodicPartialDerivL d L m₁ j (PeriodicSobolev.toLower (Nat.add_le_add_right hm 1) u) =
      PeriodicSobolev.toLower hm (periodicPartialDerivL d L m₂ j u) :=
  PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (by simp) (by simp)

/-- Zero spatial mean of `periodicPartialDerivL d L m j u` on `[0, L]^d`. -/
@[simp] theorem periodicMean_val_periodicPartialDerivL {m : ℕ} (j : Fin d)
    (u : PeriodicSobolev d L (m + 1)) :
    periodicMean (periodicPartialDerivL d L m j u).val = 0 := by
  rw [periodicMean_def, torusCosCoeff_periodicPartialDerivL, periodicFreqCoord_zero, neg_zero,
    zero_mul]

/-- Skew-adjoint integration-by-parts identity for `periodicPartialDerivL` on `[0, L]^d`. -/
theorem inner_toL2_periodicPartialDerivL_skew (j : Fin d) (u v : PeriodicSobolev d L 1) :
    ⟪PeriodicSobolev.toL2 (periodicPartialDerivL d L 0 j u), PeriodicSobolev.toL2 v⟫_ℝ =
      -⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 (periodicPartialDerivL d L 0 j v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  refine ((hasSum_inner_periodicBoxMeasure hL.out (periodicPartialDerivL d L 0 j u).val
    v.val).congr_fun fun _ ↦ ?_).unique
    (hasSum_inner_periodicBoxMeasure hL.out u.val (periodicPartialDerivL d L 0 j v).val).neg
  simp only [torusCosCoeff_periodicPartialDerivL, torusSinCoeff_periodicPartialDerivL]; ring

/-- Spectral partial derivatives vanish on spatially constant Sobolev fields. -/
@[simp, grind =] theorem periodicPartialDerivL_const {m : ℕ} (j : Fin d) (c : ℝ) :
    periodicPartialDerivL d L m j (periodicConstSobolev d L (m + 1) c) = 0 := by
  refine PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_periodicPartialDerivL, torusSinCoeff_periodicConstSobolev,
      PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out]
    by_cases hk : k = 0 <;> simp [hk]
  · simp only [torusSinCoeff_periodicPartialDerivL, torusCosCoeff_periodicConstSobolev,
      PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out]
    by_cases hk : k = 0 <;> simp [hk]

/-- Symmetry of mixed spectral partial derivatives $\partial_{x_i} \partial_{x_j} u =
\partial_{x_j} \partial_{x_i} u$. -/
theorem periodicPartialDerivL_comm {m : ℕ} (i j : Fin d) (u : PeriodicSobolev d L (m + 2)) :
    periodicPartialDerivL d L m i (periodicPartialDerivL d L (m + 1) j u) =
      periodicPartialDerivL d L m j (periodicPartialDerivL d L (m + 1) i u) :=
  PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (fun _ ↦ by simp; ring)
    (fun _ ↦ by simp; ring)

/-- Symmetry of the spectral Hessian $\partial_{x_i} \partial_{x_j} \phi =
\partial_{x_j} \partial_{x_i} \phi$. -/
theorem periodicHessianEntry_symm (i j : Fin d) (φ : PeriodicSobolev d L 4) :
    periodicHessianEntry d L i j φ = periodicHessianEntry d L j i φ :=
  periodicPartialDerivL_comm i j φ

/-- Parseval gradient norm identity $\sum_{j=1}^d \|\partial_{x_j} u\|_{L^2}^2 =
\mathrm{periodicGradEnergy}\,d\,L\,u$. -/
theorem sum_norm_sq_periodicPartialDerivL_eq_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    ∑ j : Fin d, ‖PeriodicSobolev.toL2 (periodicPartialDerivL d L 0 j u)‖ ^ 2 =
      periodicGradEnergy d L u := by
  simp only [PeriodicSobolev.toL2_apply]
  refine (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    hasSum_norm_sq_periodicBoxMeasure hL.out (periodicPartialDerivL d L 0 j u).val).unique
    ((hasSum_periodicGradEnergy u).congr_fun fun k ↦ ?_)
  rw [← sum_sq_periodicFreqCoord, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- Laplacian decomposition identity $\sum_{j=1}^d \partial_{x_j}^2 u = \Delta u$ in
`PeriodicSobolev d L m`. -/
theorem sum_periodicPartialDerivL_self_eq_periodicLaplacianL {m : ℕ}
    (u : PeriodicSobolev d L (m + 2)) :
    ∑ j : Fin d, periodicPartialDerivL d L m j (periodicPartialDerivL d L (m + 1) j u) =
      periodicLaplacianL d L m u := by
  refine PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [← PeriodicSobolev.cosCoeffCLM_apply, map_sum, torusCosCoeff_periodicLaplacianL,
      ← sum_sq_periodicFreqCoord, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  · rw [← PeriodicSobolev.sinCoeffCLM_apply, map_sum, torusSinCoeff_periodicLaplacianL,
      ← sum_sq_periodicFreqCoord, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- Trace of the spectral Hessian equals the periodic Laplacian
$\sum_{j=1}^d \partial_{x_j}^2 \phi = \Delta\phi$. -/
theorem sum_diag_periodicHessianEntry (φ : PeriodicSobolev d L 4) :
    ∑ j : Fin d, periodicHessianEntry d L j j φ = periodicLaplacianL d L 2 φ :=
  sum_periodicPartialDerivL_self_eq_periodicLaplacianL φ

/-- Definitional unfolding of `periodicDivL`. -/
theorem periodicDivL_def {m : ℕ} (G : Fin d → PeriodicSobolev d L (m + 1)) :
    periodicDivL d L m G = ∑ j : Fin d, periodicPartialDerivL d L m j (G j) := by rfl

/-- Zero spatial mean of `periodicDivL d L m G` on `[0, L]^d`. -/
@[simp] theorem periodicMean_val_periodicDivL {m : ℕ} (G : Fin d → PeriodicSobolev d L (m + 1)) :
    periodicMean (periodicDivL d L m G).val = 0 := by
  rw [periodicMean_def, ← PeriodicSobolev.cosCoeffCLM_apply, periodicDivL_def, map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [PeriodicSobolev.cosCoeffCLM_apply, ← periodicMean_def,
      periodicMean_val_periodicPartialDerivL]

/-- Divergence integration-by-parts identity on `[0, L]^d`. -/
theorem inner_neg_toL2_periodicDivL_eq_sum_inner_periodicPartialDerivL
    (G : Fin d → PeriodicSobolev d L 1) (v : PeriodicSobolev d L 1) :
    ⟪-PeriodicSobolev.toL2 (periodicDivL d L 0 G), PeriodicSobolev.toL2 v⟫_ℝ =
      ∑ j : Fin d, ⟪PeriodicSobolev.toL2 (G j),
        PeriodicSobolev.toL2 (periodicPartialDerivL d L 0 j v)⟫_ℝ := by
  rw [periodicDivL_def, map_sum, inner_neg_left, sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_toL2_periodicPartialDerivL_skew, neg_neg]

/-- Pointwise Euclidean gradient vector field $\nabla u(x) \in \mathbb{R}^d$ of
`u : PeriodicSobolev d L 1`. -/
@[expose] def periodicGradVec (u : PeriodicSobolev d L 1) (x : UnitAddTorus (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (periodicPartialDerivL d L 0 j u).val x

@[simp, grind =] theorem periodicGradVec_apply (u : PeriodicSobolev d L 1)
    (x : UnitAddTorus (Fin d)) (j : Fin d) :
    (periodicGradVec u x).ofLp j = (periodicPartialDerivL d L 0 j u).val x := rfl

/-- Pointwise squared Euclidean norm of `periodicGradVec u x`. -/
theorem norm_sq_periodicGradVec (u : PeriodicSobolev d L 1) (x : UnitAddTorus (Fin d)) :
    ‖periodicGradVec u x‖ ^ 2 = ∑ j : Fin d, ((periodicPartialDerivL d L 0 j u).val x) ^ 2 := by
  rw [periodicGradVec, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Almost-everywhere vanishing of `periodicGradVec` on spatially constant Sobolev fields. -/
theorem periodicGradVec_const_ae (c : ℝ) :
    (fun x ↦ periodicGradVec (periodicConstSobolev d L 1 c) x) =ᵐ[periodicBoxMeasure d L]
      fun _ ↦ 0 := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with x hx
  ext j; rw [periodicGradVec_apply, periodicPartialDerivL_const, PeriodicSobolev.val_zero, hx,
    Pi.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]

/-- Almost-everywhere linearity of `periodicGradVec` with respect to subtraction. -/
theorem periodicGradVec_sub_ae (u v : PeriodicSobolev d L 1) :
    (fun x ↦ periodicGradVec (u - v) x) =ᵐ[periodicBoxMeasure d L]
      fun x ↦ periodicGradVec u x - periodicGradVec v x := by
  filter_upwards [eventually_all.2 fun j : Fin d ↦
    Lp.coeFn_sub (periodicPartialDerivL d L 0 j u).val
      (periodicPartialDerivL d L 0 j v).val] with x hx
  ext j
  rw [periodicGradVec_apply, map_sub, PeriodicSobolev.val_sub, hx j, Pi.sub_apply,
    WithLp.ofLp_sub, Pi.sub_apply, periodicGradVec_apply, periodicGradVec_apply]

/-- Integrability of `x ↦ ‖periodicGradVec u x‖ ^ 2` on `periodicBoxMeasure d L`. -/
theorem integrable_norm_sq_periodicGradVec (u : PeriodicSobolev d L 1) :
    Integrable (fun x ↦ ‖periodicGradVec u x‖ ^ 2) (periodicBoxMeasure d L) := by
  simp_rw [norm_sq_periodicGradVec]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (Lp.memLp (periodicPartialDerivL d L 0 j u).val).integrable_sq

/-- Physical-to-spectral Dirichlet energy identity
$\int_{[0, L]^d} \|\nabla u(x)\|_2^2\,dx = \mathrm{periodicGradEnergy}\,d\,L\,u$. -/
theorem integral_norm_sq_periodicGradVec_eq_periodicGradEnergy (u : PeriodicSobolev d L 1) :
    ∫ x, ‖periodicGradVec u x‖ ^ 2 ∂(periodicBoxMeasure d L) = periodicGradEnergy d L u := by
  simp_rw [norm_sq_periodicGradVec]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (Lp.memLp (periodicPartialDerivL d L 0 j u).val).integrable_sq]
  have hcoord (j : Fin d) :
      ∫ x, ((periodicPartialDerivL d L 0 j u).val x) ^ 2 ∂(periodicBoxMeasure d L) =
        ‖PeriodicSobolev.toL2 (periodicPartialDerivL d L 0 j u)‖ ^ 2 := by
    rw [PeriodicSobolev.toL2_apply, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
  simp_rw [hcoord]; exact sum_norm_sq_periodicPartialDerivL_eq_periodicGradEnergy u

@[simp] theorem torusCosCoeff_periodicBiharmonicL {m : ℕ} (u : PeriodicSobolev d L (m + 4))
    (k : Fin d → ℤ) : torusCosCoeff (periodicBiharmonicL d L m u).val k =
      (periodicFreqSq L k) ^ 2 * torusCosCoeff u.val k := by
  unfold periodicBiharmonicL; rw [torusCosCoeff_periodicMultiplierCLM]

@[simp] theorem torusSinCoeff_periodicBiharmonicL {m : ℕ} (u : PeriodicSobolev d L (m + 4))
    (k : Fin d → ℤ) : torusSinCoeff (periodicBiharmonicL d L m u).val k =
      (periodicFreqSq L k) ^ 2 * torusSinCoeff u.val k := by
  unfold periodicBiharmonicL; rw [torusSinCoeff_periodicMultiplierCLM]

/-- Iterated Laplacian factorization $\Delta(\Delta u) = \Delta^2 u$. -/
theorem periodicLaplacianL_comp_periodicLaplacianL {m : ℕ} (u : PeriodicSobolev d L (m + 4)) :
    periodicLaplacianL d L m (periodicLaplacianL d L (m + 2) u) = periodicBiharmonicL d L m u :=
  PeriodicSobolev.ext <| eq_of_torusCoeff_eq_periodic hL.out (fun _ ↦ by simp; ring)
    (fun _ ↦ by simp; ring)

/-- Biharmonic integration-by-parts identity
$\langle \Delta^2 u, v \rangle_{L^2} = \langle \Delta u, \Delta v \rangle_{L^2}$. -/
theorem inner_toL2_periodicBiharmonicL_eq_inner_periodicLaplacianL (u : PeriodicSobolev d L 4)
    (v : PeriodicSobolev d L 2) :
    ⟪PeriodicSobolev.toL2 (periodicBiharmonicL d L 0 u), PeriodicSobolev.toL2 v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) u)),
        PeriodicSobolev.toL2 (periodicLaplacianL d L 0 v)⟫_ℝ := by
  simp only [PeriodicSobolev.toL2_apply]
  refine ((hasSum_inner_periodicBoxMeasure hL.out (periodicBiharmonicL d L 0 u).val
    v.val).congr_fun fun _ ↦ ?_).unique (hasSum_inner_periodicBoxMeasure hL.out
      (periodicLaplacianL d L 0 (PeriodicSobolev.toLower (by omega) u)).val
      (periodicLaplacianL d L 0 v).val)
  simp only [torusCosCoeff_periodicBiharmonicL, torusSinCoeff_periodicBiharmonicL,
    torusCosCoeff_periodicLaplacianL, torusSinCoeff_periodicLaplacianL,
    PeriodicSobolev.val_toLower]; ring

@[simp] theorem periodicMean_val_periodicBiharmonicL {m : ℕ} (u : PeriodicSobolev d L (m + 4)) :
    periodicMean (periodicBiharmonicL d L m u).val = 0 := by
  rw [periodicMean_def, torusCosCoeff_periodicBiharmonicL, periodicFreqSq_zero,
    zero_pow two_ne_zero, zero_mul]

/-- Sharp torus gradient-Laplacian interpolation inequality
$\|\nabla u\|_{L^2([0, L]^d)}^2 \le (L / (2\pi))^2 \|\Delta u\|_{L^2([0, L]^d)}^2$. -/
theorem periodicGradEnergy_le_mul_norm_sq_periodicLaplacianL (u : PeriodicSobolev d L 2) :
    periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) u) ≤
      (L / (2 * Real.pi)) ^ 2 * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 u)‖ ^ 2 := by
  rw [PeriodicSobolev.toL2_apply]
  refine hasSum_le (fun k ↦ ?_)
    (hasSum_periodicGradEnergy (PeriodicSobolev.toLower (m₁ := 1) (by omega) u))
    ((hasSum_norm_sq_periodicBoxMeasure hL.out
      (periodicLaplacianL d L 0 u).val).mul_left ((L / (2 * Real.pi)) ^ 2))
  rw [PeriodicSobolev.val_toLower, torusCosCoeff_periodicLaplacianL,
    torusSinCoeff_periodicLaplacianL]
  by_cases hk : k = 0
  · subst hk; simp
  · have hinv : (L / (2 * Real.pi)) ^ 2 * (2 * Real.pi / L) ^ 2 = 1 := by
      field_simp [hL.out.ne', Real.pi_ne_zero]
    have hmul1 : 1 ≤ (L / (2 * Real.pi)) ^ 2 * periodicFreqSq L k :=
      hinv ▸ mul_le_mul_of_nonneg_left (two_pi_div_sq_le_periodicFreqSq L hk) (sq_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hL.out.le d) (periodicFreqSq_nonneg L k))
      (show 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 by positivity)]

end SpectralCalculus

/-! ### 2. MBE Gradient Potentials, Flux Maps, Monotonicity, and Free Energy Coercivity -/

private theorem hasFDerivAt_norm_sq_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) : HasFDerivAt (fun q : E ↦ ‖q‖ ^ 2) (innerSL ℝ ((2 : ℝ) • p)) p := by
  have h := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
  rw [show (fun q : E ↦ ⟪id q, id q⟫_ℝ) = fun q ↦ ‖q‖ ^ 2 from funext real_inner_self_eq_norm_sq]
    at h
  refine h.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm v p]; ring

/-- MBE slope-selection gradient potential density $F_{\mathrm{slope}}(p) =
\frac{1}{4}(\|p\|_2^2 - 1)^2$ on $\mathbb{R}^d$. -/
def mbeSlopePotential {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 4 : ℝ) * (‖p‖ ^ 2 - 1) ^ 2

/-- Definitional unfolding of `mbeSlopePotential`. -/
theorem mbeSlopePotential_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    mbeSlopePotential p = (1 / 4 : ℝ) * (‖p‖ ^ 2 - 1) ^ 2 := by rfl

@[simp, grind =] theorem mbeSlopePotential_zero {d : ℕ} :
    mbeSlopePotential (0 : EuclideanSpace ℝ (Fin d)) = 1 / 4 := by simp [mbeSlopePotential_def]

/-- Global nonnegativity $0 \le F_{\mathrm{slope}}(p)$ of `mbeSlopePotential`. -/
theorem mbeSlopePotential_nonneg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mbeSlopePotential p := by rw [mbeSlopePotential_def]; positivity

/-- Zero-locus characterization of `mbeSlopePotential`: $F_{\mathrm{slope}}(p) = 0 \iff
\|p\|_2 = 1$. -/
theorem mbeSlopePotential_eq_zero_iff {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    mbeSlopePotential p = 0 ↔ ‖p‖ = 1 := by
  rw [mbeSlopePotential_def]
  exact ⟨fun h ↦ by
    have hsq : ‖p‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg p], fun h ↦ by rw [h]; norm_num⟩

/-- MBE slope-selection nonlinear flux $\nabla F_{\mathrm{slope}}(p) = (\|p\|_2^2 - 1)\,p$. -/
def mbeSlopeFlux {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (‖p‖ ^ 2 - 1) • p

/-- Definitional unfolding of `mbeSlopeFlux`. -/
theorem mbeSlopeFlux_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    mbeSlopeFlux p = (‖p‖ ^ 2 - 1) • p := by rfl

@[simp, grind =] theorem mbeSlopeFlux_zero {d : ℕ} :
    mbeSlopeFlux (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [mbeSlopeFlux_def]

/-- Continuity of `mbeSlopeFlux` on $\mathbb{R}^d$. -/
theorem continuous_mbeSlopeFlux {d : ℕ} :
    Continuous (mbeSlopeFlux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  unfold mbeSlopeFlux; fun_prop

/-- Fréchet Riesz differentiability of `mbeSlopePotential` with gradient `mbeSlopeFlux p`. -/
theorem hasFDerivAt_mbeSlopePotential {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt mbeSlopePotential (innerSL ℝ (mbeSlopeFlux p)) p := by
  have hg : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (s - 1) ^ 2)
      ((1 / 4 : ℝ) * (2 * (‖p‖ ^ 2 - 1) ^ (2 - 1) * 1)) (‖p‖ ^ 2) :=
    (((hasDerivAt_id (‖p‖ ^ 2)).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)
  refine (hg.comp_hasFDerivAt p (hasFDerivAt_norm_sq_real p)).congr_fderiv ?_; ext v
  simp only [smul_apply, innerSL_apply_apply, mbeSlopeFlux, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]; ring

/-- Global one-sided monotonicity lower bound
$-\|p - q\|_2^2 \le \langle \nabla F_{\mathrm{slope}}(p) - \nabla F_{\mathrm{slope}}(q),
p - q \rangle$ on $\mathbb{R}^d$. -/
theorem mbeSlopeFlux_oneSidedLipschitz {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    -‖p - q‖ ^ 2 ≤ ⟪mbeSlopeFlux p - mbeSlopeFlux q, p - q⟫_ℝ := by
  have hcubic : ⟪(‖p‖ ^ 2) • p - (‖q‖ ^ 2) • q, p - q⟫_ℝ =
      (1 / 2 : ℝ) * (‖p‖ ^ 2 + ‖q‖ ^ 2) * ‖p - q‖ ^ 2 +
        (1 / 2 : ℝ) * (‖p‖ ^ 2 - ‖q‖ ^ 2) ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; rw [norm_sub_sq_real, real_inner_comm p q]; ring
  rw [show mbeSlopeFlux p - mbeSlopeFlux q = ((‖p‖ ^ 2) • p - (‖q‖ ^ 2) • q) - (p - q) by
    simp only [mbeSlopeFlux, sub_smul, one_smul]; abel,
    inner_sub_left, real_inner_self_eq_norm_sq, hcubic]
  nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖q‖, sq_nonneg ‖p - q‖, sq_nonneg (‖p‖ ^ 2 - ‖q‖ ^ 2)]

/-- MBE without-slope-selection epitaxial gradient potential
$F_{\mathrm{noSlope}}(p) = -\frac{1}{2}\ln(1 + \|p\|_2^2)$ on $\mathbb{R}^d$. -/
def mbeNoSlopePotential {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 + ‖p‖ ^ 2)

@[simp, grind =] theorem mbeNoSlopePotential_zero {d : ℕ} :
    mbeNoSlopePotential (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [mbeNoSlopePotential]

/-- Two-sided logarithmic bounds $-\frac{1}{2}\|p\|_2^2 \le F_{\mathrm{noSlope}}(p) \le 0$. -/
theorem mbeNoSlopePotential_bounds {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    -(1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ mbeNoSlopePotential p ∧ mbeNoSlopePotential p ≤ 0 := by
  have hnn : 0 ≤ Real.log (1 + ‖p‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖p‖])
  have hle : Real.log (1 + ‖p‖ ^ 2) ≤ ‖p‖ ^ 2 :=
    (Real.log_le_iff_le_exp (by positivity)).2 (by linarith [Real.add_one_le_exp (‖p‖ ^ 2)])
  dsimp [mbeNoSlopePotential]; exact ⟨by linarith, by linarith⟩

/-- MBE without-slope-selection nonlinear flux
$\nabla F_{\mathrm{noSlope}}(p) = -(1 + \|p\|_2^2)^{-1}\,p$. -/
def mbeNoSlopeFlux {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(1 + ‖p‖ ^ 2)⁻¹ • p

/-- Definitional unfolding of `mbeNoSlopeFlux`. -/
theorem mbeNoSlopeFlux_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    mbeNoSlopeFlux p = -(1 + ‖p‖ ^ 2)⁻¹ • p := by rfl

@[simp, grind =] theorem mbeNoSlopeFlux_zero {d : ℕ} :
    mbeNoSlopeFlux (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [mbeNoSlopeFlux_def]

/-- Continuity of `mbeNoSlopeFlux` on $\mathbb{R}^d$. -/
theorem continuous_mbeNoSlopeFlux {d : ℕ} :
    Continuous (mbeNoSlopeFlux : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have hne : ∀ p : EuclideanSpace ℝ (Fin d), 1 + ‖p‖ ^ 2 ≠ 0 := fun _ ↦ by positivity
  unfold mbeNoSlopeFlux; fun_prop (disch := assumption)

/-- Fréchet Riesz differentiability of `mbeNoSlopePotential` with gradient `mbeNoSlopeFlux p`. -/
theorem hasFDerivAt_mbeNoSlopePotential {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt mbeNoSlopePotential (innerSL ℝ (mbeNoSlopeFlux p)) p := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hg : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + s))
      (-(1 / 2 : ℝ) * (1 / (1 + ‖p‖ ^ 2))) (‖p‖ ^ 2) :=
    (((hasDerivAt_id (‖p‖ ^ 2)).const_add 1).log hpos.ne').const_mul (-(1 / 2 : ℝ))
  refine (hg.comp_hasFDerivAt p (hasFDerivAt_norm_sq_real p)).congr_fderiv ?_; ext v
  simp only [smul_apply, innerSL_apply_apply, mbeNoSlopeFlux, neg_smul, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; field_simp [hpos.ne']

/-- Global `1`-Lipschitz continuity $\|\nabla F_{\mathrm{noSlope}}(p) -
\nabla F_{\mathrm{noSlope}}(q)\|_2 \le \|p - q\|_2$ on $\mathbb{R}^d$. -/
theorem norm_mbeNoSlopeFlux_sub_le {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    ‖mbeNoSlopeFlux p - mbeNoSlopeFlux q‖ ≤ ‖p - q‖ := by
  have hp : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hq : 0 < 1 + ‖q‖ ^ 2 := by positivity
  have hprod : 0 < (1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2) := mul_pos hp hq
  have hident : ((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) • (mbeNoSlopeFlux p - mbeNoSlopeFlux q) =
      -(p - q) + ((‖p‖ ^ 2) • q - (‖q‖ ^ 2) • p) := by
    ext i; simp only [mbeNoSlopeFlux, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.neg_apply, smul_eq_mul]; field_simp [hp.ne', hq.ne']; ring
  have haux_sq : ‖(‖p‖ ^ 2) • q - (‖q‖ ^ 2) • p‖ ^ 2 = (‖p‖ * ‖q‖ * ‖p - q‖) ^ 2 := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)),
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    conv_rhs => rw [mul_pow, norm_sub_sq_real p q]
    rw [real_inner_comm q p]; ring
  have haux : ‖(‖p‖ ^ 2) • q - (‖q‖ ^ 2) • p‖ = ‖p‖ * ‖q‖ * ‖p - q‖ := by
    nlinarith [haux_sq, norm_nonneg ((‖p‖ ^ 2) • q - (‖q‖ ^ 2) • p),
      mul_nonneg (mul_nonneg (norm_nonneg p) (norm_nonneg q)) (norm_nonneg (p - q))]
  refine le_of_mul_le_mul_left (a := (1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) ?_ hprod
  calc ((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) * ‖mbeNoSlopeFlux p - mbeNoSlopeFlux q‖
      = ‖((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) • (mbeNoSlopeFlux p - mbeNoSlopeFlux q)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hprod]
    _ ≤ ‖-(p - q)‖ + ‖(‖p‖ ^ 2) • q - (‖q‖ ^ 2) • p‖ := by rw [hident]; exact norm_add_le _ _
    _ = (1 + ‖p‖ * ‖q‖) * ‖p - q‖ := by rw [norm_neg, haux]; ring
    _ ≤ ((1 + ‖p‖ ^ 2) * (1 + ‖q‖ ^ 2)) * ‖p - q‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ * ‖q‖)])
          (norm_nonneg _)

/-- Global one-sided monotonicity lower bound
$-\|p - q\|_2^2 \le \langle \nabla F_{\mathrm{noSlope}}(p) - \nabla F_{\mathrm{noSlope}}(q),
p - q \rangle$ on $\mathbb{R}^d$. -/
theorem mbeNoSlopeFlux_oneSidedLipschitz {d : ℕ} (p q : EuclideanSpace ℝ (Fin d)) :
    -‖p - q‖ ^ 2 ≤ ⟪mbeNoSlopeFlux p - mbeNoSlopeFlux q, p - q⟫_ℝ := by
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (mbeNoSlopeFlux p - mbeNoSlopeFlux q)
    (p - q))
  have hmul := mul_le_mul_of_nonneg_right (norm_mbeNoSlopeFlux_sub_le p q) (norm_nonneg (p - q))
  nlinarith [sq (‖p - q‖)]

/-- MBE free energy functional $E_M[\phi] = \frac{\varepsilon^2}{2}\|\Delta\phi\|_{L^2([0, L]^d)}^2
+ \int_{[0, L]^d} F_M(\nabla\phi(x))\,dx$ on `PeriodicSobolev d L 2`. -/
def mbeFreeEnergy (d : ℕ) (L ε : ℝ) [Fact (0 < L)] (F_M : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : PeriodicSobolev d L 2) : ℝ :=
  (ε ^ 2 / 2) * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)‖ ^ 2 +
    ∫ x, F_M (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x) ∂(periodicBoxMeasure d L)

section MBEEnergyBounds
variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Definitional unfolding of `mbeFreeEnergy`. -/
theorem mbeFreeEnergy_def (ε : ℝ) (F_M : EuclideanSpace ℝ (Fin d) → ℝ) (φ : PeriodicSobolev d L 2) :
    mbeFreeEnergy d L ε F_M φ =
      (ε ^ 2 / 2) * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)‖ ^ 2 +
        ∫ x, F_M (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x)
          ∂(periodicBoxMeasure d L) := by rfl

/-- Exact value of `mbeFreeEnergy` on spatially constant Sobolev states:
`mbeFreeEnergy d L ε F_M (periodicConstSobolev d L 2 c) = L ^ d * F_M 0`. -/
theorem mbeFreeEnergy_const (ε : ℝ) (F_M : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    mbeFreeEnergy d L ε F_M (periodicConstSobolev d L 2 c) = L ^ d * F_M 0 := by
  have hlap : periodicLaplacianL d L 0 (periodicConstSobolev d L 2 c) = 0 := by
    rw [← sum_periodicPartialDerivL_self_eq_periodicLaplacianL]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [periodicPartialDerivL_const, map_zero]
  rw [mbeFreeEnergy_def, hlap, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
    periodicConstSobolev_toLower, integral_congr_ae ((periodicGradVec_const_ae (d := d) (L := L)
      c).mono fun _ hx ↦ congr_arg F_M hx), integral_const,
    periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul]

/-- Integrability of `x ↦ mbeSlopePotential (periodicGradVec u x)` on `[0, L]^d` for `d ≤ 3` and
`φ : PeriodicSobolev d L 2`. -/
theorem mbe_integrable_slopePotential_periodicGradVec (hd : d ≤ 3) (φ : PeriodicSobolev d L 2) :
    Integrable
      (fun x ↦ mbeSlopePotential (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x))
      (periodicBoxMeasure d L) := by
  obtain ⟨_, _, hsob6⟩ :=
    PaperLib.UnitAddTorus.PeriodicSobolev.exists_eLpNorm_six_le_periodicSobolev_one hd L
  let u := PeriodicSobolev.toLower (m₁ := 1) (by omega) φ
  have hcoord_mem2 (j : Fin d) :
      MemLp (fun x ↦ ((periodicPartialDerivL d L 0 j u).val x) ^ 2) 2 (periodicBoxMeasure d L) := by
    have hmem4 : MemLp ((periodicPartialDerivL d L 0 j u).val : UnitAddTorus (Fin d) → ℝ) 4
        (periodicBoxMeasure d L) := by
      rw [show u = PeriodicSobolev.toLower (Nat.add_le_add_right (Nat.zero_le 1) 1) φ from rfl,
        periodicPartialDerivL_toLower (Nat.zero_le 1) j φ, PeriodicSobolev.val_toLower]
      exact (hsob6 (periodicPartialDerivL d L 1 j φ)).1.mono_exponent (by norm_num)
    have hrpow := hmem4.norm_rpow_div 2
    rwa [show (4 : ℝ≥0∞) / 2 = 2 by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_div_cancel_right (by simp) (by simp)],
      show (fun x ↦ ‖(periodicPartialDerivL d L 0 j u).val x‖ ^ (2 : ℝ≥0∞).toReal) =
        fun x ↦ ((periodicPartialDerivL d L 0 j u).val x) ^ 2 from
        funext fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]] at hrpow
  have hsum := memLp_finsetSum Finset.univ fun j _ ↦ hcoord_mem2 j
  rw [show (fun x ↦ ∑ j ∈ Finset.univ, ((periodicPartialDerivL d L 0 j u).val x) ^ 2) =
    fun x ↦ ‖periodicGradVec u x‖ ^ 2 from funext fun x ↦ (norm_sq_periodicGradVec u x).symm]
    at hsum
  simpa only [mbeSlopePotential, Pi.sub_apply] using
    (hsum.sub (memLp_const (1 : ℝ))).integrable_sq.const_mul (1 / 4 : ℝ)

/-- Global nonnegativity $0 \le E_M[\phi]$ of the MBE slope-selection free energy for $d \le 3$. -/
theorem mbeFreeEnergy_slope_nonneg (_hd : d ≤ 3) (ε : ℝ) (φ : PeriodicSobolev d L 2) :
    0 ≤ mbeFreeEnergy d L ε mbeSlopePotential φ := by
  have hint : 0 ≤ ∫ x, mbeSlopePotential (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x)
      ∂(periodicBoxMeasure d L) := integral_nonneg fun _ ↦ mbeSlopePotential_nonneg _
  rw [mbeFreeEnergy_def]
  linarith [show 0 ≤ (ε ^ 2 / 2) * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)‖ ^ 2 by
    positivity]

/-- Integrability of `x ↦ mbeNoSlopePotential (periodicGradVec u x)` in arbitrary dimension `d`. -/
theorem mbe_integrable_noSlopePotential_periodicGradVec (φ : PeriodicSobolev d L 2) :
    Integrable
      (fun x ↦ mbeNoSlopePotential (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x))
      (periodicBoxMeasure d L) := by
  let u := PeriodicSobolev.toLower (m₁ := 1) (by omega) φ
  have hg_cont : Continuous (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + |t|)) :=
    continuous_const.mul (Continuous.log (continuous_const.add continuous_abs) fun _ ↦ by
      positivity)
  have hmeas : AEStronglyMeasurable
      (fun x ↦ mbeNoSlopePotential (periodicGradVec u x)) (periodicBoxMeasure d L) := by
    rw [show (fun x ↦ mbeNoSlopePotential (periodicGradVec u x)) =
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 + |t|)) ∘ (fun x ↦ ‖periodicGradVec u x‖ ^ 2) from
        funext fun x ↦ by
          simp [mbeNoSlopePotential, abs_of_nonneg (sq_nonneg ‖periodicGradVec u x‖)]]
    exact hg_cont.comp_aestronglyMeasurable
      (integrable_norm_sq_periodicGradVec u).aestronglyMeasurable
  refine ((integrable_norm_sq_periodicGradVec u).const_mul (1 / 2 : ℝ)).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (mbeNoSlopePotential_bounds _).2]
  linarith [(mbeNoSlopePotential_bounds (periodicGradVec u x)).1]

/-- Global Poincaré and logarithmic Young coercivity lower bound for the MBE free energy without
slope selection in arbitrary dimension `d` when `ε ≠ 0`. -/
theorem mbeFreeEnergy_noSlope_lower_bound {ε : ℝ} (hε : ε ≠ 0) (φ : PeriodicSobolev d L 2) :
    (L ^ d / 2) * Real.log (min 1 (ε ^ 2 * (2 * Real.pi / L) ^ 2)) ≤
      mbeFreeEnergy d L ε mbeNoSlopePotential φ := by
  let u := PeriodicSobolev.toLower (m₁ := 1) (by omega) φ
  let α : ℝ := min 1 (ε ^ 2 * (2 * Real.pi / L) ^ 2)
  have hα_pos : 0 < α := lt_min zero_lt_one
    (mul_pos (sq_pos_of_ne_zero hε) (sq_pos_of_pos (div_pos Real.two_pi_pos hL.out)))
  have hpt (x : UnitAddTorus (Fin d)) :
      (1 / 2 : ℝ) * Real.log α - (α / 2) * ‖periodicGradVec u x‖ ^ 2 ≤
        mbeNoSlopePotential (periodicGradVec u x) := by
    have hlog : Real.log α + Real.log (1 + ‖periodicGradVec u x‖ ^ 2) ≤
        α * ‖periodicGradVec u x‖ ^ 2 := by
      rw [← Real.log_mul hα_pos.ne' (by positivity), Real.log_le_iff_le_exp (by positivity)]
      have := min_le_left (1 : ℝ) (ε ^ 2 * (2 * Real.pi / L) ^ 2)
      exact (show α * (1 + ‖periodicGradVec u x‖ ^ 2) ≤ 1 + α * ‖periodicGradVec u x‖ ^ 2 by
        nlinarith [sq_nonneg ‖periodicGradVec u x‖]).trans
        (by linarith [Real.add_one_le_exp (α * ‖periodicGradVec u x‖ ^ 2)])
    dsimp [mbeNoSlopePotential]; linarith
  have hint_mono := integral_mono
    (f := fun x ↦ (1 / 2 : ℝ) * Real.log α - (α / 2) * ‖periodicGradVec u x‖ ^ 2)
    ((integrable_const _).sub ((integrable_norm_sq_periodicGradVec u).const_mul (α / 2)))
    (mbe_integrable_noSlopePotential_periodicGradVec φ) hpt
  rw [integral_sub (integrable_const _) ((integrable_norm_sq_periodicGradVec u).const_mul (α / 2)),
    integral_const, periodicBoxMeasure_real_univ d hL.out.le, smul_eq_mul, integral_const_mul,
    integral_norm_sq_periodicGradVec_eq_periodicGradEnergy u] at hint_mono
  have hgrad_lap : (α / 2) * periodicGradEnergy d L u ≤
      (ε ^ 2 / 2) * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (periodicGradEnergy_le_mul_norm_sq_periodicLaplacianL φ)
      (by positivity)).trans <| by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (show α / 2 ≤ ε ^ 2 * (2 * Real.pi / L) ^ 2 / 2 by
            linarith [min_le_right (1 : ℝ) (ε ^ 2 * (2 * Real.pi / L) ^ 2)])
          (sq_nonneg _)).trans_eq (by field_simp [hL.out.ne', Real.pi_ne_zero])) (sq_nonneg _)
  rw [mbeFreeEnergy_def]; change (L ^ d / 2) * Real.log α ≤ _; linarith

/-- Sharp Dirichlet-gradient lower bound
`-(1 / 2) * periodicGradEnergy d L (toLower φ) ≤ mbeFreeEnergy d L ε mbeNoSlopePotential φ` valid
for all `ε : ℝ` (including `ε = 0`). -/
theorem mbeFreeEnergy_noSlope_ge_neg_half_gradEnergy (ε : ℝ) (φ : PeriodicSobolev d L 2) :
    -(1 / 2 : ℝ) * periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) φ) ≤
      mbeFreeEnergy d L ε mbeNoSlopePotential φ := by
  let u := PeriodicSobolev.toLower (m₁ := 1) (by omega) φ
  have hint : ∫ x, -(1 / 2 : ℝ) * ‖periodicGradVec u x‖ ^ 2 ∂(periodicBoxMeasure d L) ≤
      ∫ x, mbeNoSlopePotential (periodicGradVec u x) ∂(periodicBoxMeasure d L) :=
    integral_mono ((integrable_norm_sq_periodicGradVec u).const_mul (-(1 / 2 : ℝ)))
      (mbe_integrable_noSlopePotential_periodicGradVec φ)
      (fun x ↦ (mbeNoSlopePotential_bounds (periodicGradVec u x)).1)
  rw [integral_const_mul, integral_norm_sq_periodicGradVec_eq_periodicGradEnergy] at hint
  rw [mbeFreeEnergy_def]
  change -(1 / 2 : ℝ) * periodicGradEnergy d L (PeriodicSobolev.toLower (by omega) φ) ≤
    ∫ x, mbeNoSlopePotential (periodicGradVec (PeriodicSobolev.toLower (by omega) φ) x)
      ∂(periodicBoxMeasure d L) at hint
  linarith [show 0 ≤ (ε ^ 2 / 2) * ‖PeriodicSobolev.toL2 (periodicLaplacianL d L 0 φ)‖ ^ 2 by
    positivity]

end MBEEnergyBounds

end Papers.arxiv_2310_00824
