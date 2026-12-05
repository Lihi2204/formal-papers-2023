module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Loewner.PowerConcavity
public import Papers.arxiv_2306_01278.CommonPaths
public import Papers.arxiv_2306_01278.OriginGeodesics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2306_01278.SpecialCases
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Geodesic Eigenvalue Lower Bounds and Non-Geodesicity of Common Reference Paths

This module formalizes Sections 2.3.1 and 3.1 of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exponential-variance Loewner and sorted-eigenvalue bounds** (`\eqref{exponential_variance}`,
   Figure 3): along every origin MVN geodesic `mvnOriginGeodesic t x B` (`B.IsSymm`,
   `t ∈ [0, 1]`), Eriksen's matrix exponential satisfies
   `mvnEriksenExp t x B = (mvnEriksenExp 1 x B) ^ t`.
   Compressing via the isometric inclusion `V : Matrix (ι ⊕ Unit ⊕ ι) ι ℝ` and applying Hansen's
   operator Jensen inequality yields
   `(mvnOriginGeodesic 1 x B).2 ^ t ≤ (mvnOriginGeodesic t x B).2`
   and the sorted eigenvalue lower bounds `λ_i(Σ₁) ^ t ≤ λ_i(Σ(t))` (both ascending and
   descending), together with an affine-basepoint Loewner corollary and a concrete `Fin 2` witness
   with strict variance inflation above `1` at `t = 1 / 2`.
2. **Non-geodesicity of common non-geodesic reference paths** (Section 3.1): concrete bivariate
   positive-definite witnesses proving that `mvnAnnealingPath`, `mvnPaperMomentPath`,
   `mvnForwardKLMomentPath`, and `mvnWassersteinPath` violate the second-order MVN geodesic
   equations `IsMVNGeodesic`.

## Main declarations

- `mvnEriksenExp_eq_rpow`, `mvnOriginGeodesic_rpow_le`,
  `eigenvaluesInc_rpow_le_mvnOriginGeodesic`, `eigenvalues₀_rpow_le_mvnOriginGeodesic`,
  `mvnGeodesicFrom_rpow_conj_le`, `exists_strict_variance_increase_fin_two`.
- `exists_mvnAnnealingPath_not_isMVNGeodesic`, `exists_mvnPaperMomentPath_not_isMVNGeodesic`,
  `exists_mvnForwardKLMomentPath_not_isMVNGeodesic`,
  `exists_mvnWassersteinPath_not_isMVNGeodesic`.

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  Section 2.3.1 (`\label{exponential_variance}`, lines 335–346, Figure 3) and Section 3.1
  (lines 355–385).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open Filter
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace Topology

/-! ### Private isometry, calculus extraction, and non-geodesicity helpers -/

section PrivateHelpers

private def eriksenLeftIso (ι : Type*) [DecidableEq ι] : Matrix (ι ⊕ Unit ⊕ ι) ι ℝ :=
  Matrix.of fun r j ↦ if r = Sum.inl j then 1 else 0

private lemma eriksenLeftIso_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (eriksenLeftIso ι)ᴴ * eriksenLeftIso ι = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, eriksenLeftIso,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Sum.inl i) (fun r _ hr ↦ by simp [hr])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j <;> simp [hij]

private lemma eriksenLeftIso_conjTranspose_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (ι ⊕ Unit ⊕ ι) (ι ⊕ Unit ⊕ ι) ℝ) :
    (eriksenLeftIso ι)ᴴ * M * eriksenLeftIso ι = M.submatrix Sum.inl Sum.inl := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, eriksenLeftIso,
    Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (Sum.inl j) (fun r _ hr ↦ by simp [hr])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (Sum.inl i) (fun c _ hc ↦ by simp [hc])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma hasDerivAt_matrix_elem {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} (hF : HasDerivAt F F' t)
    (i : m) (j : n) :
    HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  exact hasDerivAt_iff_tendsto_slope_zero.mpr
    (((continuous_id.matrix_elem i j).tendsto F').comp
      ((hasDerivAt_iff_tendsto_slope_zero (f := F) (f' := F') (x := t)).mp hF))

private lemma hasDerivAt_euclidean_apply
    {μ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hμ : HasDerivAt μ v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ μ s i) (v i) t := by
  simpa only [zero_apply, zero_add, EuclideanSpace.coe_proj] using
    (hasDerivAt_const t (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).clm_apply hμ

private lemma not_isMVNGeodesic_of_scalar_cov_and_axis_mean
    {μ : ℝ → EuclideanSpace ℝ (Fin 2)} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hS0 : S 0 = 1) (hdiag : ∀ t, S t 0 0 = S t 1 1)
    (hoff01 : ∀ t, S t 0 1 = 0) (hoff10 : ∀ t, S t 1 0 = 0)
    (hμ1 : ∀ t, μ t 1 = 0) (hdμ0 : HasDerivAt (fun t ↦ μ t 0) c 0) :
    ∀ dμ dS, ¬ IsMVNGeodesic μ dμ S dS := by
  intro dμ dS hg
  have hdS_diag : ∀ t, dS t 0 0 = dS t 1 1 := fun t ↦ by
    have hd := (hasDerivAt_matrix_elem (hg.hasDerivAt_cov t) 0 0).fun_sub
      (hasDerivAt_matrix_elem (hg.hasDerivAt_cov t) 1 1)
    have hz : (fun s ↦ S s 0 0 - S s 1 1) = fun _ ↦ (0 : ℝ) := by
      ext s; rw [hdiag s, sub_self]
    rw [hz] at hd
    exact sub_eq_zero.mp (hd.unique (hasDerivAt_const t (0 : ℝ)))
  have hdS01 : dS 0 0 1 = 0 := by
    have hd := hasDerivAt_matrix_elem (hg.hasDerivAt_cov 0) 0 1
    rw [show (fun s ↦ S s 0 1) = fun _ ↦ (0 : ℝ) from funext hoff01] at hd
    exact hd.unique (hasDerivAt_const 0 (0 : ℝ))
  have hdS10 : dS 0 1 0 = 0 := by
    have hd := hasDerivAt_matrix_elem (hg.hasDerivAt_cov 0) 1 0
    rw [show (fun s ↦ S s 1 0) = fun _ ↦ (0 : ℝ) from funext hoff10] at hd
    exact hd.unique (hasDerivAt_const 0 (0 : ℝ))
  have hddS : (dS 0 * (S 0)⁻¹ * dS 0 - mvnOuter (dμ 0) (dμ 0)) 0 0 =
      (dS 0 * (S 0)⁻¹ * dS 0 - mvnOuter (dμ 0) (dμ 0)) 1 1 := by
    have hd := (hasDerivAt_matrix_elem (hg.hasDerivAt_dS 0) 0 0).fun_sub
      (hasDerivAt_matrix_elem (hg.hasDerivAt_dS 0) 1 1)
    have hz : (fun s ↦ dS s 0 0 - dS s 1 1) = fun _ ↦ (0 : ℝ) := by
      ext s; rw [hdS_diag s, sub_self]
    rw [hz] at hd
    exact sub_eq_zero.mp (hd.unique (hasDerivAt_const 0 (0 : ℝ)))
  rw [hS0, inv_one, Matrix.mul_one] at hddS
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, mvnOuter_apply,
    hdS01, hdS10, mul_zero, add_zero, zero_add, hdS_diag 0] at hddS
  have hdμ1 : dμ 0 1 = 0 := by
    have hd := hasDerivAt_euclidean_apply (hg.hasDerivAt_mean 0) 1
    rw [show (fun s ↦ μ s 1) = fun _ ↦ (0 : ℝ) from funext hμ1] at hd
    exact hd.unique (hasDerivAt_const 0 (0 : ℝ))
  have hdμ0' : dμ 0 0 = c := (hasDerivAt_euclidean_apply (hg.hasDerivAt_mean 0) 0).unique hdμ0
  rw [hdμ1, hdμ0'] at hddS
  exact hc (sq_eq_zero_iff.mp (by linarith))

private lemma not_isMVNGeodesic_of_linear_mean_fin_two
    {μ : ℝ → EuclideanSpace ℝ (Fin 2)} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hμ : ∀ t, μ t = t • EuclideanSpace.single 0 (1 : ℝ))
    (hS0 : S 0 = 1) (hdS00 : HasDerivAt (fun t ↦ S t 0 0) c 0) :
    ∀ dμ dS, ¬ IsMVNGeodesic μ dμ S dS := by
  intro dμ dS hg
  have hdμ0 : ∀ t, dμ t 0 = 1 := fun t ↦ by
    have h1 := hasDerivAt_euclidean_apply (hg.hasDerivAt_mean t) 0
    rw [show (fun s ↦ (μ s).ofLp 0) = fun s ↦ s from funext fun s ↦ by
      simp [hμ s]] at h1
    exact h1.unique (hasDerivAt_id t)
  have hdμ1 : ∀ t, dμ t 1 = 0 := fun t ↦ by
    have h1 := hasDerivAt_euclidean_apply (hg.hasDerivAt_mean t) 1
    rw [show (fun s ↦ (μ s).ofLp 1) = fun _ ↦ (0 : ℝ) from funext fun s ↦ by
      simp [hμ s]] at h1
    exact h1.unique (hasDerivAt_const t (0 : ℝ))
  have hdμ_eq : dμ 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i; fin_cases i
    · exact hdμ0 0
    · exact hdμ1 0
  have hddμ0 : ((dS 0 * (S 0)⁻¹).toEuclideanLin (dμ 0)) 0 = 0 := by
    have h1 := hasDerivAt_euclidean_apply (hg.hasDerivAt_dμ 0) 0
    rw [show (fun s ↦ (dμ s).ofLp 0) = fun _ ↦ (1 : ℝ) from funext hdμ0] at h1
    exact h1.unique (hasDerivAt_const 0 (1 : ℝ))
  have h00_zero : dS 0 0 0 = 0 := by
    rw [hS0, inv_one, Matrix.mul_one, hdμ_eq] at hddμ0
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hddμ0
  have h00_c : dS 0 0 0 = c := (hasDerivAt_matrix_elem (hg.hasDerivAt_cov 0) 0 0).unique hdS00
  exact hc (h00_c.symm.trans h00_zero)

end PrivateHelpers

/-! ### 1. General Geodesic Loewner and Eigenvalue Lower Bounds -/

section ExponentialVarianceBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Eriksen exponential one-parameter power law**: for every symmetric `B : Matrix ι ι ℝ`,
`x : EuclideanSpace ℝ ι`, and `t : ℝ`, `mvnEriksenExp t x B = (mvnEriksenExp 1 x B) ^ t`. -/
theorem mvnEriksenExp_eq_rpow {B : Matrix ι ι ℝ} (hB : B.IsSymm) (t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    mvnEriksenExp t x B = (mvnEriksenExp 1 x B) ^ t := by
  have hG : (mvnEriksenGenerator x B).IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isSymm_mvnEriksenGenerator hB x).eq
  have hExp1 : mvnEriksenExp 1 x B = NormedSpace.exp (mvnEriksenGenerator x B) := by
    rw [mvnEriksenExp_def, one_smul]
  have hLog : cfc Real.log (mvnEriksenExp 1 x B) = mvnEriksenGenerator x B := by
    rw [hExp1]; exact hG.cfc_log_exp
  rw [(posDef_mvnEriksenExp hB 1 x).rpow_eq_exp_smul_cfc_log t, hLog, ← mvnEriksenExp_def]

/-- **Loewner covariance lower bound** along any origin MVN geodesic (`B.IsSymm`):
for every `t ∈ [0, 1]`, `(mvnOriginGeodesic 1 x B).2 ^ t ≤ (mvnOriginGeodesic t x B).2`. -/
theorem mvnOriginGeodesic_rpow_le {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (mvnOriginGeodesic 1 x B).2 ^ t ≤ (mvnOriginGeodesic t x B).2 := by
  let V := eriksenLeftIso ι
  have hV : Vᴴ * V = 1 := eriksenLeftIso_conjTranspose_mul_self
  have hJ := (posDef_mvnEriksenExp hB 1 x).inv_rpow_conjTranspose_mul_mul_le ht hV
  have h1 : (Vᴴ * mvnEriksenExp 1 x B * V)⁻¹ = (mvnOriginGeodesic 1 x B).2 := by
    rw [eriksenLeftIso_conjTranspose_mul_mul, ← mvnOriginCanonicalGeodesic_snd_eq_submatrix,
      ← mvnOriginGeodesic_snd]
  have ht_eq : (Vᴴ * (mvnEriksenExp 1 x B) ^ t * V)⁻¹ = (mvnOriginGeodesic t x B).2 := by
    rw [← mvnEriksenExp_eq_rpow hB t x, eriksenLeftIso_conjTranspose_mul_mul,
      ← mvnOriginCanonicalGeodesic_snd_eq_submatrix, ← mvnOriginGeodesic_snd]
  rwa [h1, ht_eq] at hJ

/-- **Ascending sorted-eigenvalue lower bound**: for every `t ∈ [0, 1]` and index `i`,
the `i`-th smallest eigenvalue of `(mvnOriginGeodesic t x B).2` is at least
`((λ_i)(Σ₁)) ^ t`. -/
theorem eigenvaluesInc_rpow_le_mvnOriginGeodesic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin (Fintype.card ι)) :
    ((posDef_mvnOriginGeodesic_snd hB 1 x).isHermitian.eigenvaluesInc i) ^ t ≤
      (posDef_mvnOriginGeodesic_snd hB t x).isHermitian.eigenvaluesInc i := by
  have hS₁ := posDef_mvnOriginGeodesic_snd hB 1 x
  have hSt := posDef_mvnOriginGeodesic_snd hB t x
  have hS₁_t : ((mvnOriginGeodesic 1 x B).2 ^ t).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := (mvnOriginGeodesic 1 x B).2)
      (y := t))).isHermitian
  calc ((hS₁.isHermitian.eigenvaluesInc i) ^ t)
    _ = hS₁_t.eigenvaluesInc i := (hS₁.posSemidef.eigenvaluesInc_rpow ht.1 i hS₁_t).symm
    _ ≤ hSt.isHermitian.eigenvaluesInc i :=
        hS₁_t.eigenvaluesInc_le_eigenvaluesInc_of_le hSt.isHermitian
          (mvnOriginGeodesic_rpow_le hB x ht) i

/-- **Descending sorted-eigenvalue lower bound**: for every `t ∈ [0, 1]` and index `i`,
the `i`-th largest eigenvalue of `(mvnOriginGeodesic t x B).2` is at least
`((λ_i)(Σ₁)) ^ t`. -/
theorem eigenvalues₀_rpow_le_mvnOriginGeodesic {B : Matrix ι ι ℝ} (hB : B.IsSymm)
    (x : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin (Fintype.card ι)) :
    ((posDef_mvnOriginGeodesic_snd hB 1 x).isHermitian.eigenvalues₀ i) ^ t ≤
      (posDef_mvnOriginGeodesic_snd hB t x).isHermitian.eigenvalues₀ i := by
  have hS₁ := posDef_mvnOriginGeodesic_snd hB 1 x
  have hSt := posDef_mvnOriginGeodesic_snd hB t x
  have hS₁_t : ((mvnOriginGeodesic 1 x B).2 ^ t).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := (mvnOriginGeodesic 1 x B).2)
      (y := t))).isHermitian
  calc ((hS₁.isHermitian.eigenvalues₀ i) ^ t)
    _ = hS₁_t.eigenvalues₀ i :=
        (hS₁.posSemidef.eigenvalues₀_rpow_of_nonneg ht.1 i hS₁_t).symm
    _ ≤ hSt.isHermitian.eigenvalues₀ i :=
        hS₁_t.eigenvalues₀_le_eigenvalues₀_of_le hSt.isHermitian
          (mvnOriginGeodesic_rpow_le hB x ht) i

/-- **Affine-basepoint Loewner lower bound**: pushing the origin geodesic covariance bound forward
by `P = mvnOriginMatrix S₀ R` preserves the Loewner lower bound along `mvnGeodesicFrom`. -/
theorem mvnGeodesicFrom_rpow_conj_le (μ₀ : EuclideanSpace ℝ ι)
    (S₀ R : Matrix ι ι ℝ) {B : Matrix ι ι ℝ} (hB : B.IsSymm) (x : EuclideanSpace ℝ ι)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    mvnOriginMatrix S₀ R * (mvnOriginGeodesic 1 x B).2 ^ t * (mvnOriginMatrix S₀ R)ᵀ ≤
      (mvnGeodesicFrom μ₀ S₀ R t x B).2 := by
  let P := mvnOriginMatrix S₀ R
  have hdiff : ((mvnOriginGeodesic t x B).2 - (mvnOriginGeodesic 1 x B).2 ^ t).PosSemidef :=
    Matrix.le_iff.mp (mvnOriginGeodesic_rpow_le hB x ht)
  have hconj : (P * ((mvnOriginGeodesic t x B).2 - (mvnOriginGeodesic 1 x B).2 ^ t) *
      Pᴴ).PosSemidef := hdiff.mul_mul_conjTranspose_same P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul] at hconj
  rw [Matrix.le_iff, mvnGeodesicFrom_def, mvnAffineParam_snd]
  exact hconj

end ExponentialVarianceBounds

/-! ### 2. Strict Variance-Increase Witness on `Fin 2` -/

section StrictVarianceIncrease

/-- **Strict variance-inflation witness on `Fin 2`**: for the equal-variance target
`(EuclideanSpace.single 0 2, 1)` starting from `(0, 1)`, the geodesic midpoint covariance at
`t = 1 / 2` has largest eigenvalue strictly exceeding `1 = 1 ^ (1 / 2)`. -/
theorem exists_strict_variance_increase_fin_two :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsSymm),
      x ≠ 0 ∧
      (mvnOriginGeodesic 1 x B).1 ≠ 0 ∧
      (mvnOriginGeodesic 1 x B).2 = 1 ∧
      1 < (posDef_mvnOriginGeodesic_snd hB (1 / 2) x).isHermitian.eigenvaluesInc
        ⟨1, by decide⟩ ∧
      ((posDef_mvnOriginGeodesic_snd hB 1 x).isHermitian.eigenvaluesInc
        ⟨1, by decide⟩) ^ (1 / 2 : ℝ) <
        (posDef_mvnOriginGeodesic_snd hB (1 / 2) x).isHermitian.eigenvaluesInc
          ⟨1, by decide⟩ := by
  let μ_t : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  let v := mvnEqualVarVelocity μ_t
  let x := v.1
  let B := v.2
  have hB : B.IsSymm := isSymm_mvnEqualVarVelocity_snd μ_t
  have hμ_norm : ‖μ_t‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [μ_t]
  have h1_eq : mvnOriginGeodesic 1 x B = (μ_t, 1) := mvnOriginGeodesic_mvnEqualVarVelocity_one μ_t
  have hμ_ne : μ_t ≠ 0 := fun h ↦ by
    have hn := congrArg norm h
    rw [hμ_norm, norm_zero] at hn; norm_num at hn
  let g : ℝ := Real.arcosh 7
  have hg_pos : 0 < g := by
    refine lt_of_le_of_ne (Real.arcosh_nonneg (by norm_num)) fun h ↦ ?_
    have hc := congrArg Real.cosh h.symm
    rw [Real.cosh_arcosh (by norm_num), Real.cosh_zero] at hc; norm_num at hc
  have hsqrt12 : Real.sqrt (‖μ_t‖ ^ 2 + 8) = 2 * Real.sqrt 3 := by
    rw [hμ_norm, show (2 : ℝ) ^ 2 + 8 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hc_val : Real.arcosh (1 + ‖μ_t‖ ^ 2 + (1 / 8 : ℝ) * ‖μ_t‖ ^ 4) /
      (‖μ_t‖ * Real.sqrt (‖μ_t‖ ^ 2 + 8)) = g / (4 * Real.sqrt 3) := by
    rw [hsqrt12, hμ_norm]
    have h7 : (1 : ℝ) + 2 ^ 2 + (1 / 8 : ℝ) * 2 ^ 4 = 7 := by norm_num
    rw [h7]; change g / (2 * (2 * Real.sqrt 3)) = g / (4 * Real.sqrt 3); ring
  have hx0_pos : 0 < x 0 := by
    have hv1 : x 0 = (2 * (g / (4 * Real.sqrt 3))) * 2 := by
      dsimp [x, v]; rw [mvnEqualVarVelocity_def]; dsimp only
      rw [hc_val, PiLp.smul_apply, smul_eq_mul]; simp [μ_t]
    rw [hv1]; positivity
  have hx_ne : x ≠ 0 := fun h ↦ hx0_pos.ne' (by simpa using congrArg (fun w : _ ↦ w 0) h)
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [u]
  have hμ_u : μ_t = (2 : ℝ) • u := by ext i; fin_cases i <;> simp [μ_t, u]
  have hx_u : x = (g / Real.sqrt 3) • u := by
    dsimp [x, v]; rw [mvnEqualVarVelocity_def]; dsimp only
    rw [hc_val, hμ_u, smul_smul]; congr 1; ring
  have hB_u : B = (g / Real.sqrt 3) • mvnOuter u u + 0 := by
    dsimp [B, v]; rw [mvnEqualVarVelocity_def]; dsimp only
    rw [hc_val, hμ_u, mvnOuter_smul_left, mvnOuter_smul_right, smul_smul, smul_smul, add_zero]
    congr 1; ring
  have hsplit := (mvnOriginGeodesic_rankOne_split hu (g / Real.sqrt 3) (g / Real.sqrt 3)
    Matrix.isSymm_zero (Matrix.zero_mul _) (Matrix.mul_zero _) (1 / 2)).2
  dsimp only at hsplit
  let x_u : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ : Unit ↦ g / Real.sqrt 3)
  let b_u : Matrix Unit Unit ℝ := Matrix.of (fun _ _ ↦ g / Real.sqrt 3)
  have hBu_symm : b_u.IsSymm := by ext ⟨⟩ ⟨⟩; rfl
  set G := mvnGeodesicG x_u b_u
  have hG_nn : 0 ≤ G () () := by
    simpa [dotProduct, Matrix.mulVec, Fintype.sum_unique] using
      (posSemidef_mvnGeodesicG x_u b_u).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  have hG_sq : G () () ^ 2 = g ^ 2 := by
    have hmul := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ())
      (mvnGeodesicG_mul_self hBu_symm x_u)
    change (G * G) () () = mvnGeodesicG2 x_u b_u () () at hmul
    simp only [Matrix.mul_apply, Fintype.sum_unique, mvnGeodesicG2_def, Matrix.add_apply,
      Matrix.smul_apply, mvnOuter_apply, smul_eq_mul, b_u, x_u, Matrix.of_apply] at hmul
    rw [sq, hmul]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp; rw [show Real.sqrt 3 ^ 2 = 3 from h3]; ring
  have hG_eq : G = Matrix.diagonal (fun _ : Unit ↦ g) := by
    ext ⟨⟩ ⟨⟩; simp [Matrix.diagonal, (sq_eq_sq₀ hG_nn hg_pos.le).mp hG_sq]
  have hW_eq : G.covariancePseudoInverse = Matrix.diagonal (fun _ : Unit ↦ g⁻¹) := by
    symm
    refine Matrix.eq_covariancePseudoInverse_of_penrose (posSemidef_mvnGeodesicG x_u b_u)
      ?_ ?_ ?_ ?_
    · rw [hG_eq]; ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_mul_cancel]
    · rw [hG_eq]; ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, inv_mul_cancel₀ hg_pos.ne']
    · ext ⟨⟩ ⟨⟩; simp [Matrix.conjTranspose_apply]
    · ext ⟨⟩ ⟨⟩; simp [Matrix.conjTranspose_apply]
  have hcosh_half : Real.cosh (g / 2) = 2 := by
    have h2m : Real.cosh g = 2 * Real.cosh (g / 2) ^ 2 - 1 := by
      have h := Real.cosh_two_mul (g / 2)
      rw [show 2 * (g / 2) = g by ring] at h
      have hss := Real.cosh_sq_sub_sinh_sq (g / 2)
      linarith
    rw [show Real.cosh g = 7 from Real.cosh_arcosh (by norm_num)] at h2m
    exact (sq_eq_sq₀ (Real.cosh_pos _).le (by norm_num)).mp (by linarith)
  have hsinh_half : Real.sinh (g / 2) = Real.sqrt 3 := by
    have hss := Real.cosh_sq_sub_sinh_sq (g / 2)
    rw [hcosh_half] at hss
    have hsq : Real.sinh (g / 2) ^ 2 = (Real.sqrt 3) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.sqrt_nonneg 3)).mp hsq
  have hsmulG : (1 / 2 : ℝ) • G = Matrix.diagonal (fun _ : Unit ↦ g / 2) := by
    rw [hG_eq]; ext ⟨⟩ ⟨⟩; simp [div_eq_mul_inv, mul_comm]
  have hnegG : -(Matrix.diagonal (fun _ : Unit ↦ g / 2)) =
      Matrix.diagonal (fun _ : Unit ↦ -(g / 2)) := by ext ⟨⟩ ⟨⟩; simp
  have hCosh : mvnMatrixCosh ((1 / 2 : ℝ) • G) = Matrix.diagonal (fun _ : Unit ↦ 2) := by
    have hCosh_gen :
        mvnMatrixCosh ((1 / 2 : ℝ) • G) = Matrix.diagonal (fun _ : Unit ↦ Real.cosh (g / 2)) := by
      rw [mvnMatrixCosh_def, hsmulG, hnegG, Matrix.exp_diagonal, Matrix.exp_diagonal]
      ext ⟨⟩ ⟨⟩; simp [← Real.exp_eq_exp_ℝ, Real.cosh_eq, div_eq_inv_mul]
    rw [hCosh_gen]; simp only [hcosh_half]
  have hSinh : mvnMatrixSinh ((1 / 2 : ℝ) • G) =
      Matrix.diagonal (fun _ : Unit ↦ Real.sqrt 3) := by
    rw [show Real.sqrt 3 = Real.sinh (g / 2) from hsinh_half.symm, mvnMatrixSinh_def, hsmulG,
      hnegG, Matrix.exp_diagonal, Matrix.exp_diagonal]
    ext ⟨⟩ ⟨⟩; simp [← Real.exp_eq_exp_ℝ, Real.sinh_eq]; ring
  have hcan_half : (mvnOriginCanonicalGeodesic (1 / 2) x_u b_u).2 () () = 2 / 3 := by
    have hrow := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ())
      (mvnOriginCanonicalGeodesic_snd_eq_hyperbolic hBu_symm (1 / 2) x_u)
    change (mvnOriginCanonicalGeodesic (1 / 2) x_u b_u).2 () () = _ at hrow
    rw [hCosh, hSinh, hW_eq] at hrow
    simp only [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Fintype.sum_unique, smul_eq_mul, b_u,
      Matrix.of_apply] at hrow
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hg_ne : g ≠ 0 := hg_pos.ne'
    have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [hrow]; field_simp; rw [show (Real.sqrt 3) ^ 2 = 3 from h3]; ring
  have hgeo_half_u : (mvnOriginGeodesic (1 / 2) x_u b_u).2 () () = 3 / 2 := by
    rw [mvnOriginGeodesic_snd]
    have hdet : IsUnit (mvnOriginCanonicalGeodesic (1 / 2) x_u b_u).2.det :=
      isUnit_iff_ne_zero.mpr
        (posDef_mvnOriginCanonicalGeodesic_snd hBu_symm (1 / 2) x_u).det_pos.ne'
    have hm := congrArg (fun M : Matrix Unit Unit ℝ ↦ M () ()) (Matrix.mul_nonsing_inv _ hdet)
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at hm
    rw [hcan_half] at hm; linarith
  have hS_half_00 : (mvnOriginGeodesic (1 / 2) x B).2 0 0 = 3 / 2 := by
    have hS_eq := congrArg
      (fun p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 0 0) hsplit
    rw [← hx_u, ← hB_u] at hS_eq
    dsimp only at hS_eq
    rw [Matrix.add_apply, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, hgeo_half_u, mvnOuter_apply] at hS_eq
    simpa [u] using hS_eq
  have hS_half_herm := (posDef_mvnOriginGeodesic_snd hB (1 / 2) x).isHermitian
  have hray_val : Matrix.rayleighQuotient (mvnOriginGeodesic (1 / 2) x B).2 ![1, 0] = 3 / 2 := by
    rw [Matrix.rayleighQuotient_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hS_half_00]; norm_num
  have hray_le := hS_half_herm.rayleighQuotient_le_eigenvaluesInc_last
    (x := ![1, 0]) (fun h ↦ by simpa using congrFun h 0)
  rw [show (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 2))) = ⟨1, by decide⟩ from rfl, hray_val] at hray_le
  have hS1_herm := (posDef_mvnOriginGeodesic_snd hB 1 x).isHermitian
  have hS1_eig : hS1_herm.eigenvaluesInc ⟨1, by decide⟩ = 1 := by
    have h1_mat : (mvnOriginGeodesic 1 x B).2 =
        Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      rw [h1_eq]; ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    have hdiag_herm : (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))).IsHermitian := by
      simpa only [← h1_mat] using hS1_herm
    rw [Matrix.IsHermitian.eigenvaluesInc_congr h1_mat hS1_herm hdiag_herm]
    exact Matrix.IsHermitian.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl) hdiag_herm
      ⟨1, by decide⟩
  refine ⟨x, B, hB, hx_ne, ?_, ?_, ?_, ?_⟩
  · simpa [h1_eq] using hμ_ne
  · exact congrArg Prod.snd h1_eq
  · exact lt_of_lt_of_le (by norm_num) hray_le
  · rw [hS1_eig, Real.one_rpow]; exact lt_of_lt_of_le (by norm_num) hray_le

end StrictVarianceIncrease

/-! ### 3. Non-Geodesicity of Annealing, Moment-Averaged, and 2-Wasserstein Paths -/

section CommonPathsNonGeodesic

private def witnessMu1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private def witnessS1 : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1

private lemma posDef_witnessS1 : witnessS1.PosDef := Matrix.PosDef.one.smul (by norm_num)

private lemma witnessS1_inv : witnessS1⁻¹ = (1 / 4 : ℝ) • 1 := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessS1, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Non-geodesicity of the annealing path**: concrete positive-definite bivariate MVN endpoints
whose annealing path fails `IsMVNGeodesic`. -/
theorem exists_mvnAnnealingPath_not_isMVNGeodesic :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧
      ∀ dμ dS, ¬ IsMVNGeodesic
        (fun t ↦ (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).1) dμ
        (fun t ↦ (mvnAnnealingPath (μ₀, S₀) (μ₁, S₁) t).2) dS := by
  have hprec : ∀ t : ℝ,
      (1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ + t • witnessS1⁻¹ =
        (1 - (3 / 4 : ℝ) * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t ↦ by
    rw [inv_one, witnessS1_inv, smul_smul, ← add_smul]
    congr 1; ring
  have hS_inv_ne : ∀ {r : ℝ}, r ≠ 0 →
      (r • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = r⁻¹ • 1 := fun {r} hr ↦ by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [hr]
  have hS_scalar : ∀ t : ℝ, ∃ a : ℝ,
      (mvnAnnealingPath (0, 1) (witnessMu1, witnessS1) t).2 =
        a • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t ↦ by
    rw [mvnAnnealingPath_snd, hprec t]
    by_cases hr : 1 - (3 / 4 : ℝ) * t = 0
    · refine ⟨0, ?_⟩; rw [hr, zero_smul]; simp
    · exact ⟨(1 - (3 / 4 : ℝ) * t)⁻¹, hS_inv_ne hr⟩
  have hS0 : (mvnAnnealingPath (0, 1) (witnessMu1, witnessS1) 0).2 = 1 :=
    congrArg Prod.snd (mvnAnnealingPath_zero_of_posDef Matrix.PosDef.one (witnessMu1, witnessS1))
  have hμ_vec : ∀ t : ℝ,
      (1 - t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin 0 +
        t • witnessS1⁻¹.toEuclideanLin witnessMu1 = (t / 4 : ℝ) • witnessMu1 := fun t ↦ by
    rw [map_zero, smul_zero, zero_add, witnessS1_inv, map_smul, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    congr 1; ring
  have hμ1 : ∀ t : ℝ, (mvnAnnealingPath (0, 1) (witnessMu1, witnessS1) t).1 1 = 0 := fun t ↦ by
    obtain ⟨a, ha⟩ := hS_scalar t
    rw [mvnAnnealingPath_fst, ← mvnAnnealingPath_snd, ha, hμ_vec t, map_smul, map_smul,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
    simp [witnessMu1]
  have hdμ0 :
      HasDerivAt (fun t ↦ (mvnAnnealingPath (0, 1) (witnessMu1, witnessS1) t).1 0) (1 / 4) 0 := by
    have hev : (fun t ↦ (mvnAnnealingPath (0, 1) (witnessMu1, witnessS1) t).1 0) =ᶠ[𝓝 0]
        fun t ↦ (1 - (3 / 4 : ℝ) * t)⁻¹ * (t / 4) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      have hpos : 0 < 1 - (3 / 4 : ℝ) * t := by linarith
      rw [mvnAnnealingPath_fst, hprec t, hS_inv_ne hpos.ne', hμ_vec t, map_smul, map_smul,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]
      simp [witnessMu1]; ring
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ (1 - (3 / 4 : ℝ) * t)⁻¹ * (t / 4)) (1 / 4) 0 := by
      have hf : DifferentiableAt ℝ (fun t : ℝ ↦ (1 - (3 / 4 : ℝ) * t)⁻¹) 0 :=
        ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.const_mul (3 / 4))).inv
          (by norm_num)
      have hm := hf.hasDerivAt.fun_mul ((hasDerivAt_id 0).div_const 4)
      simpa using hm
    exact hd_rhs.congr_of_eventuallyEq hev
  refine ⟨0, witnessMu1, 1, witnessS1, Matrix.PosDef.one, posDef_witnessS1,
    not_isMVNGeodesic_of_scalar_cov_and_axis_mean (by norm_num)
      hS0 (fun t ↦ by obtain ⟨a, ha⟩ := hS_scalar t; rw [ha]; simp)
      (fun t ↦ by obtain ⟨a, ha⟩ := hS_scalar t; rw [ha]; simp)
      (fun t ↦ by obtain ⟨a, ha⟩ := hS_scalar t; rw [ha]; simp) hμ1 hdμ0⟩

/-- **Non-geodesicity of the paper moment-averaged path** (`(1/4) t (1 - t)` scaling): concrete
positive-definite bivariate MVN endpoints whose moment path fails `IsMVNGeodesic`. -/
theorem exists_mvnPaperMomentPath_not_isMVNGeodesic :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧
      ∀ dμ dS, ¬ IsMVNGeodesic
        (fun t ↦ (mvnPaperMomentPath (μ₀, S₀) (μ₁, S₁) t).1) dμ
        (fun t ↦ (mvnPaperMomentPath (μ₀, S₀) (μ₁, S₁) t).2) dS := by
  have hμ : ∀ t : ℝ, (mvnPaperMomentPath (0, 1) (witnessMu1, witnessS1) t).1 =
      t • witnessMu1 := fun t ↦ by simp [mvnPaperMomentPath_fst]
  have hS0 : (mvnPaperMomentPath (0, 1) (witnessMu1, witnessS1) 0).2 = 1 := by
    simp [mvnPaperMomentPath_zero]
  have hdS00 : HasDerivAt
      (fun t ↦ (mvnPaperMomentPath (0, 1) (witnessMu1, witnessS1) t).2 0 0) (13 / 4) 0 := by
    have heq : (fun t : ℝ ↦ (mvnPaperMomentPath (0, 1) (witnessMu1, witnessS1) t).2 0 0) =
        fun t : ℝ ↦ 1 + (13 / 4 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2 := by
      ext t
      simp only [mvnPaperMomentPath_snd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mvnOuter_apply, witnessS1, witnessMu1, sub_zero, Matrix.one_apply_eq, PiLp.single_apply,
        ↓reduceIte, mul_one]
      ring
    rw [heq]
    have hd1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (13 / 4 : ℝ))).fun_sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 4 : ℝ))
    simpa using hd1
  exact ⟨0, witnessMu1, 1, witnessS1, Matrix.PosDef.one, posDef_witnessS1,
    not_isMVNGeodesic_of_linear_mean_fin_two (by norm_num) hμ hS0 hdS00⟩

/-- **Non-geodesicity of the forward-KL moment-averaged path** (`t (1 - t)` scaling): concrete
positive-definite bivariate MVN endpoints whose moment path fails `IsMVNGeodesic`. -/
theorem exists_mvnForwardKLMomentPath_not_isMVNGeodesic :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧
      ∀ dμ dS, ¬ IsMVNGeodesic
        (fun t ↦ (mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t).1) dμ
        (fun t ↦ (mvnForwardKLMomentPath (μ₀, S₀) (μ₁, S₁) t).2) dS := by
  have hμ : ∀ t : ℝ, (mvnForwardKLMomentPath (0, 1) (witnessMu1, witnessS1) t).1 =
      t • witnessMu1 := fun t ↦ by simp [mvnForwardKLMomentPath_fst]
  have hS0 : (mvnForwardKLMomentPath (0, 1) (witnessMu1, witnessS1) 0).2 = 1 := by
    simp [mvnForwardKLMomentPath_zero]
  have hdS00 : HasDerivAt
      (fun t ↦ (mvnForwardKLMomentPath (0, 1) (witnessMu1, witnessS1) t).2 0 0) 4 0 := by
    have heq : (fun t : ℝ ↦ (mvnForwardKLMomentPath (0, 1) (witnessMu1, witnessS1) t).2 0 0) =
        fun t : ℝ ↦ 1 + 4 * t - t ^ 2 := by
      ext t
      simp only [mvnForwardKLMomentPath_snd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        mvnOuter_apply, witnessS1, witnessMu1, sub_zero, Matrix.one_apply_eq, PiLp.single_apply,
        ↓reduceIte, mul_one]
      ring
    rw [heq]
    have hd1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul (4 : ℝ))).fun_sub (hasDerivAt_pow 2 (0 : ℝ))
    simpa using hd1
  exact ⟨0, witnessMu1, 1, witnessS1, Matrix.PosDef.one, posDef_witnessS1,
    not_isMVNGeodesic_of_linear_mean_fin_two (by norm_num) hμ hS0 hdS00⟩

/-- **Non-geodesicity of the 2-Wasserstein geodesic path**: concrete positive-definite bivariate
MVN endpoints whose 2-Wasserstein path fails `IsMVNGeodesic`. -/
theorem exists_mvnWassersteinPath_not_isMVNGeodesic :
    ∃ (μ₀ μ₁ : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Matrix (Fin 2) (Fin 2) ℝ),
      S₀.PosDef ∧ S₁.PosDef ∧
      ∀ dμ dS, ¬ IsMVNGeodesic
        (fun t ↦ (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).1) dμ
        (fun t ↦ (mvnWassersteinPath (μ₀, S₀) (μ₁, S₁) t).2) dS := by
  have hsqrt4 : CFC.sqrt witnessS1 = (2 : ℝ) • 1 := by
    refine (CFC.sqrt_eq_iff _ _ posDef_witnessS1.posSemidef.nonneg (Matrix.PosDef.one.smul
      (by norm_num)).posSemidef.nonneg).mpr ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessS1] <;> norm_num
  have hC : mvnWassersteinTransportMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessS1 =
      (2 : ℝ) • 1 := by
    rw [mvnWassersteinTransportMatrix_def, hsqrt4, Matrix.mul_one,
      show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) * ((2 : ℝ) • 1) = witnessS1 by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one, witnessS1]; norm_num,
      hsqrt4]
    have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]; norm_num
    rw [hinv2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS_scalar : ∀ t : ℝ,
      (mvnWassersteinPath (0, 1) (witnessMu1, witnessS1) t).2 =
        ((1 + t) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun t ↦ by
    rw [mvnWassersteinPath_snd, hC, Matrix.mul_one, smul_smul, ← add_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_one]
    congr 1; ring
  have hS0 : (mvnWassersteinPath (0, 1) (witnessMu1, witnessS1) 0).2 = 1 := by
    rw [hS_scalar 0]; simp
  have hμ1 : ∀ t : ℝ, (mvnWassersteinPath (0, 1) (witnessMu1, witnessS1) t).1 1 = 0 := fun t ↦ by
    simp [mvnWassersteinPath_fst, witnessMu1]
  have hdμ0 :
      HasDerivAt (fun t ↦ (mvnWassersteinPath (0, 1) (witnessMu1, witnessS1) t).1 0) 1 0 := by
    have heq : (fun t : ℝ ↦ (mvnWassersteinPath (0, 1) (witnessMu1, witnessS1) t).1 0) =
        fun t : ℝ ↦ t := by
      ext t; simp [mvnWassersteinPath_fst, witnessMu1]
    rw [heq]; exact hasDerivAt_id 0
  refine ⟨0, witnessMu1, 1, witnessS1, Matrix.PosDef.one, posDef_witnessS1,
    not_isMVNGeodesic_of_scalar_cov_and_axis_mean (by norm_num)
      hS0 (fun t ↦ by rw [hS_scalar t]; simp) (fun t ↦ by rw [hS_scalar t]; simp)
      (fun t ↦ by rw [hS_scalar t]; simp) hμ1 hdμ0⟩

end CommonPathsNonGeodesic

end Papers.arxiv_2306_01278

end
