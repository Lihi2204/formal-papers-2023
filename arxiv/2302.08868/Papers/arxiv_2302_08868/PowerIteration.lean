module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.PowerIteration
public import Papers.arxiv_2302_08868.SpectralBridges

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Power Iteration, Stopping Criterion, Shifted Minimal Eigenvalue, and Underestimation Instability

Formalization of the Section 5 power-iteration algorithm, Figure 2 residual stopping criterion,
shifted minimal-eigenvalue recovery, and eigenvalue-underestimation instability in Alexander
Stotsky, *Richardson Approach or Direct Methods? What to Apply in the Ill-Conditioned Least
Squares Problem* (`arXiv:2302.08868`, Section 5, eq. `(10)` / `\label{powm1}`, lines 336–346 and
361–391):

1. **Normalized power iteration (`Matrix.normalizedPowerStep`, `Matrix.normalizedPowerIter`),
   Rayleigh numerator (`powerIterRayleigh`), and eigenpair residual (`powerIterResidual`)**:
   monotone convergence from below of both `powerIterRayleigh A (A.normalizedPowerIter k x₀)` and
   `‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖` toward `λ_max(A)`.
2. **Figure 2 residual stopping criterion (`exists_powerIterResidual_lt`,
   `norm_powerIterResidual_normalizedPowerIter_le`)**: asymptotic vanishing
   `‖‖A x_k‖ x_k - A x_k‖ → 0` whenever `x₀` has nonzero inner product with a `λ_max(A)`-eigenvector
   `u`, geometric residual decay under a spectral gap, eigenvalue proximity within `δ` for both
   `‖A x‖` and `powerIterRayleigh A x` whenever `‖x‖ = 1` and `‖powerIterResidual A x‖ < δ`,
   and an explicit Figure 2 `δ = 0.01` witness.
3. **Shifted minimal eigenvalue estimation (`shiftedMaxEigenvalue_eq_sub_minEigenvalue`,
   `shiftedMaxEigenvalue_eq_sub_minEigenvalue_uncond`, `tendsto_shifted_minEigenvalue`)**: exact
   identity `λ_max(β I - A) = β - λ_min(A)` for every real symmetric matrix `A` and every
   `β : ℝ`, positive definiteness of `β I - A` when `A` is SPD and `β > λ_max(A)`, and
   convergence of shifted power iteration on `β I - A` to `λ_min(A)`.
4. **Underestimation instability (`spectralRadius_gt_one_of_underestimate`,
   `exists_powerIter_underestimate_unstable`)**: whenever `0 < lam1_hat + lamN_hat < λ_max(A)`, the
   estimated optimal step `α_hat = 2 / (lam1_hat + lamN_hat)` yields `ρ(I - α_hat A) > 1`; moreover,
   when `2 λ_min(A) < λ_max(A)`, for every iteration count `K : ℕ` there exists a valid initial
   vector `x₀` (`⟪u, x₀⟫_ℝ ≠ 0`) whose `K`-th iterate underestimates `λ_max(A)` enough to make
   `ρ(I - (2 / (λ_min(A) + r_K)) A) > 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2302_08868

/-! ### Definitions and Basic Simplification Rules -/

/-- Rayleigh numerator `⟪x, A x⟫_ℝ` used along normalized power iteration. -/
noncomputable def powerIterRayleigh {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) : ℝ :=
  ⟪x, A.toEuclideanLin x⟫_ℝ

/-- Definitional unfolding of `powerIterRayleigh`. -/
theorem powerIterRayleigh_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    powerIterRayleigh A x = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  unfold powerIterRayleigh
  rfl

/-- `powerIterRayleigh A 0 = 0`. -/
@[simp, grind =]
theorem powerIterRayleigh_zero_vec {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    powerIterRayleigh A 0 = 0 := by
  simp [powerIterRayleigh_def]

/-- `powerIterRayleigh 0 x = 0`. -/
@[simp, grind =]
theorem powerIterRayleigh_zero_mat {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) :
    powerIterRayleigh (0 : Matrix I I ℝ) x = 0 := by
  simp [powerIterRayleigh_def]

/-- `powerIterRayleigh 1 x = ‖x‖ ^ 2`. -/
@[simp, grind =]
theorem powerIterRayleigh_one {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) :
    powerIterRayleigh (1 : Matrix I I ℝ) x = ‖x‖ ^ 2 := by
  simp [powerIterRayleigh_def]

/-- On unit vectors `‖x‖ = 1`, `powerIterRayleigh A x` agrees with `Matrix.rayleighQuotient`. -/
theorem powerIterRayleigh_eq_rayleighQuotient {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {x : EuclideanSpace ℝ I} (hx : ‖x‖ = 1) :
    powerIterRayleigh A x = Matrix.rayleighQuotient A x.ofLp := by
  rw [powerIterRayleigh_def, Matrix.rayleighQuotient_eq_inner_of_norm_eq_one A hx,
    real_inner_comm]

/-- Eigenpair residual vector `‖A x‖ • x - A x` for the power iteration stopping criterion. -/
noncomputable def powerIterResidual {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  ‖A.toEuclideanLin x‖ • x - A.toEuclideanLin x

/-- Definitional unfolding of `powerIterResidual`. -/
theorem powerIterResidual_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    powerIterResidual A x = ‖A.toEuclideanLin x‖ • x - A.toEuclideanLin x := by
  unfold powerIterResidual
  rfl

/-- `powerIterResidual A 0 = 0`. -/
@[simp, grind =]
theorem powerIterResidual_zero_vec {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    powerIterResidual A 0 = 0 := by
  simp [powerIterResidual_def]

/-- `powerIterResidual 0 x = 0`. -/
@[simp, grind =]
theorem powerIterResidual_zero_mat {I : Type*} [Fintype I] [DecidableEq I]
    (x : EuclideanSpace ℝ I) :
    powerIterResidual (0 : Matrix I I ℝ) x = 0 := by
  simp [powerIterResidual_def]

/-! ### Private Spectral and Iteration Helpers -/

private lemma toEuclideanLin_ne_zero_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ I} (hx : x ≠ 0) :
    A.toEuclideanLin x ≠ 0 := by
  intro h0
  have hx_of : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hpos : 0 < dotProduct x.ofLp (A *ᵥ x.ofLp) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hx_of
  have hzero : A *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp h0
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma inner_toEuclideanLin_pos_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ I} (hx : x ≠ 0) :
    0 < ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have hx_of : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have hpos : 0 < dotProduct x.ofLp (A *ᵥ x.ofLp) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos hx_of
  simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.toLpLin_apply] using hpos

private lemma norm_toEuclideanLin_normalizedPowerStep_sq_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ I} (hv : ‖v‖ = 1) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤
      powerIterRayleigh A v * powerIterRayleigh A (A.normalizedPowerStep v) := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hAv_ne : A.toEuclideanLin v ≠ 0 := toEuclideanLin_ne_zero_of_posDef hA hv_ne
  set r : ℝ := ‖A.toEuclideanLin v‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hAv_ne
  have hH : A.IsHermitian := hA.isHermitian
  let c : I → ℝ := fun j ↦ hH.eigenvectorBasis.repr v j
  have hv_eq : v = ∑ j, c j • hH.eigenvectorBasis j :=
    (hH.eigenvectorBasis.sum_repr v).symm
  have hAv_eq : A.toEuclideanLin v = ∑ j, (hH.eigenvalues j * c j) • hH.eigenvectorBasis j := by
    conv_lhs => rw [hv_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    rw [mul_comm]
  have hAAv_eq : A.toEuclideanLin (A.toEuclideanLin v) =
      ∑ j, (hH.eigenvalues j ^ 2 * c j) • hH.eigenvectorBasis j := by
    conv_lhs => rw [hAv_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    ring_nf
  have hray_v : powerIterRayleigh A v = ∑ j, hH.eigenvalues j * c j ^ 2 := by
    rw [powerIterRayleigh_def]
    conv_lhs => rw [hv_eq]
    simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
      hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hnorm_Av_sq : r ^ 2 = ∑ j, hH.eigenvalues j ^ 2 * c j ^ 2 := by
    change ‖A.toEuclideanLin v‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, hAv_eq, hH.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conj_trivial]
    ring
  have hinner_AAv : ⟪A.toEuclideanLin v, A.toEuclideanLin (A.toEuclideanLin v)⟫_ℝ =
      ∑ j, hH.eigenvalues j ^ 3 * c j ^ 2 := by
    rw [hAAv_eq, hAv_eq, hH.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conj_trivial]
    ring
  have hray_w : powerIterRayleigh A (A.normalizedPowerStep v) =
      (r ^ 2)⁻¹ * ∑ j, hH.eigenvalues j ^ 3 * c j ^ 2 := by
    rw [powerIterRayleigh_def, Matrix.normalizedPowerStep_def, map_smul, inner_smul_left,
      inner_smul_right, conj_trivial, ← hinner_AAv]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : I ↦ Real.sqrt (hH.eigenvalues j) * c j)
    (fun j : I ↦ Real.sqrt (hH.eigenvalues j) ^ 3 * c j)
  have hsum1 : (∑ j : I, (Real.sqrt (hH.eigenvalues j) * c j) *
      (Real.sqrt (hH.eigenvalues j) ^ 3 * c j)) = r ^ 2 := by
    rw [hnorm_Av_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlam_pos : 0 ≤ hH.eigenvalues j := (hA.eigenvalues_pos j).le
    calc (Real.sqrt (hH.eigenvalues j) * c j) * (Real.sqrt (hH.eigenvalues j) ^ 3 * c j)
        = (Real.sqrt (hH.eigenvalues j) ^ 2) ^ 2 * c j ^ 2 := by ring
      _ = hH.eigenvalues j ^ 2 * c j ^ 2 := by rw [Real.sq_sqrt hlam_pos]
  have hsum2 : (∑ j : I, (Real.sqrt (hH.eigenvalues j) * c j) ^ 2) = powerIterRayleigh A v := by
    rw [hray_v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlam_pos : 0 ≤ hH.eigenvalues j := (hA.eigenvalues_pos j).le
    calc (Real.sqrt (hH.eigenvalues j) * c j) ^ 2
        = Real.sqrt (hH.eigenvalues j) ^ 2 * c j ^ 2 := by ring
      _ = hH.eigenvalues j * c j ^ 2 := by rw [Real.sq_sqrt hlam_pos]
  have hsum3 : (∑ j : I, (Real.sqrt (hH.eigenvalues j) ^ 3 * c j) ^ 2) =
      r ^ 2 * powerIterRayleigh A (A.normalizedPowerStep v) := by
    rw [hray_w, mul_inv_cancel_left₀ (pow_ne_zero 2 hr_pos.ne')]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlam_pos : 0 ≤ hH.eigenvalues j := (hA.eigenvalues_pos j).le
    calc (Real.sqrt (hH.eigenvalues j) ^ 3 * c j) ^ 2
        = (Real.sqrt (hH.eigenvalues j) ^ 2) ^ 3 * c j ^ 2 := by ring
      _ = hH.eigenvalues j ^ 3 * c j ^ 2 := by rw [Real.sq_sqrt hlam_pos]
  rw [hsum1, hsum2, hsum3] at hcs
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  have hmul : r ^ 2 * r ^ 2 ≤ r ^ 2 * (powerIterRayleigh A v *
      powerIterRayleigh A (A.normalizedPowerStep v)) := by
    linarith
  exact le_of_mul_le_mul_left hmul hr2_pos

private lemma norm_toEuclideanLin_le_maxEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ I} (hv : ‖v‖ = 1) :
    ‖A.toEuclideanLin v‖ ≤ hA.isHermitian.isSymm.maxEigenvalue := by
  have hH : A.IsHermitian := hA.isHermitian
  set L : ℝ := hH.isSymm.maxEigenvalue
  have hL_nn : 0 ≤ L := hA.maxEigenvalue_pos.le
  let c : I → ℝ := fun j ↦ hH.eigenvectorBasis.repr v j
  have hv_eq : v = ∑ j, c j • hH.eigenvectorBasis j := (hH.eigenvectorBasis.sum_repr v).symm
  have hAv_eq : A.toEuclideanLin v = ∑ j, (hH.eigenvalues j * c j) • hH.eigenvectorBasis j := by
    conv_lhs => rw [hv_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hH.toEuclideanLin_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    rw [mul_comm]
  have hsum_c : ∑ j : I, c j ^ 2 = 1 := by
    calc ∑ j : I, c j ^ 2 = ‖hH.eigenvectorBasis.repr v‖ ^ 2 :=
          (EuclideanSpace.real_norm_sq_eq (hH.eigenvectorBasis.repr v)).symm
      _ = ‖v‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = 1 := by rw [hv, one_pow]
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ L ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hAv_eq, hH.eigenvectorBasis.orthonormal.inner_sum]
    calc ∑ j : I, star (hH.eigenvalues j * c j) * (hH.eigenvalues j * c j)
        = ∑ j : I, hH.eigenvalues j ^ 2 * c j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [star_trivial]; ring
      _ ≤ ∑ j : I, L ^ 2 * c j ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hj_nn : 0 ≤ hH.eigenvalues j := (hA.eigenvalues_pos j).le
            have hj_le : hH.eigenvalues j ≤ L := by
              change hH.eigenvalues j ≤ hH.isSymm.maxEigenvalue
              rw [isSymm_maxEigenvalue_eq hH]
              exact hH.eigenvalues_le_maxEigenvalue j
            exact sq_le_sq.mpr (by rw [abs_of_nonneg hj_nn, abs_of_nonneg hL_nn]; exact hj_le)
      _ = L ^ 2 := by rw [← Finset.mul_sum, hsum_c, mul_one]
  exact le_of_pow_le_pow_left₀ two_ne_zero hL_nn hsq

private lemma pow_toEuclideanLin_ne_zero_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ : EuclideanSpace ℝ I} (hx₀ : x₀ ≠ 0) :
    ∀ k : ℕ, (A ^ k).toEuclideanLin x₀ ≠ 0
  | 0 => by simpa using hx₀
  | k + 1 => by
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    exact toEuclideanLin_ne_zero_of_posDef hA (pow_toEuclideanLin_ne_zero_of_posDef hA hx₀ k)

private lemma norm_normalizedPowerIter_succ {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ : EuclideanSpace ℝ I} (hx₀ : x₀ ≠ 0) (k : ℕ) :
    ‖A.normalizedPowerIter (k + 1) x₀‖ = 1 :=
  Matrix.norm_normalizedPowerIter (by omega) (pow_toEuclideanLin_ne_zero_of_posDef hA hx₀ (k + 1))

private lemma pow_toEuclideanLin_eigenvectorBasis {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) (j : I) :
    ∀ k : ℕ, (A ^ k).toEuclideanLin (hA.eigenvectorBasis j) =
      (hA.eigenvalues j ^ k) • hA.eigenvectorBasis j := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih, map_smul,
      hA.toEuclideanLin_eigenvectorBasis]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    rw [← pow_succ]

private lemma pow_toEuclideanLin_of_eigenvector {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {μ : ℝ} {v : EuclideanSpace ℝ I} (hv : A.toEuclideanLin v = μ • v) :
    ∀ k : ℕ, (A ^ k).toEuclideanLin v = (μ ^ k) • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.toLpLin_mul_same, LinearMap.comp_apply, ih, map_smul, hv, smul_smul,
      ← pow_succ]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma exists_abs_sub_eigenvalue_lt {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hH : A.IsHermitian) {x : EuclideanSpace ℝ I} (hx1 : ‖x‖ = 1)
    {t δ : ℝ} (ht : ‖t • x - A.toEuclideanLin x‖ < δ) :
    ∃ i : I, |t - hH.eigenvalues i| < δ := by
  have hδ_pos : 0 < δ := lt_of_le_of_lt (norm_nonneg _) ht
  let c : I → ℝ := fun i ↦ hH.eigenvectorBasis.repr x i
  have hx_eq : x = ∑ i, c i • hH.eigenvectorBasis i := (hH.eigenvectorBasis.sum_repr x).symm
  have hsum_c : ∑ i : I, c i ^ 2 = 1 := by
    calc ∑ i : I, c i ^ 2 = ‖hH.eigenvectorBasis.repr x‖ ^ 2 :=
          (EuclideanSpace.real_norm_sq_eq (hH.eigenvectorBasis.repr x)).symm
      _ = ‖x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = 1 := by rw [hx1, one_pow]
  have hres_eq : t • x - A.toEuclideanLin x =
      ∑ i, ((t - hH.eigenvalues i) * c i) • hH.eigenvectorBasis i := by
    have h1 : t • x = ∑ i, (t * c i) • hH.eigenvectorBasis i := by
      conv_lhs =>
        arg 2
        rw [hx_eq]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    have h2 : A.toEuclideanLin x = ∑ i, (hH.eigenvalues i * c i) • hH.eigenvectorBasis i := by
      conv_lhs => rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, hH.toEuclideanLin_eigenvectorBasis]
      simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
      rw [mul_comm]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, sub_mul]
  have hres_sq : ‖t • x - A.toEuclideanLin x‖ ^ 2 =
      ∑ i : I, (t - hH.eigenvalues i) ^ 2 * c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hres_eq, hH.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conj_trivial]
    ring
  by_contra hnot
  push Not at hnot
  have hge : δ ^ 2 ≤ ‖t • x - A.toEuclideanLin x‖ ^ 2 := by
    calc δ ^ 2 = ∑ i : I, δ ^ 2 * c i ^ 2 := by
          rw [← Finset.mul_sum, hsum_c, mul_one]
      _ ≤ ∑ i : I, (t - hH.eigenvalues i) ^ 2 * c i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact sq_le_sq.mpr (by rw [abs_of_pos hδ_pos]; exact hnot i)
      _ = ‖t • x - A.toEuclideanLin x‖ ^ 2 := hres_sq.symm
  have hlt_sq : ‖t • x - A.toEuclideanLin x‖ ^ 2 < δ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hδ_pos]; exact ht)
  linarith

/-! ### Monotone Convergence and Figure 2 Residual Stopping Criterion -/

/-- Monotone convergence from below of the power-iteration Rayleigh quotient: for `A.PosDef` on
`[Nonempty I]`, `x₀ ≠ 0`, and `1 ≤ k`,
`powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤`
`‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖`,
`powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤`
`powerIterRayleigh A (A.normalizedPowerIter (k + 1) x₀)`, and
`powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤ hA.isHermitian.isSymm.maxEigenvalue`. -/
theorem powerIterRayleigh_mono_and_le_maxEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ : EuclideanSpace ℝ I} (hx₀ : x₀ ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤
        ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ ∧
      powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤
        powerIterRayleigh A (A.normalizedPowerIter (k + 1) x₀) ∧
      powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤ hA.isHermitian.isSymm.maxEigenvalue := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set v := A.normalizedPowerIter (m + 1) x₀
  have hv1 : ‖v‖ = 1 := norm_normalizedPowerIter_succ hA hx₀ m
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; exact one_ne_zero)
  have h1 : powerIterRayleigh A v ≤ ‖A.toEuclideanLin v‖ := by
    rw [powerIterRayleigh_def]
    calc ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm _ _
      _ = ‖A.toEuclideanLin v‖ := by rw [hv1, one_mul]
  have hray_pos : 0 < powerIterRayleigh A v := inner_toEuclideanLin_pos_of_posDef hA hv_ne
  have hcs := norm_toEuclideanLin_normalizedPowerStep_sq_le hA hv1
  have h2 : powerIterRayleigh A v ≤ powerIterRayleigh A (A.normalizedPowerIter (m + 1 + 1) x₀) := by
    rw [Matrix.normalizedPowerIter_succ]
    have hsq : powerIterRayleigh A v * powerIterRayleigh A v ≤
        powerIterRayleigh A v * powerIterRayleigh A (A.normalizedPowerStep v) :=
      (mul_le_mul h1 h1 hray_pos.le (norm_nonneg _)).trans (by simpa only [sq] using hcs)
    exact le_of_mul_le_mul_left hsq hray_pos
  have h3 : powerIterRayleigh A v ≤ hA.isHermitian.isSymm.maxEigenvalue := by
    rw [powerIterRayleigh_def, isSymm_maxEigenvalue_eq hA.isHermitian]
    have hquad := hA.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq v
    simpa only [RCLike.re_to_real, hv1, one_pow, mul_one] using hquad
  exact ⟨h1, h2, h3⟩

/-- Monotonicity and upper bound of the operator-image norm
`‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖` along normalized power iteration for
`A.PosDef` and `1 ≤ k`. -/
theorem norm_toEuclideanLin_powerIter_mono_and_le_maxEigenvalue {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    {x₀ : EuclideanSpace ℝ I} (hx₀ : x₀ ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ ≤
      ‖A.toEuclideanLin (A.normalizedPowerIter (k + 1) x₀)‖ ∧
    ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ ≤ hA.isHermitian.isSymm.maxEigenvalue := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set v := A.normalizedPowerIter (m + 1) x₀
  have hv1 : ‖v‖ = 1 := norm_normalizedPowerIter_succ hA hx₀ m
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv1]; exact one_ne_zero)
  have hAv_pos : 0 < ‖A.toEuclideanLin v‖ :=
    norm_pos_iff.mpr (toEuclideanLin_ne_zero_of_posDef hA hv_ne)
  have hmono1 := powerIterRayleigh_mono_and_le_maxEigenvalue hA hx₀ hk
  have hmono2 := powerIterRayleigh_mono_and_le_maxEigenvalue hA hx₀ (by omega : 1 ≤ m + 1 + 1)
  have hcs := norm_toEuclideanLin_normalizedPowerStep_sq_le hA hv1
  have hray_step_nn : 0 ≤ powerIterRayleigh A (A.normalizedPowerStep v) := by
    rw [← Matrix.normalizedPowerIter_succ]
    exact (inner_toEuclideanLin_pos_of_posDef hA
      (norm_ne_zero_iff.mp
        (by rw [norm_normalizedPowerIter_succ hA hx₀ (m + 1)]; exact one_ne_zero))).le
  have hstep_le : powerIterRayleigh A (A.normalizedPowerStep v) ≤
      ‖A.toEuclideanLin (A.normalizedPowerStep v)‖ := by
    have h21 := hmono2.1
    rw [Matrix.normalizedPowerIter_succ] at h21
    exact h21
  have hprod : ‖A.toEuclideanLin v‖ * ‖A.toEuclideanLin v‖ ≤
      ‖A.toEuclideanLin v‖ * ‖A.toEuclideanLin (A.normalizedPowerStep v)‖ := by
    calc ‖A.toEuclideanLin v‖ * ‖A.toEuclideanLin v‖
        = ‖A.toEuclideanLin v‖ ^ 2 := (sq _).symm
      _ ≤ powerIterRayleigh A v * powerIterRayleigh A (A.normalizedPowerStep v) := hcs
      _ ≤ ‖A.toEuclideanLin v‖ * ‖A.toEuclideanLin (A.normalizedPowerStep v)‖ :=
          mul_le_mul hmono1.1 hstep_le hray_step_nn hAv_pos.le
  refine ⟨?_, norm_toEuclideanLin_le_maxEigenvalue hA hv1⟩
  rw [Matrix.normalizedPowerIter_succ]
  exact le_of_mul_le_mul_left hprod hAv_pos

/-- Convergence of the power-iteration Rayleigh quotient to `λ_max(A)` whenever the initial vector
`x₀` has nonzero inner product with an eigenvector `u` of `A.toEuclideanLin` for
`hA.isHermitian.isSymm.maxEigenvalue`. -/
theorem tendsto_powerIterRayleigh_maxEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ u : EuclideanSpace ℝ I}
    (hu : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u)
    (hux : ⟪u, x₀⟫_ℝ ≠ 0) :
    Filter.Tendsto (fun k ↦ powerIterRayleigh A (A.normalizedPowerIter k x₀))
      Filter.atTop (nhds hA.isHermitian.isSymm.maxEigenvalue) := by
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hux (by rw [h0, inner_zero_right])
  have hH : A.IsHermitian := hA.isHermitian
  set L : ℝ := hH.isSymm.maxEigenvalue
  have hL_pos : 0 < L := hA.maxEigenvalue_pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let c : I → ℝ := fun j ↦ hH.eigenvectorBasis.repr x₀ j
  let d : I → ℝ := fun j ↦ hH.eigenvectorBasis.repr u j
  have hx₀_eq : x₀ = ∑ j, c j • hH.eigenvectorBasis j := (hH.eigenvectorBasis.sum_repr x₀).symm
  have hu_eq : u = ∑ j, d j • hH.eigenvectorBasis j := (hH.eigenvectorBasis.sum_repr u).symm
  have hpow_x₀ : ∀ k : ℕ, (A ^ k).toEuclideanLin x₀ =
      ∑ j, (hH.eigenvalues j ^ k * c j) • hH.eigenvectorBasis j := by
    intro k
    conv_lhs => rw [hx₀_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, pow_toEuclideanLin_eigenvectorBasis hH j k, smul_smul, mul_comm]
  have hnorm_pow_sq : ∀ k : ℕ, ‖(A ^ k).toEuclideanLin x₀‖ ^ 2 =
      ∑ j, hH.eigenvalues j ^ (2 * k) * c j ^ 2 := by
    intro k
    rw [← real_inner_self_eq_norm_sq, hpow_x₀ k, hH.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conj_trivial]
    ring
  have hinner_pow : ∀ k : ℕ, ⟪(A ^ k).toEuclideanLin x₀, (A ^ (k + 1)).toEuclideanLin x₀⟫_ℝ =
      ∑ j, hH.eigenvalues j ^ (2 * k + 1) * c j ^ 2 := by
    intro k
    have hsplit : ⟪(A ^ k).toEuclideanLin x₀, (A ^ (k + 1)).toEuclideanLin x₀⟫_ℝ =
        ⟪∑ j, (hH.eigenvalues j ^ k * c j) • hH.eigenvectorBasis j,
          ∑ j, (hH.eigenvalues j ^ (k + 1) * c j) • hH.eigenvectorBasis j⟫_ℝ := by
      congr 1
      · exact hpow_x₀ k
      · exact hpow_x₀ (k + 1)
    rw [hsplit, hH.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conj_trivial]
    ring
  have hray_eq : ∀ k : ℕ, 1 ≤ k →
      powerIterRayleigh A (A.normalizedPowerIter k x₀) =
        (∑ j, hH.eigenvalues j * (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) /
          (∑ j, (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) := by
    intro k hk
    have hpow_eq := Matrix.normalizedPowerIter_eq_normalize_pow A hk
      (pow_toEuclideanLin_ne_zero_of_posDef hA hx₀ k)
    have hL2k_ne : L ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hL_ne
    rw [powerIterRayleigh_def, hpow_eq, map_smul, inner_smul_left, inner_smul_right,
      conj_trivial, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ', hinner_pow k]
    have hinv_sq : (‖(A ^ k).toEuclideanLin x₀‖)⁻¹ * (‖(A ^ k).toEuclideanLin x₀‖)⁻¹ =
        (∑ j, hH.eigenvalues j ^ (2 * k) * c j ^ 2)⁻¹ := by
      rw [← hnorm_pow_sq k, sq, mul_inv]
    rw [← mul_assoc, hinv_sq, ← div_eq_inv_mul]
    have hnum : (∑ j, hH.eigenvalues j * (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) =
        (∑ j, hH.eigenvalues j ^ (2 * k + 1) * c j ^ 2) / L ^ (2 * k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, pow_succ']
      ring
    have hden : (∑ j, (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) =
        (∑ j, hH.eigenvalues j ^ (2 * k) * c j ^ 2) / L ^ (2 * k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow]
      ring
    rw [hnum, hden, div_div_div_cancel_right₀ hL2k_ne]
  let w : I → ℝ := fun j ↦ if hH.eigenvalues j = L then 1 else 0
  have htend_pow : ∀ j : I,
      Tendsto (fun k : ℕ ↦ (hH.eigenvalues j / L) ^ (2 * k)) atTop (nhds (w j)) := by
    intro j
    have hj_pos : 0 < hH.eigenvalues j := hA.eigenvalues_pos j
    have hj_le : hH.eigenvalues j ≤ L := by
      change hH.eigenvalues j ≤ hH.isSymm.maxEigenvalue
      rw [isSymm_maxEigenvalue_eq hH]
      exact hH.eigenvalues_le_maxEigenvalue j
    by_cases hjL : hH.eigenvalues j = L
    · simp only [w, hjL, ↓reduceIte, div_self hL_ne, one_pow]
      exact tendsto_const_nhds
    · simp only [w, hjL, ↓reduceIte]
      have hq_nn : 0 ≤ (hH.eigenvalues j / L) ^ 2 := sq_nonneg _
      have hq_lt1 : hH.eigenvalues j / L < 1 := (div_lt_one hL_pos).mpr (lt_of_le_of_ne hj_le hjL)
      have hq_lt : (hH.eigenvalues j / L) ^ 2 < 1 := by nlinarith [div_nonneg hj_pos.le hL_pos.le]
      have hp : (fun k : ℕ ↦ (hH.eigenvalues j / L) ^ (2 * k)) =
          fun k : ℕ ↦ ((hH.eigenvalues j / L) ^ 2) ^ k := by
        ext k
        rw [pow_mul]
      rw [hp]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have htend_num :
      Tendsto (fun k : ℕ ↦ ∑ j, hH.eigenvalues j * (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2)
        atTop (nhds (∑ j, hH.eigenvalues j * w j * c j ^ 2)) :=
    tendsto_finset_sum_real Finset.univ fun j _ ↦
      ((htend_pow j).const_mul (hH.eigenvalues j)).mul_const (c j ^ 2)
  have htend_den : Tendsto (fun k : ℕ ↦ ∑ j, (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2)
      atTop (nhds (∑ j, w j * c j ^ 2)) :=
    tendsto_finset_sum_real Finset.univ fun j _ ↦ (htend_pow j).mul_const (c j ^ 2)
  have hnum_eq : (∑ j, hH.eigenvalues j * w j * c j ^ 2) = L * ∑ j, w j * c j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjL : hH.eigenvalues j = L
    · simp only [w, hjL, ↓reduceIte]
      ring
    · simp only [w, hjL, ↓reduceIte, mul_zero, zero_mul]
  have hden_pos : 0 < ∑ j, w j * c j ^ 2 := by
    have hu_eig : A.toEuclideanLin u = L • u := Module.End.mem_eigenspace_iff.mp hu.1
    have hdiff0 : A.toEuclideanLin u - L • u = 0 := sub_eq_zero.mpr hu_eig
    have hnorm0 : ‖A.toEuclideanLin u - L • u‖ ^ 2 = 0 := by rw [hdiff0, norm_zero, sq, mul_zero]
    have hexp : A.toEuclideanLin u - L • u =
        ∑ j, ((hH.eigenvalues j - L) * d j) • hH.eigenvectorBasis j := by
      have h1 : A.toEuclideanLin u =
          ∑ j, (hH.eigenvalues j * d j) • hH.eigenvectorBasis j := by
        conv_lhs => rw [hu_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, hH.toEuclideanLin_eigenvectorBasis]
        simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
        rw [mul_comm]
      have h2 : L • u = ∑ j, (L * d j) • hH.eigenvectorBasis j := by
        conv_lhs => rw [hu_eq, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, sub_mul]
    rw [hexp, ← real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.inner_sum] at hnorm0
    simp only [conj_trivial] at hnorm0
    have hd_zero : ∀ j : I, hH.eigenvalues j ≠ L → d j = 0 := by
      intro j hjL
      have hterm0 : ((hH.eigenvalues j - L) * d j) * ((hH.eigenvalues j - L) * d j) = 0 := by
        have hle0 : ((hH.eigenvalues j - L) * d j) * ((hH.eigenvalues j - L) * d j) ≤ 0 := by
          rw [← hnorm0]
          exact Finset.single_le_sum
            (f := fun i : I ↦ ((hH.eigenvalues i - L) * d i) * ((hH.eigenvalues i - L) * d i))
            (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        exact le_antisymm hle0 (mul_self_nonneg _)
      rcases mul_eq_zero.mp (mul_self_eq_zero.mp hterm0) with hsub | hd0
      · exact False.elim (hjL (sub_eq_zero.mp hsub))
      · exact hd0
    have hinner_ux : ⟪u, x₀⟫_ℝ = ∑ j, d j * c j := by
      have hsplit : ⟪u, x₀⟫_ℝ =
          ⟪∑ j, d j • hH.eigenvectorBasis j, ∑ j, c j • hH.eigenvectorBasis j⟫_ℝ := by
        congr 1
      rw [hsplit, hH.eigenvectorBasis.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conj_trivial]
    rw [hinner_ux] at hux
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hux
    have hd_ne : d j₀ ≠ 0 := left_ne_zero_of_mul hj₀
    have hc_ne : c j₀ ≠ 0 := right_ne_zero_of_mul hj₀
    have hj₀L : hH.eigenvalues j₀ = L := by
      by_contra hne
      exact hd_ne (hd_zero j₀ hne)
    have hw_pos : 0 < w j₀ * c j₀ ^ 2 := by
      simp only [w, hj₀L, ↓reduceIte, one_mul]
      exact sq_pos_of_ne_zero hc_ne
    exact lt_of_lt_of_le hw_pos
      (Finset.single_le_sum (f := fun j : I ↦ w j * c j ^ 2)
        (fun j _ ↦ by by_cases hj : hH.eigenvalues j = L <;> simp [w, hj, sq_nonneg])
        (Finset.mem_univ j₀))
  have htend_div : Tendsto (fun k : ℕ ↦
      (∑ j, hH.eigenvalues j * (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) /
        (∑ j, (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2)) atTop (nhds L) := by
    have hlim : (∑ j, hH.eigenvalues j * w j * c j ^ 2) / (∑ j, w j * c j ^ 2) = L := by
      rw [hnum_eq, mul_div_cancel_right₀ L hden_pos.ne']
    have hdiv : Tendsto (fun k : ℕ ↦
        (∑ j, hH.eigenvalues j * (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2) /
          (∑ j, (hH.eigenvalues j / L) ^ (2 * k) * c j ^ 2))
        atTop (nhds ((∑ j, hH.eigenvalues j * w j * c j ^ 2) / (∑ j, w j * c j ^ 2))) :=
      htend_num.div htend_den hden_pos.ne'
    rwa [hlim] at hdiv
  refine htend_div.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (hray_eq k hk).symm

/-- Convergence of `‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖` to `λ_max(A)` whenever `x₀` has
nonzero inner product with a `λ_max(A)`-eigenvector `u`. -/
theorem tendsto_norm_toEuclideanLin_powerIter_maxEigenvalue {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    {x₀ u : EuclideanSpace ℝ I}
    (hu : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u)
    (hux : ⟪u, x₀⟫_ℝ ≠ 0) :
    Filter.Tendsto (fun k ↦ ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖)
      Filter.atTop (nhds hA.isHermitian.isSymm.maxEigenvalue) := by
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hux (by rw [h0, inner_zero_right])
  set L : ℝ := hA.isHermitian.isSymm.maxEigenvalue
  have hr_tend : Tendsto (fun k ↦ powerIterRayleigh A (A.normalizedPowerIter k x₀))
      atTop (nhds L) :=
    tendsto_powerIterRayleigh_maxEigenvalue hA hu hux
  have hr_succ_tend : Tendsto (fun k ↦ powerIterRayleigh A (A.normalizedPowerIter (k + 1) x₀))
      atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hr_tend
  have hnorm_le : ∀ k : ℕ, 1 ≤ k →
      powerIterRayleigh A (A.normalizedPowerIter k x₀) ≤
          ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ ∧
        ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ ≤
          powerIterRayleigh A (A.normalizedPowerIter (k + 1) x₀) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hv1 : ‖A.normalizedPowerIter m.succ x₀‖ = 1 := norm_normalizedPowerIter_succ hA hx₀ m
    have hmono := powerIterRayleigh_mono_and_le_maxEigenvalue hA hx₀ hk
    have hcs := norm_toEuclideanLin_normalizedPowerStep_sq_le hA hv1
    rw [← Matrix.normalizedPowerIter_succ] at hcs
    have hray_nn : 0 ≤ powerIterRayleigh A (A.normalizedPowerIter m.succ x₀) :=
      (inner_toEuclideanLin_pos_of_posDef hA
        (norm_ne_zero_iff.mp (by rw [hv1]; exact one_ne_zero))).le
    have hsucc_nn : 0 ≤ powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) :=
      hray_nn.trans hmono.2.1
    have hle_succ : ‖A.toEuclideanLin (A.normalizedPowerIter m.succ x₀)‖ ≤
        powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) := by
      have hprod : ‖A.toEuclideanLin (A.normalizedPowerIter m.succ x₀)‖ ^ 2 ≤
          powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) ^ 2 := by
        calc ‖A.toEuclideanLin (A.normalizedPowerIter m.succ x₀)‖ ^ 2
            ≤ powerIterRayleigh A (A.normalizedPowerIter m.succ x₀) *
                powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) := hcs
          _ ≤ powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) *
                powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) :=
              mul_le_mul_of_nonneg_right hmono.2.1 hsucc_nn
          _ = powerIterRayleigh A (A.normalizedPowerIter (m.succ + 1) x₀) ^ 2 := (sq _).symm
      exact le_of_pow_le_pow_left₀ two_ne_zero hsucc_nn hprod
    exact ⟨hmono.1, hle_succ⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr_tend hr_succ_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hnorm_le k hk).1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hnorm_le k hk).2

/-- Convergence of the power-iteration residual norm
`‖powerIterResidual A (A.normalizedPowerIter k x₀)‖` to `0` under the hypotheses of
`tendsto_powerIterRayleigh_maxEigenvalue`. -/
theorem tendsto_norm_powerIterResidual_zero {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ u : EuclideanSpace ℝ I}
    (hu : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u)
    (hux : ⟪u, x₀⟫_ℝ ≠ 0) :
    Filter.Tendsto (fun k ↦ ‖powerIterResidual A (A.normalizedPowerIter k x₀)‖)
      Filter.atTop (nhds 0) := by
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hux (by rw [h0, inner_zero_right])
  set L : ℝ := hA.isHermitian.isSymm.maxEigenvalue
  have hr_tend : Tendsto (fun k ↦ powerIterRayleigh A (A.normalizedPowerIter k x₀))
      atTop (nhds L) :=
    tendsto_powerIterRayleigh_maxEigenvalue hA hu hux
  have hnorm_tend : Tendsto (fun k ↦ ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖)
      atTop (nhds L) :=
    tendsto_norm_toEuclideanLin_powerIter_maxEigenvalue hA hu hux
  have hres_sq : ∀ k : ℕ, 1 ≤ k →
      ‖powerIterResidual A (A.normalizedPowerIter k x₀)‖ ^ 2 =
        2 * ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ *
          (‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ -
            powerIterRayleigh A (A.normalizedPowerIter k x₀)) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    set v := A.normalizedPowerIter (m + 1) x₀
    have hv1 : ‖v‖ = 1 := norm_normalizedPowerIter_succ hA hx₀ m
    have hsym : ⟪A.toEuclideanLin v, v⟫_ℝ = ⟪v, A.toEuclideanLin v⟫_ℝ := real_inner_comm _ _
    change ‖powerIterResidual A v‖ ^ 2 =
      2 * ‖A.toEuclideanLin v‖ * (‖A.toEuclideanLin v‖ - powerIterRayleigh A v)
    rw [powerIterResidual_def, powerIterRayleigh_def, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hv1, one_pow]
    simp only [conj_trivial, mul_one]
    rw [hsym]
    ring
  have hsq_tend : Tendsto (fun k ↦ ‖powerIterResidual A (A.normalizedPowerIter k x₀)‖ ^ 2)
      atTop (nhds 0) := by
    have h0 : (2 * L * (L - L) : ℝ) = 0 := by ring
    have hlim : Tendsto (fun k ↦ 2 * ‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ *
        (‖A.toEuclideanLin (A.normalizedPowerIter k x₀)‖ -
          powerIterRayleigh A (A.normalizedPowerIter k x₀)))
        atTop (nhds (2 * L * (L - L))) :=
      (hnorm_tend.const_mul 2).mul (hnorm_tend.sub hr_tend)
    rw [h0] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hres_sq k hk).symm
  have hsqrt :
      Tendsto (fun k ↦ Real.sqrt (‖powerIterResidual A (A.normalizedPowerIter k x₀)‖ ^ 2))
        atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Figure 2 residual stopping criterion and eigenvalue proximity: for `A.PosDef` on `[Nonempty I]`
and `x₀` having nonzero inner product with a `λ_max(A)`-eigenvector `u`, every tolerance `δ > 0`
is reached by `‖powerIterResidual A (A.normalizedPowerIter k x₀)‖ < δ` for all sufficiently large
`k`, and any unit vector `x` with `‖powerIterResidual A x‖ < δ` has both `‖A x‖` and
`powerIterRayleigh A x` within `δ` of some eigenvalue of `A`. -/
theorem exists_powerIterResidual_lt {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {x₀ u : EuclideanSpace ℝ I}
    (hu : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u)
    (hux : ⟪u, x₀⟫_ℝ ≠ 0) :
    (∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ‖powerIterResidual A (A.normalizedPowerIter k x₀)‖ < δ) ∧
      (∀ (δ : ℝ) (x : EuclideanSpace ℝ I), ‖x‖ = 1 → ‖powerIterResidual A x‖ < δ →
        (∃ i : I, |‖A.toEuclideanLin x‖ - hA.isHermitian.eigenvalues i| < δ) ∧
          (∃ i : I, |powerIterRayleigh A x - hA.isHermitian.eigenvalues i| < δ)) := by
  refine ⟨fun δ hδ ↦ eventually_atTop.mp
    ((tendsto_norm_powerIterResidual_zero hA hu hux) (Iio_mem_nhds hδ)), ?_⟩
  intro δ x hx1 hres
  have hnorm_near : ∃ i : I, |‖A.toEuclideanLin x‖ - hA.isHermitian.eigenvalues i| < δ := by
    apply exists_abs_sub_eigenvalue_lt hA.isHermitian hx1
    simpa only [powerIterResidual_def] using hres
  set μ : ℝ := ‖A.toEuclideanLin x‖
  set r : ℝ := powerIterRayleigh A x
  have horth : ⟪(μ - r) • x, r • x - A.toEuclideanLin x⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hx1, one_pow, mul_one, conj_trivial, ← powerIterRayleigh_def]
    change (μ - r) * (r - r) = 0
    ring
  have hpyth : ‖powerIterResidual A x‖ ^ 2 =
      ‖(μ - r) • x‖ ^ 2 + ‖r • x - A.toEuclideanLin x‖ ^ 2 := by
    have hdecomp : powerIterResidual A x = (μ - r) • x + (r • x - A.toEuclideanLin x) := by
      rw [powerIterResidual_def, sub_smul]
      abel
    have hsym : ⟪r • x - A.toEuclideanLin x, (μ - r) • x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact horth
    rw [hdecomp, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, hsym]
    ring
  have hray_res_lt : ‖r • x - A.toEuclideanLin x‖ < δ := by
    have hsq : ‖r • x - A.toEuclideanLin x‖ ^ 2 ≤ ‖powerIterResidual A x‖ ^ 2 := by
      linarith [sq_nonneg ‖(μ - r) • x‖]
    have hle : ‖r • x - A.toEuclideanLin x‖ ≤ ‖powerIterResidual A x‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    exact hle.trans_lt hres
  exact ⟨hnorm_near, exists_abs_sub_eigenvalue_lt hA.isHermitian hx1 hray_res_lt⟩

private lemma norm_powerIterResidual_le_of_sign_bounds {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ I} {lam Δ δ s ε : ℝ}
    {τ : ℕ} (hu : ‖u‖ = 1) (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 ≤ Δ)
    (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ I, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ |⟪u, v₀⟫_ℝ|)
    (hdist : ‖A.normalizedPowerIter τ v₀ - s • u‖ ≤ ε)
    (heig : |‖A.toEuclideanLin (A.normalizedPowerIter τ v₀)‖ - lam| ≤ lam * ε) :
    ‖powerIterResidual A (A.normalizedPowerIter τ v₀)‖ ≤ 3 * lam * ε := by
  have hspec : A.spectralNorm = lam :=
    hA.spectralNorm_eq_of_contract_orth hu hAu hΔ hΔ_le hcontract
  have hpow_ne : (A ^ τ).toEuclideanLin v₀ ≠ 0 := by
    by_cases hnonneg : 0 ≤ ⟪u, v₀⟫_ℝ
    · exact hA.pow_toEuclideanLin_ne_zero_of_inner_pos hAu hlam
        (hδ_pos.trans_le (by rwa [abs_of_nonneg hnonneg] at hδ)) τ
    · have hneg : ⟪u, v₀⟫_ℝ < 0 := lt_of_not_ge hnonneg
      exact hA.pow_toEuclideanLin_ne_zero_of_inner_pos (u := (-1 : ℝ) • u)
        (by simp [hAu]) hlam
        (hδ_pos.trans_le (by rw [abs_of_neg hneg] at hδ; simpa [inner_smul_left] using hδ)) τ
  set v : EuclideanSpace ℝ I := A.normalizedPowerIter τ v₀
  have hv1 : ‖v‖ = 1 := Matrix.norm_normalizedPowerIter_of_norm_eq_one τ hv₀ hpow_ne
  have hAsu : A.toEuclideanLin (s • u) = lam • (s • u) := by
    rw [map_smul, hAu, smul_comm]
  have hdecomp : powerIterResidual A v =
      (‖A.toEuclideanLin v‖ - lam) • v + lam • (v - s • u) - A.toEuclideanLin (v - s • u) := by
    rw [powerIterResidual_def, map_sub, hAsu, sub_smul, smul_sub]
    abel
  have hres_le : ‖powerIterResidual A v‖ ≤
      |‖A.toEuclideanLin v‖ - lam| * ‖v‖ + lam * ‖v - s • u‖ +
        ‖A.toEuclideanLin (v - s • u)‖ := by
    rw [hdecomp]
    have h1 := norm_sub_le ((‖A.toEuclideanLin v‖ - lam) • v + lam • (v - s • u))
      (A.toEuclideanLin (v - s • u))
    have h2 := norm_add_le ((‖A.toEuclideanLin v‖ - lam) • v) (lam • (v - s • u))
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at h2
    linarith
  have hAv_le : ‖A.toEuclideanLin (v - s • u)‖ ≤ lam * ‖v - s • u‖ := by
    simpa only [hspec] using A.norm_toEuclideanLin_le_spectralNorm (v - s • u)
  rw [hv1, mul_one] at hres_le
  nlinarith [heig, hdist, hAv_le]

/-- Quantitative geometric decay bound for the Figure 2 stopping residual along normalized power
iteration under a spectral gap `0 ≤ Δ ≤ lam`, reusing
`Matrix.IsHermitian.exists_sign_normalizedPowerIter_of_abs_inner_ge` and
`Matrix.IsHermitian.spectralNorm_eq_of_contract_orth`. -/
theorem norm_powerIterResidual_normalizedPowerIter_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ I} {lam Δ δ : ℝ}
    (hu : ‖u‖ = 1) (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 ≤ Δ)
    (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ I, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ |⟪u, v₀⟫_ℝ|) (τ : ℕ) :
    ‖powerIterResidual A (A.normalizedPowerIter τ v₀)‖ ≤
      3 * lam * (((lam - Δ) / lam) ^ τ / δ) := by
  obtain ⟨s, _, _, hdist, heig⟩ :=
    hA.exists_sign_normalizedPowerIter_of_abs_inner_ge hu hAu hlam hΔ hΔ_le hcontract hv₀
      hδ_pos hδ τ
  exact norm_powerIterResidual_le_of_sign_bounds hA hu hAu hlam hΔ hΔ_le hcontract hv₀ hδ_pos hδ
    hdist heig

/-- Logarithmic step-count sufficiency for the Figure 2 stopping criterion: whenever `0 < Δ ≤ lam`,
`0 < δ ≤ |⟪u, v₀⟫_ℝ|`, and `τ ≥ (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2))`, the residual norm
satisfies `‖powerIterResidual A (A.normalizedPowerIter τ v₀)‖ ≤ 3 * lam * √ε₀`. -/
theorem norm_powerIterResidual_normalizedPowerIter_le_of_log_le {I : Type*} [Fintype I]
    [DecidableEq I] {A : Matrix I I ℝ} (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ I}
    {lam Δ δ ε₀ : ℝ} {τ : ℕ} (hu : ‖u‖ = 1) (hAu : A.toEuclideanLin u = lam • u)
    (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ I, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ |⟪u, v₀⟫_ℝ|) (hε : 0 < ε₀)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    ‖powerIterResidual A (A.normalizedPowerIter τ v₀)‖ ≤ 3 * lam * √ε₀ := by
  obtain ⟨s, _, _, hdist, heig⟩ :=
    hA.exists_sign_normalizedPowerIter_of_log_le hu hAu hlam hΔ hΔ_le hcontract hv₀ hδ_pos hδ
      hε hτ
  exact norm_powerIterResidual_le_of_sign_bounds hA hu hAu hlam hΔ.le hΔ_le hcontract hv₀ hδ_pos
    hδ hdist heig

/-! ### Shifted Minimal Eigenvalue and Underestimation Instability -/

/-- Unconditional shifted eigenvalue identity: for every real symmetric matrix `A` on a nonempty
finite index type and every `β : ℝ`, `λ_max(β • 1 - A) = β - λ_min(A)`. -/
theorem shiftedMaxEigenvalue_eq_sub_minEigenvalue_uncond {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) (β : ℝ) :
    (Matrix.isSymm_one.smul β |>.sub hA).maxEigenvalue = β - hA.minEigenvalue := by
  have hSymm : (β • (1 : Matrix I I ℝ) - A).IsSymm := (Matrix.isSymm_one.smul β).sub hA
  have hquad : ∀ c : I → ℝ,
      dotProduct c ((β • (1 : Matrix I I ℝ) - A) *ᵥ c) =
        β * dotProduct c c - dotProduct c (A *ᵥ c) := by
    intro c
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
  refine le_antisymm ?_ ?_
  · refine hSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [hquad c]
    have hle := hA.minEigenvalue_mul_dotProduct_le c
    linarith
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hshift_eig : (β • (1 : Matrix I I ℝ) - A) *ᵥ v = (β - hA.minEigenvalue) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_smul]
    exact (hSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hshift_eig).2

/-- Shifted minimal eigenvalue estimation: for `A.PosDef` on `[Nonempty I]` and `β > λ_max(A)`,
`β • 1 - A` is positive definite and its largest eigenvalue equals `β - λ_min(A)`. -/
theorem shiftedMaxEigenvalue_eq_sub_minEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {β : ℝ}
    (hβ : hA.isHermitian.isSymm.maxEigenvalue < β) :
    (β • (1 : Matrix I I ℝ) - A).PosDef ∧
      (Matrix.isSymm_one.smul β |>.sub hA.isHermitian.isSymm).maxEigenvalue =
        β - hA.isHermitian.isSymm.minEigenvalue := by
  have hSymm : (β • (1 : Matrix I I ℝ) - A).IsSymm :=
    (Matrix.isSymm_one.smul β).sub hA.isHermitian.isSymm
  have hpos : (β • (1 : Matrix I I ℝ) - A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun c hc ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hcc : 0 < dotProduct c c := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (c i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hle := hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c
    nlinarith
  exact ⟨hpos, shiftedMaxEigenvalue_eq_sub_minEigenvalue_uncond hA.isHermitian.isSymm β⟩

/-- Shifted minimal eigenvalue convergence via power iteration: for `A.PosDef` on `[Nonempty I]`,
`β > λ_max(A)`, and any `λ_min(A)`-eigenvector `v` of `A.toEuclideanLin` with `⟪v, y₀⟫_ℝ ≠ 0`,
running normalized power iteration on `B = β • 1 - A` yields
`β - powerIterRayleigh B (B.normalizedPowerIter k y₀) → λ_min(A)` and
`β - ‖B.toEuclideanLin (B.normalizedPowerIter k y₀)‖ → λ_min(A)`. -/
theorem tendsto_shifted_minEigenvalue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {β : ℝ}
    (hβ : hA.isHermitian.isSymm.maxEigenvalue < β) {y₀ v : EuclideanSpace ℝ I}
    (hv : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.minEigenvalue v)
    (hvy : ⟪v, y₀⟫_ℝ ≠ 0) :
    let B : Matrix I I ℝ := β • (1 : Matrix I I ℝ) - A
    Filter.Tendsto (fun k ↦ β - powerIterRayleigh B (B.normalizedPowerIter k y₀))
      Filter.atTop (nhds hA.isHermitian.isSymm.minEigenvalue) ∧
    Filter.Tendsto (fun k ↦ β - ‖B.toEuclideanLin (B.normalizedPowerIter k y₀)‖)
      Filter.atTop (nhds hA.isHermitian.isSymm.minEigenvalue) := by
  dsimp only
  set B : Matrix I I ℝ := β • (1 : Matrix I I ℝ) - A
  obtain ⟨hB, hB_max⟩ := shiftedMaxEigenvalue_eq_sub_minEigenvalue hA hβ
  have hv_eig : A.toEuclideanLin v = hA.isHermitian.isSymm.minEigenvalue • v :=
    Module.End.mem_eigenspace_iff.mp hv.1
  have hBv_eig : B.toEuclideanLin v = hB.isHermitian.isSymm.maxEigenvalue • v := by
    rw [hB_max]
    ext i
    have hAi : (A *ᵥ v.ofLp) i = hA.isHermitian.isSymm.minEigenvalue * v i := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (fun z : EuclideanSpace ℝ I ↦ z i) hv_eig
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, hAi]
    ring
  have hBv : Module.End.HasEigenvector B.toEuclideanLin hB.isHermitian.isSymm.maxEigenvalue v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hBv_eig, hv.2⟩
  have hlim_eq : β - hB.isHermitian.isSymm.maxEigenvalue =
      hA.isHermitian.isSymm.minEigenvalue := by
    rw [hB_max]
    ring
  refine ⟨?_, ?_⟩
  · have ht := (tendsto_const_nhds (x := β)).sub
      (tendsto_powerIterRayleigh_maxEigenvalue hB hBv hvy)
    rwa [hlim_eq] at ht
  · have ht := (tendsto_const_nhds (x := β)).sub
      (tendsto_norm_toEuclideanLin_powerIter_maxEigenvalue hB hBv hvy)
    rwa [hlim_eq] at ht

/-- Underestimation instability: if `0 < lam1_hat + lamN_hat` and
`lam1_hat + lamN_hat < λ_max(A)`, then `α_hat = 2 / (lam1_hat + lamN_hat)` produces an unstable
iteration matrix with `1 < ρ(I - α_hat A)`. -/
theorem spectralRadius_gt_one_of_underestimate {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) {lam1_hat lamN_hat : ℝ}
    (hsum_pos : 0 < lam1_hat + lamN_hat)
    (hunder : lam1_hat + lamN_hat < hA.isHermitian.isSymm.maxEigenvalue) :
    let α_hat : ℝ := 2 / (lam1_hat + lamN_hat)
    1 < (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_one.sub (hA.isHermitian.isSymm.smul α_hat))).spectralRadius := by
  dsimp only
  set α_hat : ℝ := 2 / (lam1_hat + lamN_hat)
  rw [IsSymm.spectralRadius_one_sub_smul_eq hA.isHermitian.isSymm α_hat]
  have hgt2 : 2 < α_hat * hA.isHermitian.isSymm.maxEigenvalue := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hsum_pos]
    linarith
  have hlt_neg1 : 1 < -(1 - α_hat * hA.isHermitian.isSymm.maxEigenvalue) := by linarith
  exact lt_max_of_lt_right (hlt_neg1.trans_le (neg_le_abs _))

private lemma inner_linComb_of_orth {I : Type*} [Fintype I]
    {w u : EuclideanSpace ℝ I} (hw1 : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪a₁ • w + b₁ • u, a₂ • w + b₂ • u⟫_ℝ = a₁ * a₂ + b₁ * b₂ * ‖u‖ ^ 2 := by
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact huw
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    huw, hwu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw1]
  simp only [conj_trivial]
  ring

/-- Finite-step power-iteration underestimation instability: whenever `2 * λ_min(A) < λ_max(A)`
for an SPD matrix `A`, at any fixed iteration count `K : ℕ` there exists a valid initial vector
`x₀` (`⟪u, x₀⟫_ℝ ≠ 0` for a `λ_max(A)`-eigenvector `u`) such that the Rayleigh estimate
`powerIterRayleigh A (A.normalizedPowerIter K x₀)` underestimates `λ_max(A)` enough that
`0 < λ_min(A) + r_K < λ_max(A)` and the resulting iteration matrix `I - (2 / (λ_min(A) + r_K)) A`
has spectral radius strictly greater than `1`. -/
theorem exists_powerIter_underestimate_unstable {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (hgap : 2 * hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {u : EuclideanSpace ℝ I}
    (hu : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u)
    (K : ℕ) :
    ∃ x₀ : EuclideanSpace ℝ I, ⟪u, x₀⟫_ℝ ≠ 0 ∧
      0 < hA.isHermitian.isSymm.minEigenvalue +
        powerIterRayleigh A (A.normalizedPowerIter K x₀) ∧
      hA.isHermitian.isSymm.minEigenvalue +
        powerIterRayleigh A (A.normalizedPowerIter K x₀) <
          hA.isHermitian.isSymm.maxEigenvalue ∧
      1 < (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul
          (2 / (hA.isHermitian.isSymm.minEigenvalue +
            powerIterRayleigh A (A.normalizedPowerIter K x₀)))))).spectralRadius := by
  set lamMin := hA.isHermitian.isSymm.minEigenvalue
  set lamMax := hA.isHermitian.isSymm.maxEigenvalue
  have hmin_pos : 0 < lamMin := hA.isSymm_minEigenvalue_pos
  have hmax_pos : 0 < lamMax := hA.maxEigenvalue_pos
  have hu_ne : u ≠ 0 := hu.2
  have hu_norm_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hu_eig : A.toEuclideanLin u = lamMax • u := Module.End.mem_eigenspace_iff.mp hu.1
  obtain ⟨v, hv1, hveig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  let w : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have hw1 : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [w, dotProduct, sq] using hv1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hw_eig : A.toEuclideanLin w = lamMin • w := by
    ext i
    simpa [w, Matrix.toLpLin_apply] using congrFun hveig i
  have huw : ⟪u, w⟫_ℝ = 0 := by
    have hsym : ⟪A.toEuclideanLin u, w⟫_ℝ = ⟪u, A.toEuclideanLin w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change dotProduct w.ofLp (A *ᵥ u.ofLp) = dotProduct (A *ᵥ w.ofLp) u.ofLp
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.isHermitian.isSymm.eq,
        dotProduct_comm]
    rw [hu_eig, hw_eig] at hsym
    simp only [inner_smul_left, inner_smul_right, conj_trivial] at hsym
    have hmul : (lamMax - lamMin) * ⟪u, w⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
  have hC_pos : 0 < lamMax - 2 * lamMin := by linarith
  have hunder_witness :
      ∃ x₀ : EuclideanSpace ℝ I, ⟪u, x₀⟫_ℝ ≠ 0 ∧
        0 < lamMin + powerIterRayleigh A (A.normalizedPowerIter K x₀) ∧
        lamMin + powerIterRayleigh A (A.normalizedPowerIter K x₀) < lamMax := by
    cases K with
    | zero =>
      set B0 : ℝ := lamMax * ‖u‖ ^ 2
      have hB0_pos : 0 < B0 := mul_pos hmax_pos hu_norm_sq_pos
      set ε : ℝ := Real.sqrt ((lamMax - 2 * lamMin) / (2 * B0))
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hC_pos (by linarith))
      have hε_sq : ε ^ 2 = (lamMax - 2 * lamMin) / (2 * B0) :=
        Real.sq_sqrt (div_nonneg hC_pos.le (by linarith))
      have hray : powerIterRayleigh A (A.normalizedPowerIter 0 (w + ε • u)) =
          lamMin + ε ^ 2 * B0 := by
        rw [Matrix.normalizedPowerIter_zero, powerIterRayleigh_def, map_add, map_smul, hw_eig,
          hu_eig, smul_smul]
        calc ⟪w + ε • u, lamMin • w + (ε * lamMax) • u⟫_ℝ
            = ⟪(1 : ℝ) • w + ε • u, lamMin • w + (ε * lamMax) • u⟫_ℝ := by rw [one_smul]
          _ = 1 * lamMin + ε * (ε * lamMax) * ‖u‖ ^ 2 :=
              inner_linComb_of_orth hw1 huw 1 ε lamMin (ε * lamMax)
          _ = lamMin + ε ^ 2 * B0 := by simp only [B0]; ring
      refine ⟨w + ε • u, ?_, ?_, ?_⟩
      · rw [inner_add_right, inner_smul_right, huw, zero_add, real_inner_self_eq_norm_sq]
        exact mul_ne_zero hε_pos.ne' hu_norm_sq_pos.ne'
      · rw [hray]
        nlinarith [sq_pos_of_pos hε_pos]
      · rw [hray, hε_sq]
        have hhalf : (lamMax - 2 * lamMin) / (2 * B0) * B0 = (lamMax - 2 * lamMin) / 2 := by
          field_simp [hB0_pos.ne']
        linarith
    | succ m =>
      set k : ℕ := m + 1
      set B : ℝ := ‖u‖ ^ 2 * lamMax ^ (2 * k) * lamMin
      set C : ℝ := lamMin ^ (2 * k) * (lamMax - 2 * lamMin)
      have hB_pos : 0 < B :=
        mul_pos (mul_pos hu_norm_sq_pos (pow_pos hmax_pos (2 * k))) hmin_pos
      have hC_pos' : 0 < C := mul_pos (pow_pos hmin_pos (2 * k)) hC_pos
      set ε : ℝ := Real.sqrt (C / (2 * B))
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hC_pos' (by linarith))
      have hε_sq : ε ^ 2 = C / (2 * B) := Real.sq_sqrt (div_nonneg hC_pos'.le (by linarith))
      set x₀ : EuclideanSpace ℝ I := w + ε • u
      have hux₀ : ⟪u, x₀⟫_ℝ ≠ 0 := by
        rw [inner_add_right, inner_smul_right, huw, zero_add, real_inner_self_eq_norm_sq]
        exact mul_ne_zero hε_pos.ne' hu_norm_sq_pos.ne'
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hux₀ (by rw [h0, inner_zero_right])
      have hpow_k : (A ^ k).toEuclideanLin x₀ =
          (lamMin ^ k) • w + (ε * lamMax ^ k) • u := by
        rw [map_add, map_smul, pow_toEuclideanLin_of_eigenvector hw_eig k,
          pow_toEuclideanLin_of_eigenvector hu_eig k, smul_smul]
      have hpow_k1 : (A ^ (k + 1)).toEuclideanLin x₀ =
          (lamMin ^ (k + 1)) • w + (ε * lamMax ^ (k + 1)) • u := by
        rw [map_add, map_smul, pow_toEuclideanLin_of_eigenvector hw_eig (k + 1),
          pow_toEuclideanLin_of_eigenvector hu_eig (k + 1), smul_smul]
      have hden_eq : ‖(A ^ k).toEuclideanLin x₀‖ ^ 2 =
          lamMin ^ (2 * k) + ε ^ 2 * lamMax ^ (2 * k) * ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hpow_k,
          inner_linComb_of_orth hw1 huw (lamMin ^ k) (ε * lamMax ^ k)
            (lamMin ^ k) (ε * lamMax ^ k)]
        ring
      have hnum_eq : ⟪(A ^ k).toEuclideanLin x₀, (A ^ (k + 1)).toEuclideanLin x₀⟫_ℝ =
          lamMin ^ (2 * k + 1) + ε ^ 2 * lamMax ^ (2 * k + 1) * ‖u‖ ^ 2 := by
        rw [hpow_k, hpow_k1,
          inner_linComb_of_orth hw1 huw (lamMin ^ k) (ε * lamMax ^ k)
            (lamMin ^ (k + 1)) (ε * lamMax ^ (k + 1))]
        ring
      have hden_pos : 0 < lamMin ^ (2 * k) + ε ^ 2 * lamMax ^ (2 * k) * ‖u‖ ^ 2 := by
        positivity
      have hnum_pos : 0 < lamMin ^ (2 * k + 1) + ε ^ 2 * lamMax ^ (2 * k + 1) * ‖u‖ ^ 2 := by
        positivity
      have hpow_eq := Matrix.normalizedPowerIter_eq_normalize_pow A (by omega : 1 ≤ k)
        (pow_toEuclideanLin_ne_zero_of_posDef hA hx₀_ne k)
      have hray_eq : powerIterRayleigh A (A.normalizedPowerIter k x₀) =
          (lamMin ^ (2 * k + 1) + ε ^ 2 * lamMax ^ (2 * k + 1) * ‖u‖ ^ 2) /
            (lamMin ^ (2 * k) + ε ^ 2 * lamMax ^ (2 * k) * ‖u‖ ^ 2) := by
        rw [powerIterRayleigh_def, hpow_eq, map_smul, inner_smul_left, inner_smul_right,
          conj_trivial, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← pow_succ', hnum_eq,
          ← mul_assoc, ← mul_inv, ← sq, hden_eq, ← div_eq_inv_mul]
      refine ⟨x₀, hux₀, ?_, ?_⟩
      · rw [hray_eq]
        exact add_pos hmin_pos (div_pos hnum_pos hden_pos)
      · rw [hray_eq, ← lt_sub_iff_add_lt', div_lt_iff₀ hden_pos]
        have hB_half : ε ^ 2 * B = C / 2 := by
          rw [hε_sq]
          field_simp [hB_pos.ne']
        have hdiff : (lamMax - lamMin) *
            (lamMin ^ (2 * k) + ε ^ 2 * lamMax ^ (2 * k) * ‖u‖ ^ 2) -
            (lamMin ^ (2 * k + 1) + ε ^ 2 * lamMax ^ (2 * k + 1) * ‖u‖ ^ 2) =
            C - ε ^ 2 * B := by
          simp only [B, C, pow_succ']
          ring
        linarith
  obtain ⟨x₀, hux₀, hsum_pos, hunder⟩ := hunder_witness
  exact ⟨x₀, hux₀, hsum_pos, hunder, spectralRadius_gt_one_of_underestimate hA hsum_pos hunder⟩

/-! ### Non-Vacuity and Concrete Figure 2 (`δ = 0.01`) Witness -/

/-- Unconditional non-vacuity of the power-iteration convergence hypotheses on `[Nonempty I]`:
every real SPD matrix `A` admits the canonical unit `λ_max(A)`-eigenvector
`u = hA.isHermitian.topEigenvector` with `⟪u, u⟫_ℝ = 1 ≠ 0`. -/
theorem exists_maxEigenvalue_eigenvector_and_inner_ne_zero {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    ∃ u : EuclideanSpace ℝ I,
      Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u ∧
        ‖u‖ = 1 ∧ ⟪u, u⟫_ℝ ≠ 0 := by
  refine ⟨hA.isHermitian.topEigenvector, ?_, hA.isHermitian.norm_topEigenvector, ?_⟩
  · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [isSymm_maxEigenvalue_eq hA.isHermitian]
      simpa using hA.isHermitian.toEuclideanLin_topEigenvector
    · exact norm_ne_zero_iff.mp (by rw [hA.isHermitian.norm_topEigenvector]; exact one_ne_zero)
  · rw [real_inner_self_eq_norm_sq, hA.isHermitian.norm_topEigenvector, one_pow]
    exact one_ne_zero

/-- Concrete `2 × 2` joint non-vacuity and Figure 2 `δ = 0.01` witness on
`A = Matrix.diagonal ![4, 1]`: `A` is SPD with `λ_min(A) = 1`, `λ_max(A) = 4` (satisfying
`2 * λ_min(A) < λ_max(A)`), `v₀ = (1 / √2) • e₀ + (1 / √2) • e₁` satisfies
`⟪e₀, v₀⟫_ℝ = 1 / √2 ≠ 0`, every iterate `k ≥ 6` meets the Figure 2 stopping threshold
`‖powerIterResidual A (A.normalizedPowerIter k v₀)‖ < 0.01` (`1 / 100`) with eigenvalue
proximity within `1 / 100`, and `K = 0` underestimates `λ_max(A)` enough to make
`1 < ρ(I - (2 / (λ_min(A) + powerIterRayleigh A v₀)) A)`. -/
theorem exists_powerIter_fig2_and_underestimate_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      (1 / √2) • EuclideanSpace.single 0 1 + (1 / √2) • EuclideanSpace.single 1 1
    ∃ hA : A.PosDef,
      hA.isHermitian.isSymm.minEigenvalue = 1 ∧
      hA.isHermitian.isSymm.maxEigenvalue = 4 ∧
      2 * hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue ∧
      Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u ∧
      ‖v₀‖ = 1 ∧
      ⟪u, v₀⟫_ℝ ≠ 0 ∧
      (∀ k ≥ 6, ‖powerIterResidual A (A.normalizedPowerIter k v₀)‖ < (1 / 100 : ℝ)) ∧
      (∃ i : Fin 2,
        |‖A.toEuclideanLin (A.normalizedPowerIter 6 v₀)‖ - hA.isHermitian.eigenvalues i| <
          (1 / 100 : ℝ)) ∧
      0 < hA.isHermitian.isSymm.minEigenvalue +
        powerIterRayleigh A (A.normalizedPowerIter 0 v₀) ∧
      hA.isHermitian.isSymm.minEigenvalue +
        powerIterRayleigh A (A.normalizedPowerIter 0 v₀) <
          hA.isHermitian.isSymm.maxEigenvalue ∧
      1 < (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub
        (hA.isHermitian.isSymm.smul
          (2 / (hA.isHermitian.isSymm.minEigenvalue +
            powerIterRayleigh A (A.normalizedPowerIter 0 v₀)))))).spectralRadius := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := (1 / √2) • u + (1 / √2) • e₁
  have hA : A.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hmin : hA.isHermitian.isSymm.minEigenvalue = 1 := by
    refine le_antisymm ?_ ?_
    · have hle := hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le ![0, 1]
      have hdot : dotProduct ![0, 1] (![0, 1] : Fin 2 → ℝ) = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      have hquad : dotProduct ![0, 1] (A *ᵥ ![0, 1]) = 1 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      simpa [hdot, hquad] using hle
    · refine hA.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have hquad : dotProduct c (A *ᵥ c) = 4 * c 0 ^ 2 + c 1 ^ 2 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      have hcc : dotProduct c c = c 0 ^ 2 + c 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two]
        ring
      rw [hquad, hcc]
      nlinarith [sq_nonneg (c 0)]
  have hmax : hA.isHermitian.isSymm.maxEigenvalue = 4 := by
    refine le_antisymm ?_ ?_
    · refine hA.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hquad : dotProduct c (A *ᵥ c) = 4 * c 0 ^ 2 + c 1 ^ 2 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      have hcc : dotProduct c c = c 0 ^ 2 + c 1 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_two]
        ring
      rw [hquad, hcc]
      nlinarith [sq_nonneg (c 1)]
    · have hle := hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1, 0]
      have hdot : dotProduct ![1, 0] (![1, 0] : Fin 2 → ℝ) = 1 := by
        simp [dotProduct, Fin.sum_univ_two]
      have hquad : dotProduct ![1, 0] (A *ᵥ ![1, 0]) = 4 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      simpa [hdot, hquad] using hle
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hue₁_orth : ⟪u, e₁⟫_ℝ = 0 := by simp [u, e₁, EuclideanSpace.inner_single_left]
  have hAu : A.toEuclideanLin u = (4 : ℝ) • u := by
    ext i
    fin_cases i <;> simp [A, u, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hAe₁ : A.toEuclideanLin e₁ = (1 : ℝ) • e₁ := by
    ext i
    fin_cases i <;> simp [A, e₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hu_eig : Module.End.HasEigenvector A.toEuclideanLin hA.isHermitian.isSymm.maxEigenvalue u :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [hmax]; exact hAu),
      norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)⟩
  have hcontract : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (4 - 3) * ‖w‖ := by
    intro w hw
    have hw0 : w 0 = 0 := by simpa [u, EuclideanSpace.inner_single_left] using hw
    have hAw : A.toEuclideanLin w = w := by
      ext i
      fin_cases i <;>
        simp [A, hw0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hAw]
    linarith
  have hv₀_norm : ‖v₀‖ = 1 := by
    have horth : ⟪(1 / √2 : ℝ) • u, (1 / √2 : ℝ) • e₁⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, hue₁_orth, mul_zero, mul_zero]
    have hsq : ‖v₀‖ ^ 2 = 1 ^ 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, norm_smul,
        hu_norm, he₁_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / √2), ← sq, div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg v₀) zero_le_one).mp hsq
  have huv₀ : ⟪u, v₀⟫_ℝ = 1 / √2 := by
    simp [v₀, inner_add_right, inner_smul_right, hu_norm, hue₁_orth]
  have huv₀_ne : ⟪u, v₀⟫_ℝ ≠ 0 := by
    rw [huv₀]
    positivity
  have hfig2 : ∀ k ≥ 6, ‖powerIterResidual A (A.normalizedPowerIter k v₀)‖ < (1 / 100 : ℝ) := by
    intro k hk
    have hbound := norm_powerIterResidual_normalizedPowerIter_le hA.isHermitian hu_norm hAu
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4)
      hcontract hv₀_norm (by positivity : (0 : ℝ) < 1 / √2)
      (by rw [huv₀, abs_of_pos (by positivity)]) k
    have hpow_le : ((4 - 3 : ℝ) / 4) ^ k ≤ (1 / 4 : ℝ) ^ 6 := by
      rw [show (4 - 3 : ℝ) / 4 = 1 / 4 by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hsqrt2_lt : √2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hnum_lt : 3 * 4 * (((4 - 3 : ℝ) / 4) ^ k / (1 / √2)) < (1 / 100 : ℝ) := by
      calc 3 * 4 * (((4 - 3 : ℝ) / 4) ^ k / (1 / √2))
          = 12 * √2 * ((4 - 3 : ℝ) / 4) ^ k := by rw [div_div_eq_mul_div, div_one]; ring
        _ ≤ 12 * √2 * (1 / 4 : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < 12 * 2 * (1 / 4 : ℝ) ^ 6 := by nlinarith
        _ < 1 / 100 := by norm_num
    exact hbound.trans_lt hnum_lt
  have h6_norm : ‖A.normalizedPowerIter 6 v₀‖ = 1 :=
    norm_normalizedPowerIter_succ hA (norm_ne_zero_iff.mp (by rw [hv₀_norm]; exact one_ne_zero)) 5
  have hnear6 := (exists_powerIterResidual_lt hA hu_eig huv₀_ne).2 (1 / 100)
    (A.normalizedPowerIter 6 v₀) h6_norm (hfig2 6 le_rfl)
  have hray0 : powerIterRayleigh A (A.normalizedPowerIter 0 v₀) = 5 / 2 := by
    rw [Matrix.normalizedPowerIter_zero, powerIterRayleigh_def]
    have hAv₀ : A.toEuclideanLin v₀ = (4 / √2) • u + (1 / √2) • e₁ := by
      dsimp only [v₀]
      rw [map_add, map_smul, map_smul, hAu, hAe₁, smul_smul, smul_smul]
      ring_nf
    rw [hAv₀, show v₀ = (1 / √2) • u + (1 / √2) • e₁ from rfl]
    have hwu : ⟪e₁, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hue₁_orth
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, hue₁_orth, hwu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu_norm, he₁_norm]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [conj_trivial, one_pow, mul_one, mul_zero, add_zero, zero_add]
    calc (1 / √2 * (4 / √2)) + (1 / √2 * (1 / √2))
        = 5 / (√2 ^ 2) := by ring
      _ = 5 / 2 := by rw [hsq2]
  have hsum_pos : 0 < hA.isHermitian.isSymm.minEigenvalue +
      powerIterRayleigh A (A.normalizedPowerIter 0 v₀) := by
    rw [hmin, hray0]
    norm_num
  have hunder : hA.isHermitian.isSymm.minEigenvalue +
      powerIterRayleigh A (A.normalizedPowerIter 0 v₀) <
        hA.isHermitian.isSymm.maxEigenvalue := by
    rw [hmin, hmax, hray0]
    norm_num
  exact ⟨hA, hmin, hmax, by linarith, hu_eig, hv₀_norm, huv₀_ne, hfig2, hnear6.1, hsum_pos,
    hunder, spectralRadius_gt_one_of_underestimate hA hsum_pos hunder⟩

end Papers.arxiv_2302_08868

end
