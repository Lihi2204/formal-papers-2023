module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Generalizing the SVD of a matrix
   under non-standard inner product and its applications to linear ill-posed problems",
   arXiv:2312.10403, https://arxiv.org/abs/2312.10403. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Standard SVD Properties, Schatten Norms, and Ill-Posed Linear Systems

This module formalizes Section 1 (Eqs. (1.1)–(1.2)) and Section 2
(Theorem 2.1, Theorem 2.2 Eckart–Young–Mirsky, Theorem 2.3 (Eq. (2.5)), and
Eq. (2.6)) of Haibo Li, *Generalizing the SVD of a matrix under non-standard
inner product and its applications to linear ill-posed problems* (`arXiv:2312.10403v1`), under
standard Lean axioms.

## Main declarations

* `fullSVD_eq_mul_sigmaMatrix_mul_transpose`, `fullSVD_transpose_mul_eq_sigmaMatrix`,
  `exists_fullSVD_transpose_mul_eq`: full orthogonal SVD diagonalization
  `\hat{U}^T A \hat{V} = \hat{\Sigma}` (Eqs. (1.1)–(1.2)).
* `schattenNorm`, `schattenSpectralNorm`, `schattenNorm_eq_tauCeti_schatten`,
  `schattenNorm_nonneg`, `schattenNorm_eq_zero_iff`, `schattenNorm_smul`, `schattenNorm_add_le`,
  `schattenNorm_orthogonal_mul_orthogonal`, `schattenNorm_one`, `schattenNorm_two`,
  `schattenSpectralNorm_eq_singularValue_zero`, `schattenSpectralNorm_eq_sSup_ratio`,
  `exists_attains_schattenSpectralNorm_ratio`: Schatten `p`-norms, orthogonal invariance, and the
  nuclear (`p = 1`), Frobenius (`p = 2`), and spectral (`p = ∞`) endpoints (Theorem 2.1).
* `rankKApprox`, `rank_rankKApprox_le`, `schattenSpectralNorm_sub_rankKApprox`,
  `singularValue_le_schattenSpectralNorm_sub_of_rank_le`, `eckartYoungMirsky_spectral`: truncated
  rank-`k` SVD approximant and the Eckart–Young–Mirsky spectral optimality theorem (Theorem 2.2).
* `svdLeastSquaresSol`, `svdLeastSquaresSol_eq_sum_range_rank`,
  `svdLeastSquaresSol_eq_pinv_mulVec`, `isLeastSquaresSol_svdLeastSquaresSol`,
  `norm_svdLeastSquaresSol_le`, `isLeastSquaresSol_min_norm_iff_eq_svdLeastSquaresSol`,
  `existsUnique_svdLeastSquaresSol`: SVD expansion of the unique
  minimum-`2`-norm Euclidean least-squares solution (Theorem 2.3).
* `svdTikhonovSol`, `svdTikhonovSol_eq_sum_range_rank`, `toLp_svdTikhonovSol_eq_tikhonovMatrix`,
  `isLeast_tikhonovObjective_svdTikhonovSol`, `tikhonovObjective_eq_svdTikhonovSol_iff`: filtered
  SVD expansion of the Tikhonov regularized solution (Eq. (2.6)).
-/

public section

namespace Papers.arxiv_2312_10403

open scoped Matrix InnerProductSpace ENNReal ComplexOrder

/-! ### 1. Full Orthogonal SVD Equations (Eqs. (1.1)–(1.2)) -/

section FullSVDEquations

/-- Reconstruction form `A = D.U * D.sigmaMatrix * D.Vᵀ` of a full orthogonal SVD
(Eqs. (1.1)–(1.2)). -/
theorem fullSVD_eq_mul_sigmaMatrix_mul_transpose {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) :
    A = D.U * D.sigmaMatrix * D.Vᵀ :=
  h.2.2.2.2

/-- Diagonalization form `D.Uᵀ * A * D.V = D.sigmaMatrix` of a full orthogonal SVD
(Eq. (1.1)). -/
theorem fullSVD_transpose_mul_eq_sigmaMatrix {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsFullSVD A) :
    D.Uᵀ * A * D.V = D.sigmaMatrix := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp h.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h.2.1
  calc
    D.Uᵀ * A * D.V
        = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by rw [h.2.2.2.2, Matrix.FullSVD.eval_def]
    _ = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
    _ = D.sigmaMatrix := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

/-- Existence of orthogonal matrices `U ∈ O(m)` and `V ∈ O(n)` and nonincreasing singular values
`s : Fin (min m n) → ℝ` satisfying `Uᵀ * A * V = Σ` (Eqs. (1.1)–(1.2)). -/
theorem exists_fullSVD_transpose_mul_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin (min m n) → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i, 0 ≤ s i) ∧ Antitone s ∧
        Uᵀ * A * V = (⟨U, s, V⟩ : Matrix.FullSVD m n).sigmaMatrix ∧
        A = U * (⟨U, s, V⟩ : Matrix.FullSVD m n).sigmaMatrix * Vᵀ := by
  let D := Matrix.canonicalFullSVD A
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  exact ⟨D.U, D.V, D.s, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1,
    fullSVD_transpose_mul_eq_sigmaMatrix hD, fullSVD_eq_mul_sigmaMatrix_mul_transpose hD⟩

end FullSVDEquations

/-! ### 2. Schatten `p`-Norms and Spectral Norm (Theorem 2.1) -/

section SchattenNorms

/-- The Schatten `p`-norm `(∑ᵢ σᵢ(A)ᵖ)^(1/p)` of a real `m × n` matrix `A` for finite `p`
(Theorem 2.1). -/
@[expose] noncomputable def schattenNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) : ℝ :=
  (∑ i : Fin (min m n), (Matrix.canonicalFullSVD A).s i ^ p) ^ (1 / p)

/-- Definitional expansion of `schattenNorm`. -/
@[simp]
theorem schattenNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    schattenNorm A p = (∑ i : Fin (min m n), (Matrix.canonicalFullSVD A).s i ^ p) ^ (1 / p) := rfl

/-- The spectral norm (`p = ∞` Schatten norm) `‖A‖₂ = ‖A.toEuclideanLin.toContinuousLinearMap‖`
of a real `m × n` matrix `A` (Theorem 2.1). -/
@[expose] noncomputable def schattenSpectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A.toEuclideanLin.toContinuousLinearMap‖

/-- Definitional expansion of `schattenSpectralNorm`. -/
@[simp]
theorem schattenSpectralNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    schattenSpectralNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := rfl

/-- Nonnegativity of `schattenNorm A p` for all `p : ℝ`. -/
theorem schattenNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : ℝ) :
    0 ≤ schattenNorm A p :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg ((Matrix.isFullSVD_canonicalFullSVD A).2.2.1 i) p) _

/-- Identification of `schattenNorm A p` (`1 ≤ p`) with `TauCeti`'s operator Schatten seminorm
`TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
theorem schattenNorm_eq_tauCeti_schatten {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    schattenNorm A p =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
        (ENNReal.ofReal p) A.toEuclideanLin := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  intro _
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [schattenNorm_def,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  have hf0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
  rw [← A.toEuclideanLin.sum_fin_singularValues (· ^ p) hf0]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by simp
  have hle : min m n ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp [hn]
  refine Finset.sum_bij_ne_zero (fun i _ _ ↦ Fin.castLE hle i)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hle h)
    (fun j _ hj ↦ ?_) (fun i _ _ ↦ ?_)
  · have hjm : (j : ℕ) < min m n := by
      refine lt_min (lt_of_not_ge fun hge ↦ hj ?_) (j.2.trans_eq hn)
      have hge' : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) ≤ j := hm.trans_le hge
      rw [A.toEuclideanLin.singularValues_of_finrank_le_right hge', hf0]
    refine ⟨⟨j, hjm⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
    simpa [(Matrix.isFullSVD_canonicalFullSVD A).singularValues_eq ⟨j, hjm⟩] using hj
  · simp [(Matrix.isFullSVD_canonicalFullSVD A).singularValues_eq i]

/-- Definiteness of the Schatten `p`-norm for `1 ≤ p`: `‖A‖_p = 0 ↔ A = 0` (Theorem 2.1). -/
theorem schattenNorm_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm A p = 0 ↔ A = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [schattenNorm_eq_tauCeti_schatten A hp,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff,
    Matrix.toEuclideanLin.map_eq_zero_iff]

/-- Absolute homogeneity of the Schatten `p`-norm for `1 ≤ p`: `‖c • A‖_p = |c| * ‖A‖_p`
(Theorem 2.1). -/
theorem schattenNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm (c • A) p = |c| * schattenNorm A p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [schattenNorm_eq_tauCeti_schatten (c • A) hp, schattenNorm_eq_tauCeti_schatten A hp,
    map_smul, map_smul_eq_mul, Real.norm_eq_abs]

/-- Triangle inequality for the Schatten `p`-norm for `1 ≤ p`: `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p`
(Theorem 2.1). -/
theorem schattenNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) {p : ℝ} (hp : 1 ≤ p) :
    schattenNorm (A + B) p ≤ schattenNorm A p + schattenNorm B p := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [schattenNorm_eq_tauCeti_schatten (A + B) hp, schattenNorm_eq_tauCeti_schatten A hp,
    schattenNorm_eq_tauCeti_schatten B hp, map_add]
  exact map_add_le_add _ _ _

/-- Helper: real orthogonal matrices belong to `Matrix.unitaryGroup`. -/
private lemma mem_unitaryGroup_of_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) : Q ∈ Matrix.unitaryGroup (Fin k) ℝ :=
  Matrix.mem_unitaryGroup_iff.mpr <| by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hQ

/-- Helper: transposing a real orthogonal matrix preserves orthogonal-group membership. -/
private lemma transpose_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hQ

/-- Helper: multiplying on the left and right by orthogonal matrices preserves singular values. -/
private lemma singularValues_orthogonal_mul_orthogonal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Uᵀ * A * V).toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
  let uU : Matrix.unitaryGroup (Fin m) ℝ :=
    ⟨Uᵀ, mem_unitaryGroup_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hU)⟩
  let uV : Matrix.unitaryGroup (Fin n) ℝ := ⟨V, mem_unitaryGroup_of_mem_orthogonalGroup hV⟩
  let eU := Matrix.UnitaryGroup.toLinearIsometryEquiv uU
  let eV := Matrix.UnitaryGroup.toLinearIsometryEquiv uV
  have hcomp : (Uᵀ * A * V).toEuclideanLin =
      (eU : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ
        A.toEuclideanLin ∘ₗ (eV : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    ext x i
    simp [eU, eV, uU, uV, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hcomp, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Two-sided orthogonal invariance of the Schatten `p`-norm: `‖Uᵀ * A * V‖_p = ‖A‖_p` for all
orthogonal matrices `U ∈ O(m)` and `V ∈ O(n)` (Theorem 2.1). -/
theorem schattenNorm_orthogonal_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (p : ℝ) :
    schattenNorm (Uᵀ * A * V) p = schattenNorm A p := by
  simp only [schattenNorm_def]
  congr 2
  funext i
  rw [(Matrix.isFullSVD_canonicalFullSVD (Uᵀ * A * V)).singularValues_eq i,
    (Matrix.isFullSVD_canonicalFullSVD A).singularValues_eq i,
    singularValues_orthogonal_mul_orthogonal A hU hV]

/-- Two-sided orthogonal invariance of the spectral norm: `‖Uᵀ * A * V‖₂ = ‖A‖₂` (Theorem 2.1). -/
theorem schattenSpectralNorm_orthogonal_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    schattenSpectralNorm (Uᵀ * A * V) = schattenSpectralNorm A := by
  simp only [schattenSpectralNorm_def,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    singularValues_orthogonal_mul_orthogonal A hU hV]

/-- Special case `p = 1`: `schattenNorm A 1` equals the nuclear norm `∑ᵢ σᵢ(A)` (Theorem 2.1(1)). -/
theorem schattenNorm_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    schattenNorm A 1 = ∑ i : Fin (min m n), (Matrix.canonicalFullSVD A).s i := by
  simp [schattenNorm_def]

/-- Special case `p = 2`: `schattenNorm A 2` equals the Frobenius norm `√(∑ᵢ ∑ⱼ Aᵢⱼ²)`
(Theorem 2.1(2)). -/
theorem schattenNorm_two {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    schattenNorm A 2 = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, A i j ^ 2) := by
  have hsum := (Matrix.isOrderedThinSVD_canonicalThinSVD A).1.sum_sq_eq_sum_sq_entries
  rw [schattenNorm_def, ← hsum, Real.sqrt_eq_rpow]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Real.rpow_two _

/-- Special case `p = ∞`: the spectral norm equals the largest singular value `σ₀(A)` whenever
`0 < min m n` (Theorem 2.1(3)). -/
theorem schattenSpectralNorm_eq_singularValue_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (h0 : 0 < min m n) :
    schattenSpectralNorm A = (Matrix.canonicalFullSVD A).s ⟨0, h0⟩ :=
  ((Matrix.isOrderedThinSVD_canonicalThinSVD A).singularValues_zero_eq_l2_opNorm h0).symm

/-- Attainment of the Rayleigh-type operator-norm ratio `‖Ax‖₂ / ‖x‖₂ = ‖A‖₂` for `0 < n`
(Theorem 2.1). -/
theorem exists_attains_schattenSpectralNorm_ratio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hn : 0 < n) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧
      ‖WithLp.toLp 2 (A *ᵥ x)‖ / ‖WithLp.toLp 2 x‖ = schattenSpectralNorm A := by
  by_cases hm : 0 < m
  · have hmin : 0 < min m n := lt_min hm hn
    let D := Matrix.canonicalThinSVD A
    have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
    let v0 : Fin n → ℝ := fun j ↦ D.V j ⟨0, hmin⟩
    let u0 : Fin m → ℝ := fun i ↦ D.U i ⟨0, hmin⟩
    have hv0_norm : ‖WithLp.toLp 2 v0‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 v0‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [v0, dotProduct, sq] using hthin.1.dotProduct_col_V ⟨0, hmin⟩ ⟨0, hmin⟩
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hv0_ne : v0 ≠ 0 := fun h0 ↦
      zero_ne_one (by rwa [h0, WithLp.toLp_zero, norm_zero] at hv0_norm)
    have hu0_norm : ‖WithLp.toLp 2 u0‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 u0‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [u0, dotProduct, sq] using hthin.1.dotProduct_col_U ⟨0, hmin⟩ ⟨0, hmin⟩
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hAv0 : A *ᵥ v0 = D.s ⟨0, hmin⟩ • u0 := hthin.1.mulVec_col_V ⟨0, hmin⟩
    refine ⟨v0, hv0_ne, ?_⟩
    rw [hAv0, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (hthin.1.2.2.1 ⟨0, hmin⟩),
      hu0_norm, hv0_norm, mul_one, div_one,
      schattenSpectralNorm_eq_singularValue_zero A hmin]
    rfl
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, hn⟩
      simp at this
    · have hA0 : A = 0 := Subsingleton.elim A 0
      have hclm0 : A.toEuclideanLin.toContinuousLinearMap = 0 := Subsingleton.elim _ _
      rw [schattenSpectralNorm_def, hclm0, norm_zero, hA0, Matrix.zero_mulVec,
        WithLp.toLp_zero, norm_zero, zero_div]

/-- Variational characterization of the spectral norm as the supremum of `‖Ax‖₂ / ‖x‖₂` over
nonzero vectors `x ≠ 0` (Theorem 2.1). -/
theorem schattenSpectralNorm_eq_sSup_ratio {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    schattenSpectralNorm A =
      sSup {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = ‖WithLp.toLp 2 (A *ᵥ x)‖ / ‖WithLp.toLp 2 x‖} := by
  let S : Set ℝ :=
    {r : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ r = ‖WithLp.toLp 2 (A *ᵥ x)‖ / ‖WithLp.toLp 2 x‖}
  by_cases hn : 0 < n
  · obtain ⟨x0, hx0_ne, hx0_eq⟩ := exists_attains_schattenSpectralNorm_ratio A hn
    have hratio : ∀ x : Fin n → ℝ, x ≠ 0 →
        ‖WithLp.toLp 2 (A *ᵥ x)‖ / ‖WithLp.toLp 2 x‖ ≤ schattenSpectralNorm A := by
      intro x hx
      have hx_pos : 0 < ‖WithLp.toLp 2 x‖ :=
        norm_pos_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h)
      rw [div_le_iff₀ hx_pos]
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        A.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 x)
    have hbdd : BddAbove S := ⟨schattenSpectralNorm A, by rintro r ⟨x, hx, rfl⟩; exact hratio x hx⟩
    exact le_antisymm (le_csSup hbdd ⟨x0, hx0_ne, hx0_eq.symm⟩)
      (csSup_le ⟨_, ⟨x0, hx0_ne, rfl⟩⟩ fun r ⟨x, hx, hr⟩ ↦ hr ▸ hratio x hx)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hS : S = ∅ := by
      ext r
      simp only [S, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, _⟩
      exact absurd (Subsingleton.elim x 0) hx
    have hclm0 : A.toEuclideanLin.toContinuousLinearMap = 0 := Subsingleton.elim _ _
    change schattenSpectralNorm A = sSup S
    rw [hS, Real.sSup_empty, schattenSpectralNorm_def, hclm0, norm_zero]

end SchattenNorms

/-! ### 3. Eckart–Young–Mirsky Low-Rank Approximation (Theorem 2.2) -/

section EckartYoungMirsky

/-- Helper: outer-product matrix-vector action `(u ⊗ v) *ᵥ x = (v ⬝ᵥ x) • u`. -/
private lemma vecMulVec_mulVec_eq {m n : ℕ} (u : Fin m → ℝ) (v x : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = dotProduct v x • u := by
  ext r
  simp only [Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply, dotProduct,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Helper: squared Euclidean norm of a linear combination of the thin left singular vectors. -/
private lemma norm_sq_sum_smul_col_U {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin (min m n) → ℝ) :
    ‖WithLp.toLp 2 (∑ i : Fin (min m n),
        w i • (fun r ↦ (Matrix.canonicalThinSVD A).U r i))‖ ^ 2 =
      ∑ i : Fin (min m n), w i ^ 2 := by
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm,
    Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · have hfact :
        ∑ r : Fin m, (w i * D.U r i) * (w i * D.U r i) =
          (w i * w i) * dotProduct (fun r ↦ D.U r i) (fun r ↦ D.U r i) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfact, hthin.1.dotProduct_col_U i i]
    simp
  · have hfact :
        ∑ r : Fin m, (w i * D.U r i) * (w j * D.U r j) =
          (w i * w j) * dotProduct (fun r ↦ D.U r i) (fun r ↦ D.U r j) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hfact, hthin.1.dotProduct_col_U i j, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm,
      mul_zero]

/-- Helper: squared Euclidean norm of a linear combination of the thin right singular vectors. -/
private lemma norm_sq_sum_smul_col_V {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w : Fin (min m n) → ℝ) :
    ‖WithLp.toLp 2 (∑ i : Fin (min m n),
        w i • (fun c ↦ (Matrix.canonicalThinSVD A).V c i))‖ ^ 2 =
      ∑ i : Fin (min m n), w i ^ 2 := by
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm,
    Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
  · have hfact :
        ∑ c : Fin n, (w i * D.V c i) * (w i * D.V c i) =
          (w i * w i) * dotProduct (fun c ↦ D.V c i) (fun c ↦ D.V c i) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hfact, hthin.1.dotProduct_col_V i i]
    simp
  · have hfact :
        ∑ c : Fin n, (w i * D.V c i) * (w j * D.V c j) =
          (w i * w j) * dotProduct (fun c ↦ D.V c i) (fun c ↦ D.V c j) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hfact, hthin.1.dotProduct_col_V i j, ite_eq_right_iff.mpr fun h ↦ absurd h hji.symm,
      mul_zero]

/-- The truncated rank-`k` SVD approximant `Âₖ = ∑_{i < k} σᵢ uᵢ vᵢᵀ` of `A`
(Theorem 2.2). -/
@[expose] noncomputable def rankKApprox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let D := Matrix.canonicalThinSVD A
  ∑ i : Fin (min m n),
    if (i : ℕ) < k then
      D.s i • Matrix.vecMulVec (fun r ↦ D.U r i) (fun c ↦ D.V c i)
    else 0

/-- Definitional expansion of `rankKApprox`. -/
theorem rankKApprox_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    rankKApprox A k =
      let D := Matrix.canonicalThinSVD A
      ∑ i : Fin (min m n),
        if (i : ℕ) < k then
          D.s i • Matrix.vecMulVec (fun r ↦ D.U r i) (fun c ↦ D.V c i)
        else 0 := rfl

/-- Entrywise evaluation formula for `rankKApprox`. -/
@[simp]
theorem rankKApprox_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (r : Fin m) (c : Fin n) :
    rankKApprox A k r c =
      ∑ i : Fin (min m n),
        if (i : ℕ) < k then
          (Matrix.canonicalThinSVD A).s i *
            ((Matrix.canonicalThinSVD A).U r i * (Matrix.canonicalThinSVD A).V c i)
        else 0 := by
  simp only [rankKApprox_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [Matrix.vecMulVec_apply]

/-- Helper: any outer-product matrix `Matrix.vecMulVec u v` has rank at most `1`. -/
private lemma rank_vecMulVec_le_one {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hsub : LinearMap.range (Matrix.vecMulVec u v).toEuclideanLin ≤
      Submodule.span ℝ ({WithLp.toLp 2 u} : Set (EuclideanSpace ℝ (Fin m))) := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨dotProduct v x.ofLp, ?_⟩
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec, Matrix.mulVec,
      dotProduct, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact (Submodule.finrank_mono hsub).trans (by
    simpa using finrank_span_le_card ({WithLp.toLp 2 u} : Set (EuclideanSpace ℝ (Fin m))))

/-- Helper: subadditivity of matrix rank over finite sums. -/
private lemma rank_sum_le_sum_rank {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : (f a + ∑ i ∈ s, f i).rank ≤ (f a).rank + (∑ i ∈ s, f i).rank := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
        Matrix.rank_eq_finrank_range_toEuclideanLin,
        Matrix.rank_eq_finrank_range_toEuclideanLin, map_add]
      have h1 := Submodule.finrank_mono
        (LinearMap.range_add_le (f a).toEuclideanLin (∑ i ∈ s, f i).toEuclideanLin)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (f a).toEuclideanLin) (LinearMap.range (∑ i ∈ s, f i).toEuclideanLin)
      linarith
    exact hadd.trans (Nat.add_le_add_left ih _)

/-- The truncated SVD approximant `rankKApprox A k` has rank at most `k` (Theorem 2.2). -/
theorem rank_rankKApprox_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (rankKApprox A k).rank ≤ k := by
  rw [rankKApprox_def, ← Finset.sum_filter]
  have hsmul : ∀ (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ), (c • M).rank ≤ M.rank := by
    intro c M
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨c • x, by simp [map_smul]⟩
  calc
    (∑ i ∈ Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < k,
        (Matrix.canonicalThinSVD A).s i •
          Matrix.vecMulVec (fun r ↦ (Matrix.canonicalThinSVD A).U r i)
            (fun c ↦ (Matrix.canonicalThinSVD A).V c i)).rank
        ≤ ∑ i ∈ Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < k, 1 :=
          (rank_sum_le_sum_rank _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (hsmul _ _).trans (rank_vecMulVec_le_one _ _)
    _ = min k (min m n) := by
          simp only [Finset.sum_const, Fin.card_filter_val_lt, smul_eq_mul, mul_one]
          omega
    _ ≤ k := min_le_left k (min m n)

/-- Helper: Bessel's inequality for the leading `min m n` right singular vectors of `A`. -/
private lemma sum_sq_dotProduct_col_V_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ∑ i : Fin (min m n),
        dotProduct (fun c ↦ (Matrix.canonicalThinSVD A).V c i) x ^ 2 ≤
      ‖WithLp.toLp 2 x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D := Matrix.canonicalFullSVD A
  have hD := Matrix.isFullSVD_canonicalFullSVD A
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (fun c ↦ D.V c j)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hentry := congrFun (congrFun hVgram j₁) j₂
    simpa [v, PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hentry
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho (finrank_euclideanSpace.symm)
  have hb0 : ∀ j, b0 j = v j := fun j ↦ by simp [b0]
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hparseval : ∑ j : Fin n, ⟪b j, WithLp.toLp 2 x⟫_ℝ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (WithLp.toLp 2 x)
  rw [← hparseval]
  have hcast : ∀ i : Fin (min m n),
      dotProduct (fun c ↦ (Matrix.canonicalThinSVD A).V c i) x ^ 2 =
        ⟪b (Fin.castLE (min_le_right m n) i), WithLp.toLp 2 x⟫_ℝ ^ 2 := by
    intro i
    have hbi : b (Fin.castLE (min_le_right m n) i) = v (Fin.castLE (min_le_right m n) i) := by
      simp [b, hb0]
    rw [hbi]
    congr 1
    simp [v, PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm, D,
      Matrix.canonicalThinSVD_def]
  simp_rw [hcast]
  have himg : ∑ j ∈ Finset.univ.image (Fin.castLE (min_le_right m n)),
      ⟪b j, WithLp.toLp 2 x⟫_ℝ ^ 2 =
      ∑ i : Fin (min m n), ⟪b (Fin.castLE (min_le_right m n) i), WithLp.toLp 2 x⟫_ℝ ^ 2 :=
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective (min_le_right m n) h
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ)
    (f := fun j : Fin n ↦ ⟪b j, WithLp.toLp 2 x⟫_ℝ ^ 2)
    (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Spectral norm error of the truncated rank-`k` SVD approximant:
`‖A - Âₖ‖₂ = σ_{k+1}` (0-indexed `s ⟨k, ...⟩`) for `k < A.rank` (Theorem 2.2). -/
theorem schattenSpectralNorm_sub_rankKApprox {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : k < A.rank) :
    have : k < min m n := lt_of_lt_of_le hk <|
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    schattenSpectralNorm (A - rankKApprox A k) =
      (Matrix.canonicalFullSVD A).s ⟨k, ‹k < min m n›⟩ := by
  have hkmin : k < min m n := lt_of_lt_of_le hk <|
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hdiff_eq : A - rankKApprox A k =
      ∑ i : Fin (min m n),
        if k ≤ (i : ℕ) then
          D.s i • Matrix.vecMulVec (fun r ↦ D.U r i) (fun c ↦ D.V c i)
        else 0 := by
    conv_lhs => arg 1; rw [hthin.1.eq_sum_smul_vecMulVec]
    rw [rankKApprox_def, ← Finset.sum_sub_distrib]
    dsimp only [D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : (i : ℕ) < k
    · simp [hik, not_le_of_gt hik]
    · simp [hik, not_lt.mp hik]
  have hmulVec : ∀ x : Fin n → ℝ,
      (A - rankKApprox A k) *ᵥ x =
        ∑ i : Fin (min m n),
          (if k ≤ (i : ℕ) then D.s i * dotProduct (fun c ↦ D.V c i) x else 0) •
            (fun r ↦ D.U r i) := by
    intro x
    rw [hdiff_eq, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hik
    · rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_smul]
    · simp
  refine le_antisymm ?_ ?_
  · rw [schattenSpectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (hthin.1.2.2.1 ⟨k, hkmin⟩) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (hthin.1.2.2.1 ⟨k, hkmin⟩) (norm_nonneg x))).mp ?_
    have hdiff_clm : (A - rankKApprox A k).toEuclideanLin.toContinuousLinearMap x =
        WithLp.toLp 2 ((A - rankKApprox A k) *ᵥ x.ofLp) := rfl
    rw [hdiff_clm, hmulVec x.ofLp, norm_sq_sum_smul_col_U]
    calc
      ∑ i : Fin (min m n),
          (if k ≤ (i : ℕ) then D.s i * dotProduct (fun c ↦ D.V c i) x.ofLp else 0) ^ 2
          ≤ ∑ i : Fin (min m n),
              D.s ⟨k, hkmin⟩ ^ 2 * dotProduct (fun c ↦ D.V c i) x.ofLp ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hik
            · rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hthin.1.2.2.1 i) (hthin.2 hik) 2) (sq_nonneg _)
            · norm_num
              exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = D.s ⟨k, hkmin⟩ ^ 2 *
            ∑ i : Fin (min m n), dotProduct (fun c ↦ D.V c i) x.ofLp ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ D.s ⟨k, hkmin⟩ ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_sq_dotProduct_col_V_le A x.ofLp) (sq_nonneg _)
      _ = (D.s ⟨k, hkmin⟩ * ‖x‖) ^ 2 := by ring
  · let vk : Fin n → ℝ := fun c ↦ D.V c ⟨k, hkmin⟩
    let uk : Fin m → ℝ := fun r ↦ D.U r ⟨k, hkmin⟩
    have hvk_norm : ‖WithLp.toLp 2 vk‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 vk‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [vk, dotProduct, sq] using hthin.1.dotProduct_col_V ⟨k, hkmin⟩ ⟨k, hkmin⟩
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have huk_norm : ‖WithLp.toLp 2 uk‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 uk‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [uk, dotProduct, sq] using hthin.1.dotProduct_col_U ⟨k, hkmin⟩ ⟨k, hkmin⟩
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hAvk : (A - rankKApprox A k) *ᵥ vk = D.s ⟨k, hkmin⟩ • uk := by
      rw [hmulVec vk, Finset.sum_eq_single ⟨k, hkmin⟩]
      · have hdot : dotProduct (fun c ↦ D.V c ⟨k, hkmin⟩) vk = 1 := by
          simpa [vk] using hthin.1.dotProduct_col_V ⟨k, hkmin⟩ ⟨k, hkmin⟩
        simp [hdot, uk]
      · intro i _ hi
        have hdot : dotProduct (fun c ↦ D.V c i) vk = 0 := by
          simpa [vk, hi] using hthin.1.dotProduct_col_V i ⟨k, hkmin⟩
        simp [hdot]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hle := (A - rankKApprox A k).toEuclideanLin.toContinuousLinearMap.le_opNorm
      (WithLp.toLp 2 vk)
    have hclm : (A - rankKApprox A k).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 vk) =
        WithLp.toLp 2 ((A - rankKApprox A k) *ᵥ vk) := rfl
    rw [hclm, hAvk, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg (hthin.1.2.2.1 ⟨k, hkmin⟩), huk_norm, hvk_norm, mul_one, mul_one] at hle
    exact hle

/-- Eckart–Young–Mirsky spectral lower bound: for every matrix `X` of rank at most `k`,
`σ_{k+1} ≤ ‖A - X‖₂` (Theorem 2.2). -/
theorem singularValue_le_schattenSpectralNorm_sub_of_rank_le {m n : ℕ}
    (A X : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : k < A.rank) (hX : X.rank ≤ k) :
    have : k < min m n := lt_of_lt_of_le hk <|
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    (Matrix.canonicalFullSVD A).s ⟨k, ‹k < min m n›⟩ ≤ schattenSpectralNorm (A - X) := by
  have hkmin : k < min m n := lt_of_lt_of_le hk <|
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  intro _
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  let R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    X.toEuclideanLin.toContinuousLinearMap
  have hR_rank : (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).rank ≤ k := by
    have h1 : (R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).rank =
        (Matrix.toEuclideanLin X).rank := by
      congr 1
    rw [h1, LinearMap.rank, ← Module.finrank_eq_rank ℝ, ← X.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.cast_le.mpr hX
  have hsing : T.singularValue k ≤ ‖T - R‖₊ :=
    (T.le_singularValue_iff.mp le_rfl) R hR_rank
  have hs_eq : (Matrix.canonicalFullSVD A).s ⟨k, hkmin⟩ =
      ((T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).singularValues k : ℝ) :=
    (Matrix.isFullSVD_canonicalFullSVD A).singularValues_eq ⟨k, hkmin⟩
  rw [hs_eq, ← T.singularValue_eq_linearMap_singularValues k]
  have hdiff : (A - X).toEuclideanLin.toContinuousLinearMap = T - R := by
    ext x r
    simp [T, R, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [schattenSpectralNorm_def, hdiff, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr hsing

/-- **Theorem 2.2 (Eckart–Young–Mirsky).** For `k < A.rank`, the truncated rank-`k` SVD
approximant `rankKApprox A k` has rank at most `k`, achieves spectral error
`‖A - rankKApprox A k‖₂ = σ_{k+1}`, and minimizes `‖A - X‖₂` over all `X` with `X.rank ≤ k`. -/
theorem eckartYoungMirsky_spectral {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : k < A.rank) :
    have : k < min m n := lt_of_lt_of_le hk <|
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    (rankKApprox A k).rank ≤ k ∧
      schattenSpectralNorm (A - rankKApprox A k) =
        (Matrix.canonicalFullSVD A).s ⟨k, ‹k < min m n›⟩ ∧
      ∀ X : Matrix (Fin m) (Fin n) ℝ, X.rank ≤ k →
        schattenSpectralNorm (A - rankKApprox A k) ≤ schattenSpectralNorm (A - X) := by
  refine ⟨rank_rankKApprox_le A k, schattenSpectralNorm_sub_rankKApprox A hk, fun X hX ↦ ?_⟩
  rw [schattenSpectralNorm_sub_rankKApprox A hk]
  exact singularValue_le_schattenSpectralNorm_sub_of_rank_le A X hk hX

end EckartYoungMirsky

/-! ### 4. SVD Least-Squares and Tikhonov Regularized Solutions (Theorem 2.3 & Eq. (2.6)) -/

section LeastSquaresAndTikhonov

/-- The SVD expansion `x_LS = ∑_{σᵢ > 0} (uᵢᵀ b / σᵢ) vᵢ` of the minimum-`2`-norm least-squares
solution of `min_x ‖Ax - b‖₂` (Theorem 2.3). -/
@[expose] noncomputable def svdLeastSquaresSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Fin n → ℝ :=
  let D := Matrix.canonicalThinSVD A
  ∑ i : Fin (min m n),
    if 0 < D.s i then
      (dotProduct (fun r ↦ D.U r i) b / D.s i) • (fun c ↦ D.V c i)
    else 0

/-- Definitional expansion of `svdLeastSquaresSol`. -/
theorem svdLeastSquaresSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    svdLeastSquaresSol A b =
      let D := Matrix.canonicalThinSVD A
      ∑ i : Fin (min m n),
        if 0 < D.s i then
          (dotProduct (fun r ↦ D.U r i) b / D.s i) • (fun c ↦ D.V c i)
        else 0 := rfl

/-- Coordinate evaluation formula for `svdLeastSquaresSol`. -/
@[simp]
theorem svdLeastSquaresSol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n) :
    svdLeastSquaresSol A b c =
      ∑ i : Fin (min m n),
        if 0 < (Matrix.canonicalThinSVD A).s i then
          (dotProduct (fun r ↦ (Matrix.canonicalThinSVD A).U r i) b /
            (Matrix.canonicalThinSVD A).s i) * (Matrix.canonicalThinSVD A).V c i
        else 0 := by
  simp only [svdLeastSquaresSol_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Truncated sum over `Fin A.rank` matching Eq. (2.5):
`x_LS = ∑_{i=1}^r (uᵢᵀ b / σᵢ) vᵢ`. -/
theorem svdLeastSquaresSol_eq_sum_range_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    have : A.rank ≤ min m n :=
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    svdLeastSquaresSol A b =
      ∑ i : Fin A.rank,
        let idx : Fin (min m n) := Fin.castLE ‹A.rank ≤ min m n› i
        let D := Matrix.canonicalThinSVD A
        (dotProduct (fun r ↦ D.U r idx) b / D.s idx) • (fun c ↦ D.V c idx) := by
  have hr : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  dsimp only
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [svdLeastSquaresSol_def, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hr i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hthin.singularValues_pos_iff_lt_rank (Fin.castLE hr i)).mpr i.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  have hjr : (j : ℕ) < A.rank :=
    (hthin.singularValues_pos_iff_lt_rank j).mp (Finset.mem_filter.mp hj).2
  exact ⟨⟨j, hjr⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Helper: SVD expansion of `Aᵀ *ᵥ b`. -/
private lemma transpose_mulVec_eq_svd_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    Aᵀ *ᵥ b =
      ∑ i : Fin (min m n),
        ((Matrix.canonicalThinSVD A).s i *
            dotProduct (fun r ↦ (Matrix.canonicalThinSVD A).U r i) b) •
          (fun c ↦ (Matrix.canonicalThinSVD A).V c i) := by
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [hthin.1.transpose.eq_sum_smul_vecMulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_smul]
  simp

/-- Helper: `svdLeastSquaresSol A b` satisfies the normal equations `(Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b`. -/
private lemma transpose_mul_self_mulVec_svdLeastSquaresSol {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (Aᵀ * A) *ᵥ svdLeastSquaresSol A b = Aᵀ *ᵥ b := by
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [svdLeastSquaresSol_def, Matrix.mulVec_sum, transpose_mulVec_eq_svd_sum A b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hpos
  · rw [Matrix.mulVec_smul, hthin.1.transpose_mul_self_mulVec_col_V i, smul_smul]
    congr 1
    field_simp [hpos.ne']
  · have hs0 : D.s i = 0 := le_antisymm (not_lt.mp hpos) (hthin.1.2.2.1 i)
    rw [hs0]
    simp

/-- `svdLeastSquaresSol A b` is a Euclidean least-squares solution for `(A, b)` (Theorem 2.3). -/
theorem isLeastSquaresSol_svdLeastSquaresSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 (svdLeastSquaresSol A b)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_mul_self_mulVec_svdLeastSquaresSol A b

/-- Minimum-`2`-norm property of `svdLeastSquaresSol A b`: for every least-squares minimizer `y`
of `‖Ay - b‖₂`, `‖x_LS‖₂ ≤ ‖y‖₂` (Theorem 2.3). -/
theorem norm_svdLeastSquaresSol_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : A.IsLeastSquaresSol (WithLp.toLp 2 b) y) :
    ‖(WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖y‖ := by
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hnorm : (Aᵀ * A) *ᵥ y.ofLp = Aᵀ *ᵥ b := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, WithLp.ofLp_toLp] using
      (Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hy)
  have hcoeff : ∀ i : Fin (min m n), 0 < D.s i →
      dotProduct (fun c ↦ D.V c i) y.ofLp = dotProduct (fun r ↦ D.U r i) b / D.s i := by
    intro i hpos
    let vi : Fin n → ℝ := fun c ↦ D.V c i
    have h1 : dotProduct vi ((Aᵀ * A) *ᵥ y.ofLp) = D.s i ^ 2 * dotProduct vi y.ofLp := by
      have hsym : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym,
        hthin.1.transpose_mul_self_mulVec_col_V i, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct vi (Aᵀ *ᵥ b) = D.s i * dotProduct (fun r ↦ D.U r i) b := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        hthin.1.mulVec_col_V i, smul_dotProduct, smul_eq_mul]
    have h12 : D.s i ^ 2 * dotProduct vi y.ofLp = D.s i * dotProduct (fun r ↦ D.U r i) b := by
      rw [← h1, ← h2, hnorm]
    rw [eq_div_iff hpos.ne']
    nlinarith [sq (D.s i)]
  have hsq_le :
      ‖(WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have hrew : svdLeastSquaresSol A b =
        ∑ i : Fin (min m n),
          (if 0 < D.s i then dotProduct (fun r ↦ D.U r i) b / D.s i else 0) •
            (fun c ↦ D.V c i) := by
      rw [svdLeastSquaresSol_def]
      dsimp only [D]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hrew, norm_sq_sum_smul_col_V]
    calc
      ∑ i : Fin (min m n),
          (if 0 < D.s i then dotProduct (fun r ↦ D.U r i) b / D.s i else 0) ^ 2
          ≤ ∑ i : Fin (min m n), dotProduct (fun c ↦ D.V c i) y.ofLp ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hpos
            · rw [hcoeff i hpos]
            · rw [zero_pow (by decide : 2 ≠ 0)]
              exact sq_nonneg _
      _ ≤ ‖y‖ ^ 2 := sum_sq_dotProduct_col_V_le A y.ofLp
  nlinarith [norm_nonneg (WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n)),
    norm_nonneg y]

/-- Identification of `svdLeastSquaresSol A b` with the Moore–Penrose pseudoinverse action
`A.pinv *ᵥ b` (Theorem 2.3, Eq. (2.5)). -/
theorem svdLeastSquaresSol_eq_pinv_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    svdLeastSquaresSol A b = A.pinv *ᵥ b := by
  have hls := isLeastSquaresSol_svdLeastSquaresSol A b
  have hle := norm_svdLeastSquaresSol_le A b (A.isLeastSquaresSol_pinv (WithLp.toLp 2 b))
  have hge := A.norm_pinv_toEuclideanLin_le hls
  have heq : WithLp.toLp 2 (svdLeastSquaresSol A b) = A.pinv.toEuclideanLin (WithLp.toLp 2 b) :=
    (A.norm_eq_norm_pinv_iff_eq hls).mp (le_antisymm hle hge)
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp heq

/-- Characterization of the minimum-`2`-norm Euclidean least-squares solution: `x` minimizes
`‖Ax - b‖₂` with minimum `‖x‖₂` if and only if `x = WithLp.toLp 2 (svdLeastSquaresSol A b)`
(Theorem 2.3, Eq. (2.5)). -/
theorem isLeastSquaresSol_min_norm_iff_eq_svdLeastSquaresSol {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A.IsLeastSquaresSol (WithLp.toLp 2 b) x ∧
      ∀ y : EuclideanSpace ℝ (Fin n), A.IsLeastSquaresSol (WithLp.toLp 2 b) y → ‖x‖ ≤ ‖y‖) ↔
      x = WithLp.toLp 2 (svdLeastSquaresSol A b) := by
  have hpinv :
      (WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n)) =
        A.pinv.toEuclideanLin (WithLp.toLp 2 b) := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg (WithLp.toLp 2) (svdLeastSquaresSol_eq_pinv_mulVec A b)
  constructor
  · rintro ⟨hx_ls, hx_min⟩
    have hle : ‖x‖ ≤ ‖(WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n))‖ :=
      hx_min _ (isLeastSquaresSol_svdLeastSquaresSol A b)
    have hge : ‖(WithLp.toLp 2 (svdLeastSquaresSol A b) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖x‖ :=
      norm_svdLeastSquaresSol_le A b hx_ls
    have heq : x = A.pinv.toEuclideanLin (WithLp.toLp 2 b) :=
      (A.norm_eq_norm_pinv_iff_eq hx_ls).mp (by rw [← hpinv]; exact le_antisymm hle hge)
    exact heq.trans hpinv.symm
  · rintro rfl
    exact ⟨isLeastSquaresSol_svdLeastSquaresSol A b, fun _ hy ↦ norm_svdLeastSquaresSol_le A b hy⟩

/-- **Theorem 2.3.** The rank-deficient least-squares problem `min_{x ∈ S} ‖x‖₂`,
`S = {x : ‖Ax - b‖₂ = min}`, has a unique solution (equal to `svdLeastSquaresSol A b` and
`A.pinv *ᵥ b` by `isLeastSquaresSol_min_norm_iff_eq_svdLeastSquaresSol`). -/
theorem existsUnique_svdLeastSquaresSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) :
    ∃! x : EuclideanSpace ℝ (Fin n),
      A.IsLeastSquaresSol (WithLp.toLp 2 b) x ∧
        ∀ y : EuclideanSpace ℝ (Fin n), A.IsLeastSquaresSol (WithLp.toLp 2 b) y → ‖x‖ ≤ ‖y‖ :=
  ⟨WithLp.toLp 2 (svdLeastSquaresSol A b),
    ⟨isLeastSquaresSol_svdLeastSquaresSol A b, fun _ hy ↦ norm_svdLeastSquaresSol_le A b hy⟩,
    fun x hx ↦ (isLeastSquaresSol_min_norm_iff_eq_svdLeastSquaresSol A b x).mp hx⟩

/-- The filtered SVD expansion
`x_λ = ∑_{σᵢ > 0} (σᵢ² / (σᵢ² + λ)) (uᵢᵀ b / σᵢ) vᵢ`
of the standard-form Tikhonov regularized solution (Eq. (2.6)). -/
@[expose] noncomputable def svdTikhonovSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) : Fin n → ℝ :=
  let D := Matrix.canonicalThinSVD A
  ∑ i : Fin (min m n),
    if 0 < D.s i then
      ((D.s i ^ 2 / (D.s i ^ 2 + lam)) * (dotProduct (fun r ↦ D.U r i) b / D.s i)) •
        (fun c ↦ D.V c i)
    else 0

/-- Definitional expansion of `svdTikhonovSol`. -/
theorem svdTikhonovSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) :
    svdTikhonovSol A b lam =
      let D := Matrix.canonicalThinSVD A
      ∑ i : Fin (min m n),
        if 0 < D.s i then
          ((D.s i ^ 2 / (D.s i ^ 2 + lam)) * (dotProduct (fun r ↦ D.U r i) b / D.s i)) •
            (fun c ↦ D.V c i)
        else 0 := rfl

/-- Coordinate evaluation formula for `svdTikhonovSol`. -/
@[simp]
theorem svdTikhonovSol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) (c : Fin n) :
    svdTikhonovSol A b lam c =
      ∑ i : Fin (min m n),
        if 0 < (Matrix.canonicalThinSVD A).s i then
          (((Matrix.canonicalThinSVD A).s i ^ 2 /
              ((Matrix.canonicalThinSVD A).s i ^ 2 + lam)) *
            (dotProduct (fun r ↦ (Matrix.canonicalThinSVD A).U r i) b /
              (Matrix.canonicalThinSVD A).s i)) * (Matrix.canonicalThinSVD A).V c i
        else 0 := by
  simp only [svdTikhonovSol_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Truncated sum over `Fin A.rank` matching Eq. (2.6):
`x_λ = ∑_{i=1}^r (σᵢ² / (σᵢ² + λ)) (uᵢᵀ b / σᵢ) vᵢ`. -/
theorem svdTikhonovSol_eq_sum_range_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (lam : ℝ) :
    have : A.rank ≤ min m n :=
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    svdTikhonovSol A b lam =
      ∑ i : Fin A.rank,
        let idx : Fin (min m n) := Fin.castLE ‹A.rank ≤ min m n› i
        let D := Matrix.canonicalThinSVD A
        (((D.s idx ^ 2 / (D.s idx ^ 2 + lam)) *
          (dotProduct (fun r ↦ D.U r idx) b / D.s idx))) • (fun c ↦ D.V c idx) := by
  have hr : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  dsimp only
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  rw [svdTikhonovSol_def, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hr i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hthin.singularValues_pos_iff_lt_rank (Fin.castLE hr i)).mpr i.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hr h)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  have hjr : (j : ℕ) < A.rank :=
    (hthin.singularValues_pos_iff_lt_rank j).mp (Finset.mem_filter.mp hj).2
  exact ⟨⟨j, hjr⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Identification of `svdTikhonovSol A b lam` (`0 < lam`) with the Tikhonov regularized operator
`(A.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 b)` (Eq. (2.6)). -/
theorem toLp_svdTikhonovSol_eq_tikhonovMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    WithLp.toLp 2 (svdTikhonovSol A b lam) =
      (A.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 b) := by
  let D := Matrix.canonicalThinSVD A
  have hthin := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have hlin : (Aᵀ * A + algebraMap ℝ ℝ lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      svdTikhonovSol A b lam = Aᵀ *ᵥ b := by
    rw [svdTikhonovSol_def, Matrix.mulVec_sum, transpose_mulVec_eq_svd_sum A b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hpos
    · rw [Matrix.mulVec_smul, Matrix.add_mulVec, hthin.1.transpose_mul_self_mulVec_col_V i,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul, smul_smul]
      congr 1
      have hden : D.s i ^ 2 + lam ≠ 0 := by positivity
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      field_simp [hpos.ne', hden]
    · have hs0 : D.s i = 0 := le_antisymm (not_lt.mp hpos) (hthin.1.2.2.1 i)
      rw [hs0]
      simp
  have hunit : IsUnit (Aᵀ * A + algebraMap ℝ ℝ lam • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      A.isUnit_conjTranspose_mul_self_add_smul_one hlam
  have hdet : IsUnit (Aᵀ * A + algebraMap ℝ ℝ lam • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hvec : svdTikhonovSol A b lam = A.tikhonovMatrix lam *ᵥ b := by
    calc
      svdTikhonovSol A b lam
          = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ svdTikhonovSol A b lam := (Matrix.one_mulVec _).symm
      _ = ((Aᵀ * A + algebraMap ℝ ℝ lam • 1)⁻¹ * (Aᵀ * A + algebraMap ℝ ℝ lam • 1)) *ᵥ
            svdTikhonovSol A b lam := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (Aᵀ * A + algebraMap ℝ ℝ lam • 1)⁻¹ *ᵥ
            ((Aᵀ * A + algebraMap ℝ ℝ lam • 1) *ᵥ svdTikhonovSol A b lam) := by
            rw [Matrix.mulVec_mulVec]
      _ = A.tikhonovMatrix lam *ᵥ b := by
            rw [hlin, Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.mulVec_mulVec]
  ext c
  exact congrFun hvec c

/-- `svdTikhonovSol A b lam` (`0 < lam`) is a global minimizer of the standard-form Tikhonov
regularization objective `‖Ax - b‖₂² + λ ‖x‖₂²` (Eqs. (1.6) & (2.6)). -/
theorem isLeast_tikhonovObjective_svdTikhonovSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (A.tikhonovObjective (WithLp.toLp 2 b) lam))
      (A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 (svdTikhonovSol A b lam))) := by
  rw [toLp_svdTikhonovSol_eq_tikhonovMatrix A b hlam]
  exact A.isLeast_tikhonovObjective (WithLp.toLp 2 b) hlam

/-- Uniqueness of `svdTikhonovSol A b lam` (`0 < lam`) as the global minimizer of the
standard-form Tikhonov objective `‖Ax - b‖₂² + λ ‖x‖₂²` (Eqs. (1.6) & (2.6)). -/
theorem tikhonovObjective_eq_svdTikhonovSol_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    A.tikhonovObjective (WithLp.toLp 2 b) lam x =
      A.tikhonovObjective (WithLp.toLp 2 b) lam (WithLp.toLp 2 (svdTikhonovSol A b lam)) ↔
        x = WithLp.toLp 2 (svdTikhonovSol A b lam) := by
  rw [toLp_svdTikhonovSol_eq_tikhonovMatrix A b hlam]
  exact A.tikhonovObjective_eq_iff (WithLp.toLp 2 b) hlam x

end LeastSquaresAndTikhonov

end Papers.arxiv_2312_10403
