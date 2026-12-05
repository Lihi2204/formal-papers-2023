module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Rimerman, Nate Strawn, "Numerical
   Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing", arXiv:2304.13239,
   https://arxiv.org/abs/2304.13239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Spectral.JacobiOperator.DiscreteEigenbasis

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Data Matrix SVD, Zigzag Bijection, and Diagonal Operators on `ℓ²(ℤ)`

This module develops the Section 1.4 carriers and foundational lemmas for Rimerman and Strawn,
*Numerical Approximation of Andrews Plots with Optimal Spatial-Spectral Smoothing*
(`arXiv:2304.13239`, `numericalAndrews.tex`), using standard Lean axioms:

1. **Data matrix and padded SVD (`dataMatrix`, `leftSingularVec`, `leftSingularBasis`,
   `sigmaPad`)**: data matrices `X ∈ ℝ^{d × n}`, left singular bases of `ℝ^d`, zero-padded
   singular values `σ_0 ≥ ⋯ ≥ σ_{d-1}`, the Gram identity `sum_inner_leftSingularVec_mul`, and
   `mem_domain_leftSingularVec_of_sigmaPad_pos`.
2. **Zigzag Hilbert equivalence (`intEquivNat`, `lpZEquivNat`, `lpZBasis`, `lpZBasisZigzag`)**:
   the zigzag bijection `ℤ ≃ ℕ`, unitary equivalence `ℓ²(ℤ; ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ; ℂ)`, standard
   orthonormal Hilbert basis `(e_k)_{k ∈ ℤ}` of `ℓ²(ℤ; ℂ)`, and its zigzag reindexing.
3. **Unbounded diagonal operators (`diagLpZOp`)**: self-adjointness (`isSelfAdjoint_diagLpZOp`),
   compact resolvent (`hasCompactResolvent_diagLpZOp_of_tendsto`), and ordered discrete eigenbasis
   (`isOrderedEigenbasis_diagLpZOp_zigzag`) for diagonal operators on `ℓ²(ℤ; ℂ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped Matrix ENNReal InnerProductSpace LinearPMap Real

namespace Papers.arxiv_2304_13239

/-! ### 1. §1.4 Carriers: Data Matrix, Padded SVD, and Zigzag Diagonal Operators -/

section Carriers

/-- The `d × n` real data matrix whose `i`-th column is the data point `x i ∈ ℝ^d`. -/
def dataMatrix {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun r i ↦ x i r

/-- Definitional expansion of `dataMatrix`. -/
theorem dataMatrix_def {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    dataMatrix x = Matrix.of fun r i ↦ x i r := by unfold dataMatrix; rfl

@[simp]
theorem dataMatrix_apply {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin d)
    (i : Fin n) : dataMatrix x r i = x i r := by unfold dataMatrix; rfl

/-- The `j`-th canonical left singular vector of `X : Matrix (Fin d) (Fin n) ℝ` in `ℝ^d`. -/
def leftSingularVec {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ (Matrix.canonicalFullSVD X).U r j

/-- Definitional expansion of `leftSingularVec`. -/
theorem leftSingularVec_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    leftSingularVec X j = WithLp.toLp 2 fun r ↦ (Matrix.canonicalFullSVD X).U r j := by
  unfold leftSingularVec; rfl

@[simp]
theorem leftSingularVec_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j r : Fin d) :
    leftSingularVec X j r = (Matrix.canonicalFullSVD X).U r j := by unfold leftSingularVec; rfl

/-- The canonical left singular vectors form an orthonormal family in
`EuclideanSpace ℝ (Fin d)`. -/
theorem orthonormal_leftSingularVec {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Orthonormal ℝ (leftSingularVec X) := by
  rw [orthonormal_iff_ite]
  intro j l
  have hU := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp
    (Matrix.isFullSVD_canonicalFullSVD X).1
  have hentry := congrFun (congrFun hU j) l
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, mul_comm, leftSingularVec_apply] using hentry

/-- The canonical orthonormal basis of left singular vectors of
`X : Matrix (Fin d) (Fin n) ℝ`. -/
def leftSingularBasis {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (orthonormal_leftSingularVec X) (by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hU := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp
      (Matrix.isFullSVD_canonicalFullSVD X).1
    have hUTy : (Matrix.canonicalFullSVD X).Uᵀ *ᵥ y.ofLp = 0 := by
      ext j
      have h0 := (Submodule.mem_orthogonal' _ y).mp hy (leftSingularVec X j)
        (Submodule.subset_span ⟨j, rfl⟩)
      have h0' : ⟪leftSingularVec X j, y⟫_ℝ = 0 := by rw [← real_inner_comm]; exact h0
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, leftSingularVec_apply, mul_comm] using h0'
    have hy0 : y.ofLp = 0 := by
      rw [← Matrix.one_mulVec y.ofLp, ← hU, ← Matrix.mulVec_mulVec, hUTy, Matrix.mulVec_zero]
    ext r; exact congrFun hy0 r)

@[simp]
theorem leftSingularBasis_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    leftSingularBasis X j = leftSingularVec X j := by unfold leftSingularBasis; simp

/-- The `j`-th singular value of `X : Matrix (Fin d) (Fin n) ℝ`, zero-padded for
`min d n ≤ j`. -/
def sigmaPad {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) : ℝ :=
  if h : j.1 < min d n then (Matrix.canonicalFullSVD X).s ⟨j.1, h⟩ else 0

/-- Definitional expansion of `sigmaPad`. -/
theorem sigmaPad_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    sigmaPad X j =
      if h : j.1 < min d n then (Matrix.canonicalFullSVD X).s ⟨j.1, h⟩ else 0 := by
  unfold sigmaPad; rfl

theorem sigmaPad_apply_lt {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) {j : Fin d}
    (h : j.1 < min d n) : sigmaPad X j = (Matrix.canonicalFullSVD X).s ⟨j.1, h⟩ := by
  rw [sigmaPad_def]; exact dite_eq_left h

theorem sigmaPad_apply_ge {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) {j : Fin d}
    (h : min d n ≤ j.1) : sigmaPad X j = 0 := by
  rw [sigmaPad_def]; exact dite_eq_right (Nat.not_lt.mpr h)

theorem sigmaPad_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    0 ≤ sigmaPad X j := by
  by_cases h : j.1 < min d n
  · rw [sigmaPad_apply_lt X h]
    exact (Matrix.isFullSVD_canonicalFullSVD X).2.2.1 _
  · rw [sigmaPad_apply_ge X (Nat.not_lt.mp h)]

theorem sigmaPad_antitone {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    Antitone (sigmaPad X) := by
  intro i j hij
  by_cases hj : j.1 < min d n
  · have hi : i.1 < min d n := lt_of_le_of_lt hij hj
    rw [sigmaPad_apply_lt X hi, sigmaPad_apply_lt X hj]
    exact (Matrix.isFullSVD_canonicalFullSVD X).2.2.2.1 hij
  · rw [sigmaPad_apply_ge X (Nat.not_lt.mp hj)]
    exact sigmaPad_nonneg X i

theorem sigmaPad_pos_iff_lt_rank {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    0 < sigmaPad X j ↔ (j : ℕ) < X.rank := by
  by_cases hj : j.1 < min d n
  · rw [sigmaPad_apply_lt X hj]
    exact (Matrix.isFullSVD_canonicalFullSVD X).toOrderedThinSVD.singularValues_pos_iff_lt_rank
      ⟨j.1, hj⟩
  · have hle : X.rank ≤ min d n := le_min
      (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
    rw [sigmaPad_apply_ge X (Nat.not_lt.mp hj)]
    constructor
    · intro h; exact absurd h (lt_irrefl 0)
    · intro h; exact absurd (lt_of_lt_of_le h hle) hj

/-- Gram identity `Uᵀ (X Xᵀ) U = diag(σ_0², …, σ_{d-1}²)` in vector-inner-product form, valid
for both `d ≤ n` and `n < d`. -/
theorem sum_inner_leftSingularVec_mul {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (j l : Fin d) :
    ∑ i : Fin n, ⟪leftSingularVec (dataMatrix x) j, x i⟫_ℝ *
        ⟪leftSingularVec (dataMatrix x) l, x i⟫_ℝ =
      if j = l then sigmaPad (dataMatrix x) j ^ 2 else 0 := by
  set X := dataMatrix x
  set D := Matrix.canonicalFullSVD X
  have hD := Matrix.isFullSVD_canonicalFullSVD X
  have hUgram : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hD.1
  have hVgram : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hsigma :
      D.sigmaMatrix * D.sigmaMatrixᵀ =
        Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      by_cases ha : a.1 < min d n
      · have han : a.1 < n := lt_of_lt_of_le ha (min_le_right d n)
        rw [Finset.sum_eq_single ⟨a.1, han⟩]
        · rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
            dite_eq_left rfl, sigmaPad_apply_lt X ha, sq]
        · intro k _ hk
          have hne : a.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
          rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hne, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [sigmaPad_apply_ge X (Nat.not_lt.mp ha), zero_pow (by norm_num)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : a.1 ≠ k.1 := fun h ↦ ha (Nat.lt_min.2 ⟨a.2, h ▸ k.2⟩)
        rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hne, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : a.1 = k.1
      · have h2 : b.1 ≠ k.1 := fun h ↦ hab (Fin.ext (h1.trans h.symm))
        rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply D b k,
          dite_eq_right h2, mul_zero]
      · rw [Matrix.FullSVD.sigmaMatrix_apply D a k, dite_eq_right h1, zero_mul]
  have hXXt : X * Xᵀ = D.U * Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) * D.Uᵀ := by
    conv_lhs =>
      rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    calc
      D.U * D.sigmaMatrix * D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
          = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ) * D.Uᵀ := by
            rw [hVgram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) * D.Uᵀ := by
            rw [hsigma]
  have hdiag :
      D.Uᵀ * (X * Xᵀ) * D.U = Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) := by
    calc
      D.Uᵀ * (X * Xᵀ) * D.U
          = (D.Uᵀ * D.U) * Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) *
              (D.Uᵀ * D.U) := by
            rw [hXXt]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a : Fin d ↦ sigmaPad X a ^ 2) := by
            rw [hUgram, Matrix.one_mul, Matrix.mul_one]
  have hentry := congrFun (congrFun hdiag j) l
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply] at hentry
  have hsum :
      (∑ r : Fin d, D.Uᵀ j r * (X * Xᵀ * D.U) r l) =
        ∑ i : Fin n, ⟪leftSingularVec X j, x i⟫_ℝ * ⟪leftSingularVec X l, x i⟫_ℝ := by
    have hinner : ∀ p (i : Fin n),
        ⟪leftSingularVec X p, x i⟫_ℝ = ∑ r : Fin d, D.U r p * X r i := fun p i ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, leftSingularVec_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm]; rfl
    simp_rw [hinner]
    calc
      ∑ r : Fin d, D.Uᵀ j r * (X * Xᵀ * D.U) r l
          = ∑ r : Fin d, ∑ i : Fin n, ∑ s : Fin d,
              D.U r j * X r i * (D.U s l * X s i) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.transpose_apply, Matrix.mul_apply]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            ring
      _ = ∑ i : Fin n, ∑ r : Fin d, ∑ s : Fin d,
              D.U r j * X r i * (D.U s l * X s i) := Finset.sum_comm
      _ = ∑ i : Fin n, (∑ r : Fin d, D.U r j * X r i) *
              (∑ s : Fin d, D.U s l * X s i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
  rw [hsum] at hentry
  simpa only [eq_comm] using hentry

/-- If every `Φ (x i)` lies in `A.domain` and `0 < sigmaPad (dataMatrix x) j`, then
`Φ (leftSingularVec (dataMatrix x) j)` lies in `A.domain`. -/
theorem mem_domain_leftSingularVec_of_sigmaPad_pos {d n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →ₗ.[ℂ] H) (Φ : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hdom : ∀ i : Fin n, Φ (x i) ∈ A.domain)
    {j : Fin d} (hpos : 0 < sigmaPad (dataMatrix x) j) :
    Φ (leftSingularVec (dataMatrix x) j) ∈ A.domain := by
  set X := dataMatrix x
  set D := Matrix.canonicalFullSVD X
  have hj : j.1 < min d n := by
    by_contra! hge
    rw [sigmaPad_apply_ge X hge] at hpos
    exact lt_irrefl 0 hpos
  let j' : Fin (min d n) := ⟨j.1, hj⟩
  have hthin := (Matrix.isFullSVD_canonicalFullSVD X).toOrderedThinSVD.1
  have hmul := hthin.mulVec_col_V j'
  have hσ : D.toThin.s j' = sigmaPad X j := (sigmaPad_apply_lt X hj).symm
  have hvec :
      leftSingularVec X j =
        ∑ i : Fin n, ((sigmaPad X j)⁻¹ * D.toThin.V i j') • x i := by
    ext r
    have hr := congrFun hmul r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.FullSVD.toThin_U, Matrix.submatrix_apply, id_eq] at hr
    have hcast : Fin.castLE (min_le_left d n) j' = j := Fin.ext rfl
    rw [hcast, ← leftSingularVec_apply X j r] at hr
    have hsum_r :
        (∑ i : Fin n, ((sigmaPad X j)⁻¹ * D.toThin.V i j') • x i) r =
          (sigmaPad X j)⁻¹ * ∑ i : Fin n, X r i * D.toThin.V i j' := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [X, dataMatrix_apply]; ring
    rw [hsum_r, hr, show X.canonicalFullSVD.toThin.s j' = sigmaPad X j from hσ,
      inv_mul_cancel_left₀ hpos.ne']
  rw [hvec, map_sum]
  refine Submodule.sum_mem A.domain fun i _ ↦ ?_
  rw [Φ.map_smul, ← Complex.coe_smul]
  exact A.domain.smul_mem _ (hdom i)

/-- Zigzag bijection `ℤ ≃ ℕ`: `0 ↦ 0`, `k + 1 ↦ 2k + 1`, `-(k + 1) ↦ 2k + 2`. -/
def intEquivNat : ℤ ≃ ℕ where
  toFun
    | Int.ofNat 0 => 0
    | Int.ofNat (k + 1) => 2 * k + 1
    | Int.negSucc k => 2 * k + 2
  invFun
    | 0 => 0
    | m + 1 => if m % 2 = 0 then ((m / 2 + 1 : ℕ) : ℤ) else Int.negSucc (m / 2)
  left_inv z := by
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k =>
        change (if (2 * k) % 2 = 0 then (((2 * k) / 2 + 1 : ℕ) : ℤ) else _) = _
        have hm : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Nat.mul_div_right k two_pos]
        rfl
    | negSucc k =>
      change (if (2 * k + 1) % 2 = 0 then _ else Int.negSucc ((2 * k + 1) / 2)) = _
      have hm : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), show (2 * k + 1) / 2 = k by omega]
  right_inv m := by
    cases m with
    | zero => rfl
    | succ m =>
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        have hq : 2 * (m / 2) + 1 = m + 1 := by omega
        exact hq
      · simp only [hm, ↓reduceIte]
        have hq : 2 * (m / 2) + 2 = m + 1 := by omega
        exact hq

@[simp]
theorem intEquivNat_zero : intEquivNat 0 = 0 := by unfold intEquivNat; rfl

theorem intEquivNat_natSucc (k : ℕ) : intEquivNat ((k + 1 : ℕ) : ℤ) = 2 * k + 1 := by
  unfold intEquivNat; rfl

@[simp]
theorem intEquivNat_add_one (k : ℕ) : intEquivNat ((k : ℤ) + 1) = 2 * k + 1 := by
  have h : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h]; exact intEquivNat_natSucc k

theorem intEquivNat_negSucc (k : ℕ) : intEquivNat (-((k + 1 : ℕ) : ℤ)) = 2 * k + 2 := by
  have h : -((k + 1 : ℕ) : ℤ) = Int.negSucc k := rfl
  rw [h]; unfold intEquivNat; rfl

@[simp]
theorem intEquivNat_neg_one_add_neg (k : ℕ) : intEquivNat (-1 + -(k : ℤ)) = 2 * k + 2 := by
  have h : -1 + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h]; exact intEquivNat_negSucc k

@[simp]
theorem intEquivNat_symm_zero : intEquivNat.symm 0 = 0 := by unfold intEquivNat; rfl

@[simp]
theorem intEquivNat_symm_odd (k : ℕ) : intEquivNat.symm (2 * k + 1) = (k + 1 : ℕ) :=
  intEquivNat.symm_apply_eq.mpr (intEquivNat_natSucc k).symm

@[simp]
theorem intEquivNat_symm_even (k : ℕ) : intEquivNat.symm (2 * k + 2) = -((k + 1 : ℕ) : ℤ) :=
  intEquivNat.symm_apply_eq.mpr (intEquivNat_negSucc k).symm

theorem natAbs_intEquivNat_symm (m : ℕ) : (intEquivNat.symm m).natAbs = (m + 1) / 2 := by
  cases m with
  | zero => simp
  | succ m =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 1 = 2 * k + 1 by omega, intEquivNat_symm_odd]
      omega
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, intEquivNat_symm_even]
      omega

/-- Unitary equivalence `ℓ²(ℤ; ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ; ℂ)` induced by `intEquivNat`. -/
def lpZEquivNat : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun ψ :=
    ⟨fun m ↦ ψ (intEquivNat.symm m), by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num)]
      have hψ := (memℓp_gen_iff (by norm_num)).mp ψ.2
      exact (intEquivNat.symm.summable_iff).mpr hψ⟩
  map_add' ψ₁ ψ₂ := by ext m; rfl
  map_smul' c ψ := by ext m; rfl
  invFun φ :=
    ⟨fun k ↦ φ (intEquivNat k), by
      change Memℓp _ 2
      rw [memℓp_gen_iff (by norm_num)]
      have hφ := (memℓp_gen_iff (by norm_num)).mp φ.2
      exact (intEquivNat.summable_iff).mpr hφ⟩
  left_inv ψ := by ext k; simp
  right_inv φ := by ext m; simp
  norm_map' ψ := by
    have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hp' : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact intEquivNat.symm.tsum_eq fun k ↦ ‖ψ k‖ ^ (2 : ℝ≥0∞).toReal

@[simp]
theorem lpZEquivNat_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℕ) :
    lpZEquivNat ψ m = ψ (intEquivNat.symm m) := by unfold lpZEquivNat; rfl

@[simp]
theorem lpZEquivNat_symm_apply (φ : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℤ) :
    lpZEquivNat.symm φ k = φ (intEquivNat k) := by unfold lpZEquivNat; rfl

/-- Standard orthonormal Hilbert basis `(e_k)_{k ∈ ℤ}` of `ℓ²(ℤ; ℂ)`. -/
def lpZBasis : HilbertBasis ℤ ℂ (lp (fun _ : ℤ ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k : ℤ ↦ lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [lp.inner_single_left i (1 : ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 i (1 : ℂ)),
          lp.single_apply]
        simp
      · rw [lp.inner_single_left i (1 : ℂ) (lp.single (E := fun _ : ℤ ↦ ℂ) 2 j (1 : ℂ)),
          lp.single_apply]
        simp [hij])
    (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      ext k
      have h0 := (Submodule.mem_orthogonal' _ x).mp hx
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ)) (Submodule.subset_span ⟨k, rfl⟩)
      have h1 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ), x⟫_ℂ = 0 := by
        rw [← inner_conj_symm, h0]; simp
      rw [lp.inner_single_left] at h1
      simpa using h1)

@[simp]
theorem lpZBasis_apply (k : ℤ) :
    lpZBasis k = lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (1 : ℂ) := by
  unfold lpZBasis; exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k

/-- Zigzag reindexing of `lpZBasis` as a `ℕ`-indexed Hilbert basis of `ℓ²(ℤ; ℂ)`. -/
def lpZBasisZigzag : HilbertBasis ℕ ℂ (lp (fun _ : ℤ ↦ ℂ) 2) := HilbertBasis.ofRepr lpZEquivNat

/-- Definitional expansion of `lpZBasisZigzag`. -/
theorem lpZBasisZigzag_def : lpZBasisZigzag = HilbertBasis.ofRepr lpZEquivNat := by
  unfold lpZBasisZigzag; rfl

@[simp]
theorem lpZBasisZigzag_repr (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (m : ℕ) :
    lpZBasisZigzag.repr ψ m = ψ (intEquivNat.symm m) := by
  unfold lpZBasisZigzag; exact lpZEquivNat_apply ψ m

@[simp]
theorem lpZBasisZigzag_apply (m : ℕ) :
    lpZBasisZigzag m = lpZBasis (intEquivNat.symm m) := by
  ext k
  have hm : lpZBasisZigzag m = lpZBasisZigzag.repr.symm (lp.single 2 m (1 : ℂ)) :=
    (lpZBasisZigzag.repr_symm_single m).symm
  have hrep : lpZBasisZigzag.repr.symm = lpZEquivNat.symm := by unfold lpZBasisZigzag; rfl
  rw [hm, hrep, lpZEquivNat_symm_apply, lpZBasis_apply, lp.single_apply, lp.single_apply]
  by_cases h : intEquivNat k = m
  · have h' : k = intEquivNat.symm m := intEquivNat.eq_symm_apply.mpr h
    simp [h']
  · have h' : k ≠ intEquivNat.symm m := fun hk ↦ h (intEquivNat.eq_symm_apply.mp hk)
    simp [h, h']

/-- The unbounded diagonal multiplication operator `(D_ν ψ)_k = ν_k ψ_k` on `ℓ²(ℤ; ℂ)`. -/
def diagLpZOp (ν : ℤ → ℝ) : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  domain :=
    { carrier := {ψ : lp (fun _ : ℤ ↦ ℂ) 2 | Memℓp (fun k : ℤ ↦ (ν k : ℂ) * ψ k) 2}
      zero_mem' := by
        have h0 : (fun k : ℤ ↦ (ν k : ℂ) * (0 : lp (fun _ : ℤ ↦ ℂ) 2) k) = 0 := by ext; simp
        change Memℓp _ 2; rw [h0]; exact (0 : lp (fun _ : ℤ ↦ ℂ) 2).2
      add_mem' := fun {f g} hf hg ↦ by
        have h : (fun k : ℤ ↦ (ν k : ℂ) * (f + g) k) =
            (fun k : ℤ ↦ (ν k : ℂ) * f k) + (fun k : ℤ ↦ (ν k : ℂ) * g k) := by
          ext k; change (ν k : ℂ) * (f k + g k) = (ν k : ℂ) * f k + (ν k : ℂ) * g k; ring
        change Memℓp _ 2; rw [h]; exact hf.add hg
      smul_mem' := fun c {f} hf ↦ by
        have h : (fun k : ℤ ↦ (ν k : ℂ) * (c • f) k) =
            c • (fun k : ℤ ↦ (ν k : ℂ) * f k) := by
          ext k; change (ν k : ℂ) * (c * f k) = c * ((ν k : ℂ) * f k); ring
        change Memℓp _ 2; rw [h]; exact hf.const_smul c }
  toFun :=
    { toFun := fun ψ ↦ ⟨fun k : ℤ ↦ (ν k : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k, ψ.2⟩
      map_add' := fun f g ↦ lp.ext (funext fun k ↦ by
        change (ν k : ℂ) * ((f : lp (fun _ : ℤ ↦ ℂ) 2) k + (g : lp (fun _ : ℤ ↦ ℂ) 2) k) =
          (ν k : ℂ) * (f : lp (fun _ : ℤ ↦ ℂ) 2) k + (ν k : ℂ) * (g : lp (fun _ : ℤ ↦ ℂ) 2) k
        ring)
      map_smul' := fun c f ↦ lp.ext (funext fun k ↦ by
        change (ν k : ℂ) * (c * (f : lp (fun _ : ℤ ↦ ℂ) 2) k) =
          c * ((ν k : ℂ) * (f : lp (fun _ : ℤ ↦ ℂ) 2) k)
        ring) }

@[simp]
theorem mem_diagLpZOp_domain {ν : ℤ → ℝ} {ψ : lp (fun _ : ℤ ↦ ℂ) 2} :
    ψ ∈ (diagLpZOp ν).domain ↔ Memℓp (fun k : ℤ ↦ (ν k : ℂ) * ψ k) 2 := by
  unfold diagLpZOp; exact Iff.rfl

@[simp]
theorem diagLpZOp_apply (ν : ℤ → ℝ) (ψ : (diagLpZOp ν).domain) (k : ℤ) :
    diagLpZOp ν ψ k = (ν k : ℂ) * (ψ : lp (fun _ : ℤ ↦ ℂ) 2) k := by unfold diagLpZOp; rfl

theorem isFormalAdjoint_diagLpZOp (ν : ℤ → ℝ) :
    (diagLpZOp ν).IsFormalAdjoint (diagLpZOp ν) := by
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [diagLpZOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma memℓp_of_norm_le_sum {a b : lp (fun _ : ℤ ↦ ℂ) 2} {f : ℤ → ℂ}
    (hf : ∀ k : ℤ, ‖f k‖ ≤ ‖a k‖ + ‖b k‖) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have ha := (memℓp_gen_iff (by norm_num)).mp a.2
  have hb := (memℓp_gen_iff (by norm_num)).mp b.2
  have hsum : Summable (fun k : ℤ ↦ (2 : ℝ) * (‖a k‖ ^ 2 + ‖b k‖ ^ 2)) :=
    ((ha.add hb).mul_left 2).congr fun k ↦ by simp [ENNReal.toReal_ofNat]
  refine hsum.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hk := hf k
  have hk_sq : ‖f k‖ ^ 2 ≤ (‖a k‖ + ‖b k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hk 2
  have h2 : (‖a k‖ + ‖b k‖) ^ 2 ≤ 2 * (‖a k‖ ^ 2 + ‖b k‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]
  simpa [ENNReal.toReal_ofNat] using hk_sq.trans h2

theorem isSelfAdjoint_diagLpZOp (ν : ℤ → ℝ) : IsSelfAdjoint (diagLpZOp ν) := by
  refine (isFormalAdjoint_diagLpZOp ν).isSelfAdjoint_of_surjective_pairShift one_ne_zero ?_
  rintro ⟨a, b⟩
  let xfun : ℤ → ℂ := fun k ↦ (a k + (ν k : ℂ) * b k) / (1 + (ν k : ℂ) ^ 2)
  let yfun : ℤ → ℂ := fun k ↦ (b k - (ν k : ℂ) * a k) / (1 + (ν k : ℂ) ^ 2)
  have hden_pos : ∀ k : ℤ, (0 : ℝ) < 1 + ν k ^ 2 := fun k ↦ by positivity
  have hden_norm : ∀ k : ℤ, ‖(1 : ℂ) + (ν k : ℂ) ^ 2‖ = 1 + ν k ^ 2 := fun k ↦ by
    have hc : (1 : ℂ) + (ν k : ℂ) ^ 2 = ((1 + ν k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (hden_pos k).le]
  have hdiv_le : ∀ k : ℤ, 1 / (1 + ν k ^ 2) ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [sq_nonneg (ν k)]) (hden_pos k).le
  have hmul_le : ∀ k : ℤ, |ν k| / (1 + ν k ^ 2) ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by nlinarith [sq_nonneg (|ν k| - 1), sq_abs (ν k)]) (hden_pos k).le
  have hsq_le : ∀ k : ℤ, ν k ^ 2 / (1 + ν k ^ 2) ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith) (hden_pos k).le
  have hx_mem : Memℓp xfun 2 := memℓp_of_norm_le_sum fun k ↦ by
    rw [norm_div, hden_norm]
    calc ‖a k + (ν k : ℂ) * b k‖ / (1 + ν k ^ 2)
        ≤ (‖a k‖ + |ν k| * ‖b k‖) / (1 + ν k ^ 2) := by
          gcongr
          exact (norm_add_le _ _).trans (by simp)
      _ = (1 / (1 + ν k ^ 2)) * ‖a k‖ + (|ν k| / (1 + ν k ^ 2)) * ‖b k‖ := by ring
      _ ≤ 1 * ‖a k‖ + 1 * ‖b k‖ := by gcongr; exacts [hdiv_le k, hmul_le k]
      _ = ‖a k‖ + ‖b k‖ := by ring
  have hy_mem : Memℓp yfun 2 := memℓp_of_norm_le_sum fun k ↦ by
    rw [norm_div, hden_norm]
    calc ‖b k - (ν k : ℂ) * a k‖ / (1 + ν k ^ 2)
        ≤ (‖b k‖ + |ν k| * ‖a k‖) / (1 + ν k ^ 2) := by
          gcongr
          exact (norm_sub_le _ _).trans (by simp)
      _ = (|ν k| / (1 + ν k ^ 2)) * ‖a k‖ + (1 / (1 + ν k ^ 2)) * ‖b k‖ := by ring
      _ ≤ 1 * ‖a k‖ + 1 * ‖b k‖ := by gcongr; exacts [hmul_le k, hdiv_le k]
      _ = ‖a k‖ + ‖b k‖ := by ring
  let x : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨xfun, hx_mem⟩
  let y : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨yfun, hy_mem⟩
  have hx_dom : x ∈ (diagLpZOp ν).domain := memℓp_of_norm_le_sum fun k ↦ by
    change ‖(ν k : ℂ) * xfun k‖ ≤ ‖a k‖ + ‖b k‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, hden_norm]
    calc |ν k| * (‖a k + (ν k : ℂ) * b k‖ / (1 + ν k ^ 2))
        ≤ |ν k| * ((‖a k‖ + |ν k| * ‖b k‖) / (1 + ν k ^ 2)) := by
          gcongr
          exact (norm_add_le _ _).trans (by simp)
      _ = (|ν k| / (1 + ν k ^ 2)) * ‖a k‖ + (ν k ^ 2 / (1 + ν k ^ 2)) * ‖b k‖ := by
          rw [← sq_abs (ν k)]; ring
      _ ≤ 1 * ‖a k‖ + 1 * ‖b k‖ := by gcongr; exacts [hmul_le k, hsq_le k]
      _ = ‖a k‖ + ‖b k‖ := by ring
  have hy_dom : y ∈ (diagLpZOp ν).domain := memℓp_of_norm_le_sum fun k ↦ by
    change ‖(ν k : ℂ) * yfun k‖ ≤ ‖a k‖ + ‖b k‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, hden_norm]
    calc |ν k| * (‖b k - (ν k : ℂ) * a k‖ / (1 + ν k ^ 2))
        ≤ |ν k| * ((‖b k‖ + |ν k| * ‖a k‖) / (1 + ν k ^ 2)) := by
          gcongr
          exact (norm_sub_le _ _).trans (by simp)
      _ = (ν k ^ 2 / (1 + ν k ^ 2)) * ‖a k‖ + (|ν k| / (1 + ν k ^ 2)) * ‖b k‖ := by
          rw [← sq_abs (ν k)]; ring
      _ ≤ 1 * ‖a k‖ + 1 * ‖b k‖ := by gcongr; exacts [hsq_le k, hmul_le k]
      _ = ‖a k‖ + ‖b k‖ := by ring
  refine ⟨(⟨x, hx_dom⟩, ⟨y, hy_dom⟩), Prod.ext (lp.ext (funext fun k ↦ ?_))
    (lp.ext (funext fun k ↦ ?_))⟩
  · have hden_ne : (1 : ℂ) + (ν k : ℂ) ^ 2 ≠ 0 := by
      have hc : (1 : ℂ) + (ν k : ℂ) ^ 2 = ((1 + ν k ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc]
      exact Complex.ofReal_ne_zero.mpr (hden_pos k).ne'
    simp only [LinearPMap.pairShift_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, diagLpZOp_apply]
    dsimp only [x, y, xfun, yfun]
    field_simp [hden_ne]; push_cast; ring
  · have hden_ne : (1 : ℂ) + (ν k : ℂ) ^ 2 ≠ 0 := by
      have hc : (1 : ℂ) + (ν k : ℂ) ^ 2 = ((1 + ν k ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hc]
      exact Complex.ofReal_ne_zero.mpr (hden_pos k).ne'
    simp only [LinearPMap.pairShift_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, diagLpZOp_apply]
    dsimp only [x, y, xfun, yfun]
    field_simp [hden_ne]; push_cast; ring

private lemma norm_I_sub_ofReal_ge_one (r : ℝ) : 1 ≤ ‖Complex.I - (r : ℂ)‖ := by
  have hsq : 1 ≤ ‖Complex.I - (r : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub, Complex.sub_im,
      Complex.I_im, Complex.ofReal_im, sub_zero]
    nlinarith [sq_nonneg r]
  nlinarith [norm_nonneg (Complex.I - (r : ℂ))]

theorem hasCompactResolvent_diagLpZOp_of_tendsto {ν : ℤ → ℝ}
    (htend : Tendsto (ν ∘ intEquivNat.symm) atTop atTop) :
    (diagLpZOp ν).HasCompactResolvent := by
  let RLM : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    { toFun ψ :=
        ⟨fun k ↦ (Complex.I - (ν k : ℂ))⁻¹ * ψ k, by
          change Memℓp _ 2
          rw [memℓp_gen_iff (by norm_num)]
          have hψ := (memℓp_gen_iff (by norm_num)).mp ψ.2
          refine hψ.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
          have hinv : ‖(Complex.I - (ν k : ℂ))⁻¹‖ ≤ 1 := by
            rw [norm_inv]
            exact inv_le_one_of_one_le₀ (norm_I_sub_ofReal_ge_one (ν k))
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_of_le_one_left (norm_nonneg _) hinv)) 2⟩
      map_add' f g := by ext k; simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' c f := by
        ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let R : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    RLM.mkContinuous 1 fun ψ ↦ by
      rw [one_mul]
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ ?_
      · have hinv : ‖(Complex.I - (ν k : ℂ))⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (norm_I_sub_ofReal_ge_one (ν k))
        simpa [RLM, ENNReal.toReal_ofNat, norm_mul] using
          pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hinv) 2
      · exact (memℓp_gen_iff (by norm_num)).mp (RLM ψ).2
      · exact (memℓp_gen_iff (by norm_num)).mp ψ.2
  have hresAt : (diagLpZOp ν).IsResolventAt Complex.I R := by
    have hmem : ∀ ψ : lp (fun _ : ℤ ↦ ℂ) 2, R ψ ∈ (diagLpZOp ν).domain := fun ψ ↦ by
      rw [mem_diagLpZOp_domain]
      rw [memℓp_gen_iff (by norm_num)]
      have hψ := (memℓp_gen_iff (by norm_num)).mp ψ.2
      refine hψ.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have hmul : ‖(ν k : ℂ) * (Complex.I - (ν k : ℂ))⁻¹‖ ≤ 1 := by
        rw [norm_mul, norm_inv, ← div_eq_mul_inv]
        refine div_le_one_of_le₀ ?_ (by positivity)
        have hsq : ‖(ν k : ℂ)‖ ^ 2 ≤ ‖Complex.I - (ν k : ℂ)‖ ^ 2 := by
          rw [Complex.norm_real, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.I_re, Complex.ofReal_re, zero_sub, Complex.sub_im,
            Complex.I_im, Complex.ofReal_im, sub_zero, Real.norm_eq_abs, sq_abs]
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      change ‖(ν k : ℂ) * ((Complex.I - (ν k : ℂ))⁻¹ * ψ k)‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      rw [← mul_assoc]
      simpa [ENNReal.toReal_ofNat, norm_mul] using
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hmul) 2
    refine ⟨hmem, fun y ↦ lp.ext (funext fun k ↦ ?_), fun x ↦ lp.ext (funext fun k ↦ ?_)⟩
    · have hne : Complex.I - (ν k : ℂ) ≠ 0 := fun h ↦ by
        have h1 := norm_I_sub_ofReal_ge_one (ν k); rw [h, norm_zero] at h1; linarith
      change Complex.I * ((Complex.I - (ν k : ℂ))⁻¹ * y k) -
        (ν k : ℂ) * ((Complex.I - (ν k : ℂ))⁻¹ * y k) = y k
      calc _ = ((Complex.I - (ν k : ℂ)) * (Complex.I - (ν k : ℂ))⁻¹) * y k := by ring
        _ = y k := by rw [mul_inv_cancel₀ hne, one_mul]
    · have hne : Complex.I - (ν k : ℂ) ≠ 0 := fun h ↦ by
        have h1 := norm_I_sub_ofReal_ge_one (ν k); rw [h, norm_zero] at h1; linarith
      change (Complex.I - (ν k : ℂ))⁻¹ * (Complex.I * (x : lp (fun _ : ℤ ↦ ℂ) 2) k -
        (ν k : ℂ) * (x : lp (fun _ : ℤ ↦ ℂ) 2) k) = (x : lp (fun _ : ℤ ↦ ℂ) 2) k
      calc _ = ((Complex.I - (ν k : ℂ))⁻¹ * (Complex.I - (ν k : ℂ))) *
            (x : lp (fun _ : ℤ ↦ ℂ) 2) k := by ring
        _ = (x : lp (fun _ : ℤ ↦ ℂ) 2) k := by rw [inv_mul_cancel₀ hne, one_mul]
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    hresAt.mem_resolventSet ?_
  rw [LinearPMap.resolvent_eq_of_isResolventAt hresAt]
  let term : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := fun m ↦
    let k := intEquivNat.symm m
    let proj : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k
    ((Complex.I - (ν k : ℂ))⁻¹ • (ContinuousLinearMap.toSpanSingleton ℂ (lpZBasis k))).comp proj
  let Rfin : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    fun N ↦ ∑ m ∈ Finset.range N, term m
  have hcomp_term : ∀ m : ℕ, IsCompactOperator (term m) := fun m ↦ by
    refine LinearMap.HasFiniteRange.isCompactOperator ?_
    change ((term m : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)).range.FG
    have hle : (term m : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).range ≤
        Submodule.span ℂ {lpZBasis (intEquivNat.symm m)} := by
      rintro _ ⟨ψ, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
        Function.comp_apply, FunLike.coe_smul,
        ContinuousLinearMap.toSpanSingleton_apply, Pi.smul_apply, term]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have _ : FiniteDimensional ℂ (Submodule.span ℂ {lpZBasis (intEquivNat.symm m)}) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
    have _ : FiniteDimensional ℂ
        (term m : lp (fun _ : ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2).range :=
      Submodule.finiteDimensional_of_le hle
    exact (Submodule.fg_iff_finiteDimensional _).mpr inferInstance
  have hcomp_fin : ∀ N : ℕ, IsCompactOperator (Rfin N) := fun N ↦ by
    change Rfin N ∈ compactOperator (RingHom.id ℂ) _ _
    exact Submodule.sum_mem _ fun m _ ↦ hcomp_term m
  refine isCompactOperator_of_tendsto (l := atTop) (F := Rfin) (f := R) ?_
    (Filter.Eventually.of_forall hcomp_fin)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (1 / (ε / 2)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hnorm_le : ‖R - Rfin n‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun ψ ↦ ?_
    have hcoeff : ∀ k : ℤ,
        ((R - Rfin n) ψ) k =
          if n ≤ intEquivNat k then (Complex.I - (ν k : ℂ))⁻¹ * ψ k else 0 := by
      intro k
      have hRfin_k : (Rfin n ψ) k =
          if intEquivNat k < n then (Complex.I - (ν k : ℂ))⁻¹ * ψ k else 0 := by
        simp only [Rfin, sum_apply, Finset.sum_apply, lp.coeFn_sum,
          ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
          Pi.smul_apply, ContinuousLinearMap.toSpanSingleton_apply, term, lpZBasis_apply]
        by_cases hk : intEquivNat k < n
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.sum_eq_single (intEquivNat k)]
          · simp [lp.evalCLM, lp.single_apply, mul_comm]
          · intro m _ hm
            have hne : intEquivNat.symm m ≠ k :=
              fun h ↦ hm (by simpa using congrArg intEquivNat h)
            simp [lp.single_apply, hne]
          · intro hm; exact absurd (Finset.mem_range.mpr hk) hm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.sum_eq_zero]
          intro m hm
          have hne : intEquivNat.symm m ≠ k := by
            intro h
            have h1 := congrArg intEquivNat h
            simp only [Equiv.apply_symm_apply] at h1
            exact hk (h1 ▸ Finset.mem_range.mp hm)
          simp [lp.single_apply, hne]
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hRfin_k]
      change (Complex.I - (ν k : ℂ))⁻¹ * ψ k - _ = _
      by_cases hk : n ≤ intEquivNat k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hk)), sub_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_of_not_ge hk) h), sub_self]
    have hbound : ∀ k : ℤ, ‖((R - Rfin n) ψ) k‖ ≤ (ε / 2) * ‖ψ k‖ := fun k ↦ by
      rw [hcoeff k]
      split_ifs with hk
      · have hgt := hN (intEquivNat k) (hn.trans hk)
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hgt
        have hν_pos : 0 < ν k := lt_trans (by positivity) hgt
        have hinv : ‖(Complex.I - (ν k : ℂ))⁻¹‖ ≤ ε / 2 := by
          rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (fun h ↦ by
            have h1 := norm_I_sub_ofReal_ge_one (ν k)
            rw [h, norm_zero] at h1; linarith)) (half_pos hε)]
          have hre_le : ν k ≤ ‖Complex.I - (ν k : ℂ)‖ := by
            have := Complex.abs_re_le_norm (Complex.I - (ν k : ℂ))
            simpa [abs_neg, abs_of_pos hν_pos] using this
          exact (one_div (ε / 2) ▸ hgt.le).trans hre_le
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      · rw [norm_zero]; positivity
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num),
      ENNReal.toReal_ofNat]
    have hε2 : ε / 2 = ((ε / 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_mul (half_pos hε).le]; norm_num
    conv_rhs => rw [hε2]
    rw [← Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
      Real.rpow_le_rpow_iff (tsum_nonneg fun _ ↦ by positivity) (by positivity) (by norm_num)]
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (by simpa [ENNReal.toReal_ofNat] using
        (memℓp_gen_iff (by norm_num)).mp ((R - Rfin n) ψ).2)
      (by simpa [ENNReal.toReal_ofNat] using
        ((memℓp_gen_iff (by norm_num)).mp ψ.2).mul_left ((ε / 2) ^ (2 : ℝ)))
    simpa [Real.rpow_two, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2
  exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

theorem isOrderedEigenbasis_diagLpZOp_zigzag {ν : ℤ → ℝ}
    (hmono : Monotone (ν ∘ intEquivNat.symm))
    (htend : Tendsto (ν ∘ intEquivNat.symm) atTop atTop) :
    (diagLpZOp ν).IsOrderedEigenbasis lpZBasisZigzag (ν ∘ intEquivNat.symm) := by
  rw [LinearPMap.isOrderedEigenbasis_def]
  refine ⟨hmono, htend, fun m ↦ ?_⟩
  have he_m : lpZBasisZigzag m = lpZBasis (intEquivNat.symm m) := lpZBasisZigzag_apply m
  have hmem : lpZBasisZigzag m ∈ (diagLpZOp ν).domain := by
    rw [he_m, mem_diagLpZOp_domain, memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero
      (f := fun k : ℤ ↦ ‖(ν k : ℂ) * lpZBasis (intEquivNat.symm m) k‖ ^ (2 : ℝ))
      (s := {intEquivNat.symm m}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    simp [lpZBasis_apply, lp.single_apply, hk]
  refine ⟨hmem, ?_⟩
  ext k
  simp only [diagLpZOp_apply, he_m, lpZBasis_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Function.comp_apply]
  by_cases h : intEquivNat.symm m = k <;> simp [h]

end Carriers

end Papers.arxiv_2304_13239
