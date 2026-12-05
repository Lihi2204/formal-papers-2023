module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, "Scaling limit of the time
   averaged distribution for continuous time quantum walk and Szegedy's walk on the path",
   arXiv:2301.00283 (v1), https://arxiv.org/abs/2301.00283v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00283/README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.LinearAlgebra.LeonardPair.Defs
public import Papers.arxiv_2301_00283.Defs

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.LinearAlgebra.LeonardPair.SpectralIdempotents

/-!
# Spectral Properties of the Jacobi Matrix for Birth-and-Death Chains

Establishes the spectral properties of the symmetric Jacobi matrix `B.jacobiMatrix` from Section 3
and its spectral equivalence with the transition matrix `B.transitionMatrix` from Section 1 of
Yusuke Ide, `arXiv:2301.00283v1`:

1. `B.jacobiMatrix` is irreducible tridiagonal (`Matrix.IsIrredTridiagonal`), hence all `n + 1`
   eigenvalues `B.jacobiEig ℓ` (`ℓ : Fin (n + 1)`) are pairwise distinct and strictly decreasing:
   `1 = λ_0 > λ_1 > ⋯ > λ_{n-1} > λ_n = -1`.
2. By bipartite parity conjugation (`s j = (-1)^j`), the spectrum is symmetric around `0`:
   `λ_{n - ℓ} = -λ_ℓ` (`B.jacobiEig (Fin.rev ℓ) = - B.jacobiEig ℓ`).
3. Every eigenvalue satisfies `|λ_ℓ| ≤ 1`, with `λ_0 = 1` (corresponding to `√π`), `λ_n = -1`,
   and `|λ_ℓ| < 1` for interior indices `0 < ℓ < n`.
4. Coordinate and boundary identities for the real orthonormal eigenbasis `B.jacobiEigVec ℓ`,
   including the spectral decomposition of `B.jacobiMatrix`, `B.normLaplacian`, and the boundary
   relation `p^L_1 |v_ℓ(1)|^2 = λ_ℓ^2 |v_ℓ(0)|^2`.
5. Similarity and spectral-gap equivalence between `B.transitionMatrix` and `B.jacobiMatrix`:
   identical characteristic polynomials, bijective eigenvector correspondence via `D_π^{±1/2}`,
   and `λ_1` as the greatest eigenvalue of `P` strictly below `1`.

## Main declarations

- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiMatrix_isIrredTridiagonal`: irreducibility and
  tridiagonality of `J`.
- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEig`: decreasingly ordered eigenvalues `λ_ℓ`.
- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEigBasis`,
  `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEigVec`: matching orthonormal eigenbasis.
- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEig_strictAnti`,
  `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEig_rev`,
  `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEig_zero`,
  `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEig_last`,
  `Papers.arxiv_2301_00283.BirthDeathChain.abs_jacobiEig_lt_one`.
- `Papers.arxiv_2301_00283.BirthDeathChain.jacobiEigVec_boundary_zero_sq`.
- `Papers.arxiv_2301_00283.BirthDeathChain.transitionMatrix_eq_conj`,
  `Papers.arxiv_2301_00283.BirthDeathChain.transitionMatrix_charpoly_eq_jacobiMatrix_charpoly`,
  `Papers.arxiv_2301_00283.BirthDeathChain.transitionMatrix_mulVec_iff_jacobiMatrix_mulVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.exists_transitionMatrix_eigenvector_iff_jacobiMatrix`,
  `Papers.arxiv_2301_00283.BirthDeathChain.transitionMatrix_mulVec_eigVec`,
  `Papers.arxiv_2301_00283.BirthDeathChain.invSqrtPiDiag_mulVec_jacobiEigVec_ne_zero`,
  `BirthDeathChain.exists_transitionMatrix_eigenvector_iff_mem_range_jacobiEig`,
  `BirthDeathChain.jacobiEig_one_isGreatest_transitionMatrix_eigenvalues_lt_one` (all inside
  `Papers.arxiv_2301_00283`).

## Source correspondence

- `main.tex`: Section 1 (remark on spectral-gap equivalence between
  the Jacobi matrix and the random-walk transition matrix, line 136) and Section 3
  (, lines 315–321 and line 535).

## Formalization Notes

- Prose on line 315 of `main.tex` states that the eigenvectors form
  an orthonormal basis of $\mathbb{C}^n$ rather than $\mathbb{C}^{n+1}$; formalized faithfully
  with `n + 1` basis vectors on `Fin (n + 1)`.
-/

public section

namespace Papers.arxiv_2301_00283

namespace BirthDeathChain

open Matrix

section IrredTridiagonal

variable {n : ℕ} (B : BirthDeathChain n)

/-- `B.jacobiMatrix` is irreducible tridiagonal over `ℝ`. -/
theorem jacobiMatrix_isIrredTridiagonal : B.jacobiMatrix.IsIrredTridiagonal := by
  rw [Matrix.isIrredTridiagonal_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [B.jacobiMatrix_apply]
    have h1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    have h2 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
    simp [h1, h2]
  · intro i j hij
    rw [B.jacobiMatrix_apply]
    have h1 : (i : ℕ) + 1 = (j : ℕ) := hij
    simp only [h1, ↓reduceIte]
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have hj : 0 < (j : ℕ) := by omega
    exact (Real.sqrt_pos.mpr (mul_pos (B.right_pos_of_lt hi) (B.left_pos_of_pos hj))).ne'
  · intro i j hij
    rw [B.jacobiMatrix_apply]
    have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
    have h2 : (j : ℕ) + 1 = (i : ℕ) := hij
    simp only [h1, h2, ↓reduceIte]
    have hj : (j : ℕ) < n := by have := i.isLt; omega
    have hi : 0 < (i : ℕ) := by omega
    exact (Real.sqrt_pos.mpr (mul_pos (B.right_pos_of_lt hj) (B.left_pos_of_pos hi))).ne'

end IrredTridiagonal

section SpectralData

variable {n : ℕ} (B : BirthDeathChain n)

/-- Descending eigenvalues `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_n` of `B.jacobiMatrix`. -/
noncomputable def jacobiEig (ℓ : Fin (n + 1)) : ℝ :=
  B.jacobiMatrix_isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm ℓ)

/-- Definitional formula for `jacobiEig`. -/
theorem jacobiEig_def (ℓ : Fin (n + 1)) :
    B.jacobiEig ℓ =
      B.jacobiMatrix_isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 1)).symm ℓ) := by
  rw [jacobiEig]

private noncomputable def eigOrderEquiv (n : ℕ) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  (finCongr (Fintype.card_fin (n + 1)).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (n + 1)))))

/-- Real orthonormal eigenbasis of `EuclideanSpace ℝ (Fin (n + 1))` ordered so that basis
vector `ℓ` corresponds to `B.jacobiEig ℓ`. -/
noncomputable def jacobiEigBasis :
    OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  B.jacobiMatrix_isHermitian.eigenvectorBasis.reindex (eigOrderEquiv n).symm

/-- `ℓ`-th unit real eigenvector `v_ℓ : Fin (n + 1) → ℝ` of `B.jacobiMatrix`. -/
noncomputable def jacobiEigVec (ℓ j : Fin (n + 1)) : ℝ :=
  B.jacobiEigBasis ℓ j

/-- Definitional evaluation of `jacobiEigVec`. -/
theorem jacobiEigVec_def (ℓ j : Fin (n + 1)) :
    B.jacobiEigVec ℓ j = B.jacobiEigBasis ℓ j := by
  rw [jacobiEigVec]

private theorem jacobiEig_eq_eigenvalues_eigOrderEquiv (ℓ : Fin (n + 1)) :
    B.jacobiEig ℓ = B.jacobiMatrix_isHermitian.eigenvalues (eigOrderEquiv n ℓ) := by
  rw [jacobiEig_def, Matrix.IsHermitian.eigenvalues, eigOrderEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

/-- Matrix eigenvector equation `J *ᵥ v_ℓ = λ_ℓ • v_ℓ`. -/
theorem jacobiMatrix_mulVec_jacobiEigVec (ℓ : Fin (n + 1)) :
    B.jacobiMatrix *ᵥ B.jacobiEigVec ℓ = B.jacobiEig ℓ • B.jacobiEigVec ℓ := by
  have hv : B.jacobiEigVec ℓ =
      ⇑(B.jacobiMatrix_isHermitian.eigenvectorBasis (eigOrderEquiv n ℓ)) := by
    ext k
    rw [jacobiEigVec_def, jacobiEigBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  rw [hv, jacobiEig_eq_eigenvalues_eigOrderEquiv]
  exact B.jacobiMatrix_isHermitian.mulVec_eigenvectorBasis (eigOrderEquiv n ℓ)

/-- `B.jacobiEigBasis` consists of eigenvectors of `B.jacobiMatrix.toEuclideanLin`. -/
theorem toEuclideanLin_jacobiEigBasis (ℓ : Fin (n + 1)) :
    B.jacobiMatrix.toEuclideanLin (B.jacobiEigBasis ℓ) =
      B.jacobiEig ℓ • B.jacobiEigBasis ℓ := by
  ext j
  have hv : B.jacobiEigVec ℓ j = B.jacobiEigBasis ℓ j := B.jacobiEigVec_def ℓ j
  have hvec : (B.jacobiEigBasis ℓ).ofLp = B.jacobiEigVec ℓ := by
    ext k; exact (B.jacobiEigVec_def ℓ k).symm
  have h1 : (B.jacobiMatrix.toEuclideanLin (B.jacobiEigBasis ℓ)) j =
      (B.jacobiMatrix *ᵥ B.jacobiEigVec ℓ) j := by
    simp [Matrix.toLpLin_apply, hvec]
  have h2 := congr_fun (B.jacobiMatrix_mulVec_jacobiEigVec ℓ) j
  rw [h1, h2, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hv]

/-- Orthonormality `v_ℓ ⬝ᵥ v_m = δ_{ℓ,m}` of the eigenvectors of `B.jacobiMatrix`. -/
theorem jacobiEigVec_dotProduct (ℓ m : Fin (n + 1)) :
    B.jacobiEigVec ℓ ⬝ᵥ B.jacobiEigVec m = if ℓ = m then 1 else 0 := by
  have hor := B.jacobiEigBasis.orthonormal
  rw [orthonormal_iff_ite] at hor
  have hid := hor ℓ m
  have heq : inner ℝ (B.jacobiEigBasis ℓ) (B.jacobiEigBasis m) =
      B.jacobiEigVec ℓ ⬝ᵥ B.jacobiEigVec m := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, jacobiEigVec_def]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [← heq]
  exact hid

/-- Unitary coordinate completeness `∑ ℓ, v_ℓ(j) * v_ℓ(k) = δ_{j,k}`. -/
theorem sum_jacobiEigVec_mul (j k : Fin (n + 1)) :
    ∑ ℓ : Fin (n + 1), B.jacobiEigVec ℓ j * B.jacobiEigVec ℓ k = if j = k then 1 else 0 := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun a b ↦ B.jacobiEigVec b a
  have hUtU : Uᵀ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [U, transpose_apply, Matrix.of_apply]
    simpa [dotProduct] using B.jacobiEigVec_dotProduct a b
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hjk := congr_fun (congr_fun hUUt j) k
  simpa [U, Matrix.mul_apply, Matrix.one_apply] using hjk

/-- Spectral decomposition `J = ∑ ℓ, λ_ℓ • |v_ℓ⟩⟨v_ℓ|`. -/
theorem jacobiMatrix_eq_sum_vecMulVec :
    B.jacobiMatrix =
      ∑ ℓ : Fin (n + 1),
        B.jacobiEig ℓ • Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ) := by
  ext j k
  have hid : (∑ ℓ : Fin (n + 1),
      Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
    exact B.sum_jacobiEigVec_mul a b
  have hmat : B.jacobiMatrix * ∑ ℓ : Fin (n + 1),
      Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ) = B.jacobiMatrix := by
    rw [hid, Matrix.mul_one]
  rw [Matrix.mul_sum] at hmat
  have hJ := congr_fun (congr_fun hmat j) k
  rw [← hJ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hmul : (B.jacobiMatrix * Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)) j k =
      (B.jacobiMatrix *ᵥ B.jacobiEigVec ℓ) j * B.jacobiEigVec ℓ k := by
    rw [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [hmul, B.jacobiMatrix_mulVec_jacobiEigVec ℓ, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Spectral decomposition `L = I - J = ∑ ℓ, (1 - λ_ℓ) • |v_ℓ⟩⟨v_ℓ|`. -/
theorem normLaplacian_eq_sum_vecMulVec :
    B.normLaplacian =
      ∑ ℓ : Fin (n + 1),
        (1 - B.jacobiEig ℓ) • Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ) := by
  have hid : (∑ ℓ : Fin (n + 1),
      Matrix.vecMulVec (B.jacobiEigVec ℓ) (B.jacobiEigVec ℓ)) = 1 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply]
    exact B.sum_jacobiEigVec_mul a b
  rw [B.normLaplacian_def, ← hid, B.jacobiMatrix_eq_sum_vecMulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sub_smul, one_smul]

end SpectralData

section SpectrumOrderingAndSymmetry

variable {n : ℕ} (B : BirthDeathChain n)

/-- Eigenvalues `B.jacobiEig` are antitone (`ℓ ≤ m → λ_m ≤ λ_ℓ`). -/
theorem jacobiEig_antitone : Antitone B.jacobiEig := by
  intro a b hab
  simp only [jacobiEig_def]
  exact B.jacobiMatrix_isHermitian.eigenvalues₀_antitone hab

/-- All eigenvalues of `B.jacobiMatrix` are pairwise distinct (`Function.Injective B.jacobiEig`). -/
theorem jacobiEig_injective : Function.Injective B.jacobiEig := by
  let bstar := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let b := B.jacobiEigBasis.toBasis
  have hdiag : (LinearMap.toMatrix b b B.jacobiMatrix.toEuclideanLin).IsDiag := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    have hbj : b j = B.jacobiEigBasis j := rfl
    rw [hbj, B.toEuclideanLin_jacobiEigBasis j, map_smul, ← hbj, b.repr_self,
      Finsupp.smul_single, Finsupp.single_apply, smul_eq_mul]
    simp [hij.symm]
  have hirr :
      (LinearMap.toMatrix bstar bstar B.jacobiMatrix.toEuclideanLin).IsIrredTridiagonal := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    exact B.jacobiMatrix_isIrredTridiagonal
  have hinj := Module.End.injective_diag_of_isDiag_of_isIrredTridiagonal hdiag hirr
  intro i j hij
  apply hinj
  have hdiag_val : ∀ k, LinearMap.toMatrix b b B.jacobiMatrix.toEuclideanLin k k =
      B.jacobiEig k := by
    intro k
    rw [LinearMap.toMatrix_apply]
    have hbk : b k = B.jacobiEigBasis k := rfl
    rw [hbk, B.toEuclideanLin_jacobiEigBasis k, map_smul, ← hbk, b.repr_self]
    simp
  dsimp only
  rw [hdiag_val i, hdiag_val j]
  exact hij

/-- Strict monotonicity (decreasing) of the Jacobi eigenvalues:
`λ_0 > λ_1 > ⋯ > λ_n`. -/
theorem jacobiEig_strictAnti : StrictAnti B.jacobiEig :=
  B.jacobiEig_antitone.strictAnti_of_injective B.jacobiEig_injective

/-- Bipartite parity symmetry of the Jacobi spectrum: `λ_{n - ℓ} = -λ_ℓ`. -/
theorem jacobiEig_rev (ℓ : Fin (n + 1)) : B.jacobiEig (Fin.rev ℓ) = -B.jacobiEig ℓ := by
  let s : Fin (n + 1) → ℝ := fun j ↦ if (j : ℕ) % 2 = 0 then 1 else -1
  have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j ↦ by
    dsimp [s]
    split_ifs <;> simp
  have hconj : Matrix.diagonal s * B.jacobiMatrix * Matrix.diagonal s = -B.jacobiMatrix := by
    ext j k
    simp only [mul_diagonal, diagonal_mul, Matrix.neg_apply, B.jacobiMatrix_apply]
    split_ifs with h1 h2
    · have hjk : s j * s k = -1 := by
        dsimp [s]
        have hmod : (j : ℕ) % 2 ≠ (k : ℕ) % 2 := by omega
        by_cases hj2 : (j : ℕ) % 2 = 0
        · have hk2 : (k : ℕ) % 2 ≠ 0 := by omega
          simp [hj2, hk2]
        · have hk2 : (k : ℕ) % 2 = 0 := by omega
          simp [hj2, hk2]
      calc s j * Real.sqrt (B.pR j * B.pL k) * s k
          = (s j * s k) * Real.sqrt (B.pR j * B.pL k) := by ring
        _ = -Real.sqrt (B.pR j * B.pL k) := by rw [hjk]; ring
    · have hjk : s j * s k = -1 := by
        dsimp [s]
        have hmod : (j : ℕ) % 2 ≠ (k : ℕ) % 2 := by omega
        by_cases hj2 : (j : ℕ) % 2 = 0
        · have hk2 : (k : ℕ) % 2 ≠ 0 := by omega
          simp [hj2, hk2]
        · have hk2 : (k : ℕ) % 2 = 0 := by omega
          simp [hj2, hk2]
      calc s j * Real.sqrt (B.pR k * B.pL j) * s k
          = (s j * s k) * Real.sqrt (B.pR k * B.pL j) := by ring
        _ = -Real.sqrt (B.pR k * B.pL j) := by rw [hjk]; ring
    · simp
  have hsym :=
    B.jacobiMatrix_isHermitian.eigenvalues₀_neg_conj_diagonal_sign hs
      (Fin.cast (Fintype.card_fin (n + 1)).symm ℓ)
  have hmat : -(Matrix.diagonal s * B.jacobiMatrix * Matrix.diagonal s) = B.jacobiMatrix := by
    rw [hconj, neg_neg]
  have heig_congr :
      ((B.jacobiMatrix_isHermitian.conj_diagonal s).neg).eigenvalues₀ =
        B.jacobiMatrix_isHermitian.eigenvalues₀ := by
    congr 1
  have hcast : Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.rev ℓ) =
      Fin.rev (Fin.cast (Fintype.card_fin (n + 1)).symm ℓ) := by
    ext
    simp [Fin.val_rev]
  rw [jacobiEig_def, jacobiEig_def, hcast]
  have hlin := congr_fun heig_congr (Fin.cast (Fintype.card_fin (n + 1)).symm ℓ)
  linarith [hsym, hlin]

/-- Every eigenvalue satisfies `|λ_ℓ| ≤ 1`. -/
theorem abs_jacobiEig_le_one (ℓ : Fin (n + 1)) : |B.jacobiEig ℓ| ≤ 1 := by
  let v := B.jacobiEigVec ℓ
  let w : Fin (n + 1) → ℝ := fun j ↦ v j / Real.sqrt (B.pi j)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by
      ext j
      have hwj := congr_fun h0 j
      simp only [w, Pi.zero_apply, div_eq_zero_iff] at hwj
      rcases hwj with h | h
      · exact h
      · exact absurd h (Real.sqrt_pos.mpr (B.pi_pos j)).ne'
    have hdot := B.jacobiEigVec_dotProduct ℓ ℓ
    simp only [↓reduceIte] at hdot
    have : v ⬝ᵥ v = 0 := by simp [v, hv0]
    linarith
  have hwP : B.transitionMatrix *ᵥ w = B.jacobiEig ℓ • w := by
    ext j
    have hsj : Real.sqrt (B.pi j) ≠ 0 := (Real.sqrt_pos.mpr (B.pi_pos j)).ne'
    have hmul : B.transitionMatrix =
        B.invSqrtPiDiag * B.jacobiMatrix * B.sqrtPiDiag := by
      rw [B.jacobiMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.one_mul, Matrix.mul_assoc,
        B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.mul_one]
    have h1 : B.sqrtPiDiag *ᵥ w = v := by
      ext k
      simp only [mulVec, dotProduct, B.sqrtPiDiag_def, Matrix.diagonal_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, w]
        field_simp [(Real.sqrt_pos.mpr (B.pi_pos k)).ne']
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have h2 : (B.invSqrtPiDiag *ᵥ v) j = w j := by
      simp only [mulVec, dotProduct, B.invSqrtPiDiag_def, Matrix.diagonal_apply, ite_mul, zero_mul]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, w, div_eq_mul_inv, mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    calc (B.transitionMatrix *ᵥ w) j
        = ((B.invSqrtPiDiag * B.jacobiMatrix * B.sqrtPiDiag) *ᵥ w) j := by rw [hmul]
      _ = (B.invSqrtPiDiag *ᵥ (B.jacobiMatrix *ᵥ (B.sqrtPiDiag *ᵥ w))) j := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (B.invSqrtPiDiag *ᵥ (B.jacobiEig ℓ • v)) j := by
            rw [h1, B.jacobiMatrix_mulVec_jacobiEigVec ℓ]
      _ = B.jacobiEig ℓ * (B.invSqrtPiDiag *ᵥ v) j := by
            simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ = (B.jacobiEig ℓ • w) j := by rw [h2, Pi.smul_apply, smul_eq_mul]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |w j|) Finset.univ_nonempty
  have hj₀_pos : 0 < |w j₀| := by
    have hsum_ne : ∑ j : Fin (n + 1), |w j| ≠ 0 := by
      intro hsum
      apply hw_ne
      ext k
      have hk0 : |w k| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ abs_nonneg (w a))).mp hsum k
          (Finset.mem_univ k)
      exact abs_eq_zero.mp hk0
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    exact lt_of_lt_of_le (abs_pos.mpr (abs_ne_zero.mp hk)) (hj₀ k (Finset.mem_univ k))
  have hbd : |B.jacobiEig ℓ| * |w j₀| ≤ 1 * |w j₀| := by
    calc |B.jacobiEig ℓ| * |w j₀|
        = |(B.jacobiEig ℓ • w) j₀| := by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(B.transitionMatrix *ᵥ w) j₀| := by rw [← hwP]
      _ = |∑ k : Fin (n + 1), B.transitionMatrix j₀ k * w k| := by
            simp [mulVec, dotProduct]
      _ ≤ ∑ k : Fin (n + 1), |B.transitionMatrix j₀ k * w k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (n + 1), B.transitionMatrix j₀ k * |w k| := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (B.transitionMatrix_nonneg j₀ k)]
      _ ≤ ∑ k : Fin (n + 1), B.transitionMatrix j₀ k * |w j₀| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hj₀ k (Finset.mem_univ k))
              (B.transitionMatrix_nonneg j₀ k)
      _ = (∑ k : Fin (n + 1), B.transitionMatrix j₀ k) * |w j₀| := by
            rw [← Finset.sum_mul]
      _ = 1 * |w j₀| := by
            have hrow := congr_fun B.transitionMatrix_mulVec_one j₀
            simpa [mulVec, dotProduct] using congrArg (· * |w j₀|) hrow
  exact le_of_mul_le_mul_right hbd hj₀_pos

/-- `1` is an eigenvalue of `B.jacobiMatrix`, witnessed by `√π`. -/
theorem jacobiMatrix_mulVec_sqrtPi :
    B.jacobiMatrix *ᵥ (fun j ↦ Real.sqrt (B.pi j)) = fun j ↦ Real.sqrt (B.pi j) := by
  let u : Fin (n + 1) → ℝ := fun j ↦ Real.sqrt (B.pi j)
  have hu : B.invSqrtPiDiag *ᵥ u = 1 := by
    ext j
    simp only [mulVec, dotProduct, B.invSqrtPiDiag_def, Matrix.diagonal_apply, ite_mul, zero_mul,
      Pi.one_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, u]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (B.pi_pos j)).ne'
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hv : B.sqrtPiDiag *ᵥ (1 : Fin (n + 1) → ℝ) = u := by
    ext j
    simp only [mulVec, dotProduct, B.sqrtPiDiag_def, Matrix.diagonal_apply, Pi.one_apply, mul_one]
    rw [Finset.sum_eq_single j]
    · simp [u]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  calc B.jacobiMatrix *ᵥ u
      = B.sqrtPiDiag *ᵥ (B.transitionMatrix *ᵥ (B.invSqrtPiDiag *ᵥ u)) := by
          rw [B.jacobiMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = B.sqrtPiDiag *ᵥ (B.transitionMatrix *ᵥ 1) := by rw [hu]
    _ = B.sqrtPiDiag *ᵥ 1 := by rw [B.transitionMatrix_mulVec_one]
    _ = u := hv

/-- Largest eigenvalue `λ_0 = 1`. -/
@[simp]
theorem jacobiEig_zero : B.jacobiEig 0 = 1 := by
  let u : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun j ↦ Real.sqrt (B.pi j))
  have hu_ne : u ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) h0
    have hpos : 0 < Real.sqrt (B.pi 0) := Real.sqrt_pos.mpr (B.pi_pos 0)
    simp [u] at h0'
    linarith
  have hrep : ∃ ℓ : Fin (n + 1), B.jacobiEigBasis.repr u ℓ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu_ne
    apply B.jacobiEigBasis.repr.injective
    ext ℓ
    simp [hall ℓ]
  obtain ⟨ℓ, hℓ⟩ := hrep
  have heig : B.jacobiEig ℓ = 1 := by
    have hinner : inner ℝ (B.jacobiEigBasis ℓ) (B.jacobiMatrix.toEuclideanLin u) =
        inner ℝ (B.jacobiEigBasis ℓ) u := by
      have hJu : B.jacobiMatrix.toEuclideanLin u = u := by
        ext j
        have hj := congr_fun B.jacobiMatrix_mulVec_sqrtPi j
        simpa [Matrix.toLpLin_apply, u] using hj
      rw [hJu]
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr B.jacobiMatrix_isHermitian)
      (B.jacobiEigBasis ℓ) u
    rw [B.toEuclideanLin_jacobiEigBasis ℓ, real_inner_smul_left] at hsym
    have hre : inner ℝ (B.jacobiEigBasis ℓ) u = B.jacobiEigBasis.repr u ℓ :=
      (B.jacobiEigBasis.repr_apply_apply u ℓ).symm
    rw [hinner, hre] at hsym
    have hzero : (B.jacobiEig ℓ - 1) * B.jacobiEigBasis.repr u ℓ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hℓ)
  have h0_ge : 1 ≤ B.jacobiEig 0 := by
    rw [← heig]
    exact B.jacobiEig_antitone (Fin.zero_le ℓ)
  have h0_le : B.jacobiEig 0 ≤ 1 := (abs_le.mp (B.abs_jacobiEig_le_one 0)).2
  linarith

/-- Smallest eigenvalue `λ_n = -1`. -/
@[simp]
theorem jacobiEig_last : B.jacobiEig (Fin.last n) = -1 := by
  have hrev : Fin.rev (0 : Fin (n + 1)) = Fin.last n := by
    ext; simp
  rw [← hrev, B.jacobiEig_rev 0, B.jacobiEig_zero]

/-- Interior eigenvalues satisfy `-1 < λ_ℓ < 1`. -/
theorem abs_jacobiEig_lt_one {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    |B.jacobiEig ℓ| < 1 := by
  have hlt1 : B.jacobiEig ℓ < 1 := by
    rw [← B.jacobiEig_zero]
    exact B.jacobiEig_strictAnti (Fin.lt_def.mpr hℓ0)
  have hgt_neg1 : -1 < B.jacobiEig ℓ := by
    rw [← B.jacobiEig_last]
    exact B.jacobiEig_strictAnti (Fin.lt_def.mpr (by simpa using hℓn))
  exact abs_lt.mpr ⟨hgt_neg1, hlt1⟩

/-- Positivity `0 < 1 - λ_ℓ^2` for interior eigenvalues `0 < ℓ < n`. -/
theorem one_sub_jacobiEig_sq_pos {ℓ : Fin (n + 1)} (hℓ0 : 0 < (ℓ : ℕ)) (hℓn : (ℓ : ℕ) < n) :
    0 < 1 - B.jacobiEig ℓ ^ 2 := by
  have hlt : |B.jacobiEig ℓ| < 1 := B.abs_jacobiEig_lt_one hℓ0 hℓn
  have hsq : B.jacobiEig ℓ ^ 2 < 1 := by nlinarith [abs_lt.mp hlt]
  linarith

end SpectrumOrderingAndSymmetry

section EigenvectorIdentities

variable {n : ℕ} (B : BirthDeathChain n)

/-- Coordinate three-term eigenvector equation at vertex `j = 0`:
`√(p^L_1) * v_ℓ(1) = λ_ℓ * v_ℓ(0)`. -/
theorem jacobiEigVec_zero_recurrence (ℓ : Fin (n + 1)) :
    Real.sqrt (B.pL ⟨1, by have := B.one_le; omega⟩) *
        B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ =
      B.jacobiEig ℓ * B.jacobiEigVec ℓ 0 := by
  have hrow := congr_fun (B.jacobiMatrix_mulVec_jacobiEigVec ℓ) 0
  rw [mulVec, dotProduct, Finset.sum_eq_single ⟨1, by have := B.one_le; omega⟩] at hrow
  · simp only [B.jacobiMatrix_apply, Fin.val_zero, zero_add, ↓reduceIte, B.right_zero,
      one_mul] at hrow
    simpa [Pi.smul_apply, smul_eq_mul] using hrow
  · intro k _ hk
    have hne1 : 0 + 1 ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    have hne2 : (k : ℕ) + 1 ≠ 0 := by omega
    rw [B.jacobiMatrix_apply]
    simp [hne1]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Boundary squared identity `p^L_1 * v_ℓ(1)^2 = λ_ℓ^2 * v_ℓ(0)^2`. -/
theorem jacobiEigVec_boundary_zero_sq (ℓ : Fin (n + 1)) :
    B.pL ⟨1, by have := B.one_le; omega⟩ *
        B.jacobiEigVec ℓ ⟨1, by have := B.one_le; omega⟩ ^ 2 =
      B.jacobiEig ℓ ^ 2 * B.jacobiEigVec ℓ 0 ^ 2 := by
  have hrec := B.jacobiEigVec_zero_recurrence ℓ
  have hsq := congrArg (· ^ 2) hrec
  rw [mul_pow, mul_pow, Real.sq_sqrt (B.left_nonneg _)] at hsq
  exact hsq

/-- Interior three-term eigenvector recurrence for `0 < j < n`:
`√(p^R_{j-1} p^L_j) v_ℓ(j - 1) + √(p^R_j p^L_{j+1}) v_ℓ(j + 1) = λ_ℓ v_ℓ(j)`. -/
theorem jacobiEigVec_interior_recurrence (ℓ : Fin (n + 1)) {j : Fin (n + 1)}
    (hj0 : 0 < (j : ℕ)) (hjn : (j : ℕ) < n) :
    Real.sqrt (B.pR ⟨(j : ℕ) - 1, by omega⟩ * B.pL j) *
          B.jacobiEigVec ℓ ⟨(j : ℕ) - 1, by omega⟩ +
        Real.sqrt (B.pR j * B.pL ⟨(j : ℕ) + 1, by omega⟩) *
          B.jacobiEigVec ℓ ⟨(j : ℕ) + 1, by omega⟩ =
      B.jacobiEig ℓ * B.jacobiEigVec ℓ j := by
  have hrow := congr_fun (B.jacobiMatrix_mulVec_jacobiEigVec ℓ) j
  let jm : Fin (n + 1) := ⟨(j : ℕ) - 1, by omega⟩
  let jp : Fin (n + 1) := ⟨(j : ℕ) + 1, by omega⟩
  have hne : jm ≠ jp := by
    intro h
    have := congrArg Fin.val h
    simp only [jm, jp] at this
    omega
  rw [mulVec, dotProduct] at hrow
  have hsum : ∑ k : Fin (n + 1), B.jacobiMatrix j k * B.jacobiEigVec ℓ k =
      B.jacobiMatrix j jm * B.jacobiEigVec ℓ jm +
        B.jacobiMatrix j jp * B.jacobiEigVec ℓ jp := by
    rw [← Finset.sum_erase_add (s := Finset.univ) (a := jp) _ (Finset.mem_univ _)]
    rw [← Finset.sum_erase_add (s := Finset.univ.erase jp) (a := jm) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase jp).erase jm,
        B.jacobiMatrix j k * B.jacobiEigVec ℓ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk1 : (j : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hk.2.1 (Fin.ext (by simp [jp, h]))
      have hk2 : (k : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hk.1 (Fin.ext (by simp [jm]; omega))
      rw [B.jacobiMatrix_apply]
      simp [hk1, hk2]
    rw [hrest, zero_add, add_comm]
  rw [hsum] at hrow
  have hJm : B.jacobiMatrix j jm = Real.sqrt (B.pR jm * B.pL j) := by
    rw [B.jacobiMatrix_apply]
    have h1 : ¬ ((j : ℕ) + 1 = (jm : ℕ)) := by simp [jm]; omega
    have h2 : (jm : ℕ) + 1 = (j : ℕ) := by simp [jm]; omega
    simp [h1, h2]
  have hJp : B.jacobiMatrix j jp = Real.sqrt (B.pR j * B.pL jp) := by
    rw [B.jacobiMatrix_apply]
    have h1 : (j : ℕ) + 1 = (jp : ℕ) := by simp [jp]
    simp [h1]
  rw [hJm, hJp] at hrow
  simpa [Pi.smul_apply, smul_eq_mul] using hrow

/-- Boundary eigenvector equation at vertex `j = n`:
`√(p^R_{n-1}) * v_ℓ(n - 1) = λ_ℓ * v_ℓ(n)`. -/
theorem jacobiEigVec_last_recurrence (ℓ : Fin (n + 1)) :
    Real.sqrt (B.pR ⟨n - 1, by have := B.one_le; omega⟩) *
        B.jacobiEigVec ℓ ⟨n - 1, by have := B.one_le; omega⟩ =
      B.jacobiEig ℓ * B.jacobiEigVec ℓ (Fin.last n) := by
  have hrow := congr_fun (B.jacobiMatrix_mulVec_jacobiEigVec ℓ) (Fin.last n)
  let nm : Fin (n + 1) := ⟨n - 1, by have := B.one_le; omega⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single nm] at hrow
  · have hJnm : B.jacobiMatrix (Fin.last n) nm = Real.sqrt (B.pR nm) := by
      rw [B.jacobiMatrix_apply]
      have h1 : (Fin.last n : ℕ) + 1 ≠ (nm : ℕ) := by
        simp only [Fin.val_last, nm]; omega
      have h2 : (nm : ℕ) + 1 = (Fin.last n : ℕ) := by
        simp only [Fin.val_last, nm]; have := B.one_le; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      simp [h2, B.left_last]
    rw [hJnm] at hrow
    simpa [Pi.smul_apply, smul_eq_mul] using hrow
  · intro k _ hk
    have hne1 : (Fin.last n : ℕ) + 1 ≠ (k : ℕ) := by
      have := k.isLt; simp only [Fin.val_last]; omega
    have hne2 : (k : ℕ) + 1 ≠ (Fin.last n : ℕ) := fun h ↦ by
      apply hk
      apply Fin.ext
      simp only [Fin.val_last] at h
      simp only [nm]
      omega
    rw [B.jacobiMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Ground-state eigenvector entry squared equals the stationary distribution:
`v_0(j)^2 = π(j)`. -/
theorem jacobiEigVec_zero_sq_eq_pi (j : Fin (n + 1)) :
    B.jacobiEigVec 0 j ^ 2 = B.pi j := by
  let u : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun k ↦ Real.sqrt (B.pi k))
  have hJu : B.jacobiMatrix.toEuclideanLin u = u := by
    ext k
    have hk := congr_fun B.jacobiMatrix_mulVec_sqrtPi k
    simpa [Matrix.toLpLin_apply, u] using hk
  have hcoeff : ∀ ℓ : Fin (n + 1), ℓ ≠ 0 → B.jacobiEigBasis.repr u ℓ = 0 := by
    intro ℓ hℓ
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr B.jacobiMatrix_isHermitian)
      (B.jacobiEigBasis ℓ) u
    rw [hJu, B.toEuclideanLin_jacobiEigBasis ℓ, real_inner_smul_left] at hsym
    have hre : inner ℝ (B.jacobiEigBasis ℓ) u = B.jacobiEigBasis.repr u ℓ :=
      (B.jacobiEigBasis.repr_apply_apply u ℓ).symm
    rw [hre] at hsym
    have hlt : B.jacobiEig ℓ < 1 := by
      rw [← B.jacobiEig_zero]
      exact B.jacobiEig_strictAnti (Fin.pos_of_ne_zero hℓ)
    have hzero : (B.jacobiEig ℓ - 1) * B.jacobiEigBasis.repr u ℓ = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hlt.ne)
  have hu_eq : u = B.jacobiEigBasis.repr u 0 • B.jacobiEigBasis 0 := by
    conv_lhs => rw [← B.jacobiEigBasis.sum_repr u]
    exact Finset.sum_eq_single 0
      (fun ℓ _ hℓ ↦ by rw [hcoeff ℓ hℓ, zero_smul])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
  have hnorm : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u, Real.norm_eq_abs, sq_abs]
    calc ∑ k : Fin (n + 1), (Real.sqrt (B.pi k)) ^ 2
        = ∑ k : Fin (n + 1), B.pi k := Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (B.pi_pos k).le
      _ = 1 := B.sum_pi_eq_one
  have hc0 : B.jacobiEigBasis.repr u 0 ^ 2 = 1 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2) hu_eq
    rw [hnorm, norm_smul, mul_pow, (B.jacobiEigBasis.orthonormal.1 0), one_pow, mul_one,
      Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  have huj := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) hu_eq
  simp only [u, PiLp.smul_apply, smul_eq_mul] at huj
  have hvj : B.jacobiEigBasis 0 j = B.jacobiEigVec 0 j := (B.jacobiEigVec_def 0 j).symm
  have hsq : Real.sqrt (B.pi j) ^ 2 =
      (B.jacobiEigBasis.repr u 0 * B.jacobiEigVec 0 j) ^ 2 := by
    rw [← hvj, ← huj]
  rw [Real.sq_sqrt (B.pi_pos j).le, mul_pow, hc0, one_mul] at hsq
  exact hsq.symm

/-- Anti-ferromagnetic `-1`-eigenvector entry squared equals the stationary distribution:
`v_n(j)^2 = π(j)`. -/
theorem jacobiEigVec_last_sq_eq_pi (j : Fin (n + 1)) :
    B.jacobiEigVec (Fin.last n) j ^ 2 = B.pi j := by
  let s : Fin (n + 1) → ℝ := fun k ↦ if (k : ℕ) % 2 = 0 then 1 else -1
  let u : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun k ↦ s k * Real.sqrt (B.pi k))
  have hs_sq : ∀ k, s k ^ 2 = 1 := fun k ↦ by
    dsimp [s]; split_ifs <;> norm_num
  have hJu : B.jacobiMatrix.toEuclideanLin u = (-1 : ℝ) • u := by
    ext k
    have h1 : (B.jacobiMatrix.toEuclideanLin u) k =
        ∑ m : Fin (n + 1), B.jacobiMatrix k m * (s m * Real.sqrt (B.pi m)) := by
      simp [Matrix.toLpLin_apply, mulVec, dotProduct, u]
    rw [h1, PiLp.smul_apply, smul_eq_mul]
    have hsqrt : (B.jacobiMatrix *ᵥ (fun m ↦ Real.sqrt (B.pi m))) k = Real.sqrt (B.pi k) :=
      congr_fun B.jacobiMatrix_mulVec_sqrtPi k
    rw [mulVec, dotProduct] at hsqrt
    have hsign : ∀ m : Fin (n + 1), B.jacobiMatrix k m * (s m * Real.sqrt (B.pi m)) =
        -s k * (B.jacobiMatrix k m * Real.sqrt (B.pi m)) := by
      intro m
      rw [B.jacobiMatrix_apply]
      split_ifs with hmk hkm
      · have hmod : s m = -s k := by
          dsimp [s]
          by_cases hk2 : (k : ℕ) % 2 = 0
          · have hm2 : (m : ℕ) % 2 ≠ 0 := by omega
            simp [hk2, hm2]
          · have hm2 : (m : ℕ) % 2 = 0 := by omega
            simp [hk2, hm2]
        rw [hmod]; ring
      · have hmod : s m = -s k := by
          dsimp [s]
          by_cases hk2 : (k : ℕ) % 2 = 0
          · have hm2 : (m : ℕ) % 2 ≠ 0 := by omega
            simp [hk2, hm2]
          · have hm2 : (m : ℕ) % 2 = 0 := by omega
            simp [hk2, hm2]
        rw [hmod]; ring
      · ring
    simp_rw [hsign, ← Finset.mul_sum, hsqrt]
    simp only [u]
    ring
  have hcoeff : ∀ ℓ : Fin (n + 1), ℓ ≠ Fin.last n → B.jacobiEigBasis.repr u ℓ = 0 := by
    intro ℓ hℓ
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr B.jacobiMatrix_isHermitian)
      (B.jacobiEigBasis ℓ) u
    rw [hJu, B.toEuclideanLin_jacobiEigBasis ℓ, real_inner_smul_left, real_inner_smul_right] at hsym
    have hre : inner ℝ (B.jacobiEigBasis ℓ) u = B.jacobiEigBasis.repr u ℓ :=
      (B.jacobiEigBasis.repr_apply_apply u ℓ).symm
    rw [hre] at hsym
    have hlt : ℓ < Fin.last n := lt_of_le_of_ne (Fin.le_last ℓ) hℓ
    have hgt : -1 < B.jacobiEig ℓ := by
      rw [← B.jacobiEig_last]
      exact B.jacobiEig_strictAnti hlt
    have hzero : (B.jacobiEig ℓ + 1) * B.jacobiEigBasis.repr u ℓ = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
  have hu_eq : u = B.jacobiEigBasis.repr u (Fin.last n) • B.jacobiEigBasis (Fin.last n) := by
    conv_lhs => rw [← B.jacobiEigBasis.sum_repr u]
    exact Finset.sum_eq_single (Fin.last n)
      (fun ℓ _ hℓ ↦ by rw [hcoeff ℓ hℓ, zero_smul])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
  have hnorm : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u, Real.norm_eq_abs, sq_abs]
    calc ∑ k : Fin (n + 1), (s k * Real.sqrt (B.pi k)) ^ 2
        = ∑ k : Fin (n + 1), B.pi k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_pow, hs_sq k, one_mul, Real.sq_sqrt (B.pi_pos k).le]
      _ = 1 := B.sum_pi_eq_one
  have hc_last : B.jacobiEigBasis.repr u (Fin.last n) ^ 2 = 1 := by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖x‖ ^ 2) hu_eq
    rw [hnorm, norm_smul, mul_pow, (B.jacobiEigBasis.orthonormal.1 (Fin.last n)), one_pow,
      mul_one, Real.norm_eq_abs, sq_abs] at h1
    exact h1.symm
  have huj := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) hu_eq
  simp only [u, PiLp.smul_apply, smul_eq_mul] at huj
  have hvj : B.jacobiEigBasis (Fin.last n) j = B.jacobiEigVec (Fin.last n) j :=
    (B.jacobiEigVec_def (Fin.last n) j).symm
  have hsq : (s j * Real.sqrt (B.pi j)) ^ 2 =
      (B.jacobiEigBasis.repr u (Fin.last n) * B.jacobiEigVec (Fin.last n) j) ^ 2 := by
    rw [← hvj, ← huj]
  rw [mul_pow, hs_sq j, one_mul, Real.sq_sqrt (B.pi_pos j).le, mul_pow, hc_last, one_mul] at hsq
  exact hsq.symm

end EigenvectorIdentities

section TransitionMatrixEquivalence

variable {n : ℕ} (B : BirthDeathChain n)

/-- Similarity identity `P = D_π^{-1/2} J D_π^{1/2}`. -/
theorem transitionMatrix_eq_conj :
    B.transitionMatrix = B.invSqrtPiDiag * B.jacobiMatrix * B.sqrtPiDiag := by
  rw [B.jacobiMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.one_mul, Matrix.mul_assoc,
    B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.mul_one]

/-- The transition matrix `P` and the Jacobi matrix `J` share the same characteristic
polynomial. -/
theorem transitionMatrix_charpoly_eq_jacobiMatrix_charpoly :
    B.transitionMatrix.charpoly = B.jacobiMatrix.charpoly := by
  rw [B.transitionMatrix_eq_conj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    B.sqrtPiDiag_mul_invSqrtPiDiag, Matrix.one_mul]

/-- Eigenvector equivalence between `P` and `J` under `w ↦ D_π^{1/2} w`. -/
theorem transitionMatrix_mulVec_iff_jacobiMatrix_mulVec (μ : ℝ) (w : Fin (n + 1) → ℝ) :
    B.transitionMatrix *ᵥ w = μ • w ↔
      B.jacobiMatrix *ᵥ (B.sqrtPiDiag *ᵥ w) = μ • (B.sqrtPiDiag *ᵥ w) := by
  constructor
  · intro hw
    calc B.jacobiMatrix *ᵥ (B.sqrtPiDiag *ᵥ w)
        = (B.sqrtPiDiag * B.transitionMatrix * B.invSqrtPiDiag) *ᵥ (B.sqrtPiDiag *ᵥ w) := by
            rw [B.jacobiMatrix_def]
      _ = B.sqrtPiDiag *ᵥ (B.transitionMatrix *ᵥ ((B.invSqrtPiDiag * B.sqrtPiDiag) *ᵥ w)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B.sqrtPiDiag *ᵥ (B.transitionMatrix *ᵥ w) := by
            rw [B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.one_mulVec]
      _ = B.sqrtPiDiag *ᵥ (μ • w) := by rw [hw]
      _ = μ • (B.sqrtPiDiag *ᵥ w) := Matrix.mulVec_smul _ _ _
  · intro hv
    calc B.transitionMatrix *ᵥ w
        = (B.invSqrtPiDiag * B.jacobiMatrix * B.sqrtPiDiag) *ᵥ w := by
            rw [B.transitionMatrix_eq_conj]
      _ = B.invSqrtPiDiag *ᵥ (B.jacobiMatrix *ᵥ (B.sqrtPiDiag *ᵥ w)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B.invSqrtPiDiag *ᵥ (μ • (B.sqrtPiDiag *ᵥ w)) := by rw [hv]
      _ = μ • ((B.invSqrtPiDiag * B.sqrtPiDiag) *ᵥ w) := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = μ • w := by rw [B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.one_mulVec]

/-- Real eigenvalues of `P` coincide with real eigenvalues of `J`. -/
theorem exists_transitionMatrix_eigenvector_iff_jacobiMatrix (μ : ℝ) :
    (∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ B.transitionMatrix *ᵥ w = μ • w) ↔
      (∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ B.jacobiMatrix *ᵥ v = μ • v) := by
  constructor
  · rintro ⟨w, hw0, hw⟩
    refine ⟨B.sqrtPiDiag *ᵥ w, ?_,
      (B.transitionMatrix_mulVec_iff_jacobiMatrix_mulVec μ w).mp hw⟩
    intro h0
    apply hw0
    calc w = (B.invSqrtPiDiag * B.sqrtPiDiag) *ᵥ w := by
              rw [B.invSqrtPiDiag_mul_sqrtPiDiag, Matrix.one_mulVec]
      _ = B.invSqrtPiDiag *ᵥ (B.sqrtPiDiag *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  · rintro ⟨v, hv0, hv⟩
    refine ⟨B.invSqrtPiDiag *ᵥ v, ?_, ?_⟩
    · intro h0
      apply hv0
      calc v = (B.sqrtPiDiag * B.invSqrtPiDiag) *ᵥ v := by
                rw [B.sqrtPiDiag_mul_invSqrtPiDiag, Matrix.one_mulVec]
        _ = B.sqrtPiDiag *ᵥ (B.invSqrtPiDiag *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · rw [B.transitionMatrix_mulVec_iff_jacobiMatrix_mulVec]
      have hback : B.sqrtPiDiag *ᵥ (B.invSqrtPiDiag *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, B.sqrtPiDiag_mul_invSqrtPiDiag, Matrix.one_mulVec]
      rw [hback]
      exact hv

/-- Each `D_π^{-1/2} v_ℓ` is an eigenvector of `P` with eigenvalue `λ_ℓ`. -/
theorem transitionMatrix_mulVec_eigVec (ℓ : Fin (n + 1)) :
    B.transitionMatrix *ᵥ (B.invSqrtPiDiag *ᵥ B.jacobiEigVec ℓ) =
      B.jacobiEig ℓ • (B.invSqrtPiDiag *ᵥ B.jacobiEigVec ℓ) := by
  rw [B.transitionMatrix_mulVec_iff_jacobiMatrix_mulVec]
  have hback : B.sqrtPiDiag *ᵥ (B.invSqrtPiDiag *ᵥ B.jacobiEigVec ℓ) = B.jacobiEigVec ℓ := by
    rw [Matrix.mulVec_mulVec, B.sqrtPiDiag_mul_invSqrtPiDiag, Matrix.one_mulVec]
  rw [hback]
  exact B.jacobiMatrix_mulVec_jacobiEigVec ℓ

/-- Each transformed eigenvector `D_π^{-1/2} v_ℓ` of `P` is nonzero. -/
theorem invSqrtPiDiag_mulVec_jacobiEigVec_ne_zero (ℓ : Fin (n + 1)) :
    B.invSqrtPiDiag *ᵥ B.jacobiEigVec ℓ ≠ 0 := by
  intro h0
  have hv0 : B.jacobiEigVec ℓ = 0 := by
    calc B.jacobiEigVec ℓ
        = (B.sqrtPiDiag * B.invSqrtPiDiag) *ᵥ B.jacobiEigVec ℓ := by
            rw [B.sqrtPiDiag_mul_invSqrtPiDiag, Matrix.one_mulVec]
      _ = B.sqrtPiDiag *ᵥ (B.invSqrtPiDiag *ᵥ B.jacobiEigVec ℓ) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdot := B.jacobiEigVec_dotProduct ℓ ℓ
  simp only [↓reduceIte, hv0, dotProduct_zero] at hdot
  norm_num at hdot

/-- The real eigenvalues of `P` are precisely `{B.jacobiEig ℓ | ℓ : Fin (n + 1)}`. -/
theorem exists_transitionMatrix_eigenvector_iff_mem_range_jacobiEig (μ : ℝ) :
    (∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ B.transitionMatrix *ᵥ w = μ • w) ↔
      ∃ ℓ : Fin (n + 1), B.jacobiEig ℓ = μ := by
  rw [B.exists_transitionMatrix_eigenvector_iff_jacobiMatrix]
  constructor
  · rintro ⟨v, hv0, hv⟩
    let u : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 v
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv0
      ext j
      have hj := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) h0
      simpa [u] using hj
    have hrep : ∃ ℓ : Fin (n + 1), B.jacobiEigBasis.repr u ℓ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu_ne
      apply B.jacobiEigBasis.repr.injective
      ext ℓ
      simp [hall ℓ]
    obtain ⟨ℓ, hℓ⟩ := hrep
    refine ⟨ℓ, ?_⟩
    have hJu : B.jacobiMatrix.toEuclideanLin u = μ • u := by
      ext j
      have hj := congr_fun hv j
      simpa [Matrix.toLpLin_apply, u] using hj
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr B.jacobiMatrix_isHermitian)
      (B.jacobiEigBasis ℓ) u
    rw [hJu, B.toEuclideanLin_jacobiEigBasis ℓ, real_inner_smul_left,
      real_inner_smul_right] at hsym
    have hre : inner ℝ (B.jacobiEigBasis ℓ) u = B.jacobiEigBasis.repr u ℓ :=
      (B.jacobiEigBasis.repr_apply_apply u ℓ).symm
    rw [hre] at hsym
    have hzero : (B.jacobiEig ℓ - μ) * B.jacobiEigBasis.repr u ℓ = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hℓ)
  · rintro ⟨ℓ, rfl⟩
    refine ⟨B.jacobiEigVec ℓ, ?_, B.jacobiMatrix_mulVec_jacobiEigVec ℓ⟩
    intro hv0
    have hdot := B.jacobiEigVec_dotProduct ℓ ℓ
    simp only [↓reduceIte, hv0, dotProduct_zero] at hdot
    norm_num at hdot

/-- The second-largest eigenvalue `λ_1` of `J` is the greatest eigenvalue of `P` strictly less
than `1`, establishing the spectral-gap equivalence between `J` and `P`. -/
theorem jacobiEig_one_isGreatest_transitionMatrix_eigenvalues_lt_one :
    IsGreatest
      {μ : ℝ | μ < 1 ∧ ∃ w : Fin (n + 1) → ℝ, w ≠ 0 ∧ B.transitionMatrix *ᵥ w = μ • w}
      (B.jacobiEig ⟨1, Nat.succ_lt_succ B.one_le⟩) := by
  let idx1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ B.one_le⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← B.jacobiEig_zero]
    exact B.jacobiEig_strictAnti (Fin.lt_def.mpr Nat.zero_lt_one)
  · exact (B.exists_transitionMatrix_eigenvector_iff_mem_range_jacobiEig _).mpr ⟨idx1, rfl⟩
  · rintro μ ⟨hμ_lt, hμ_eig⟩
    obtain ⟨ℓ, rfl⟩ :=
      (B.exists_transitionMatrix_eigenvector_iff_mem_range_jacobiEig μ).mp hμ_eig
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      subst h0
      rw [B.jacobiEig_zero] at hμ_lt
      exact lt_irrefl _ hμ_lt
    have h1_le : idx1 ≤ ℓ := Fin.le_def.mpr (Fin.pos_of_ne_zero hℓ_ne)
    exact B.jacobiEig_antitone h1_le

end TransitionMatrixEquivalence

end BirthDeathChain

end Papers.arxiv_2301_00283
