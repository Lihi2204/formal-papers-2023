module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v2),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bidiagonal Givens QR Updates, Unreduced Tridiagonal SVD, and Rank-Deficient Lanczos CG

This module formalizes under standard Lean axioms the bidiagonal and tridiagonal matrix-algebraic
foundations for generalized Golub–Kahan bidiagonalization subspace projection regularization
(`genGKB_SPR`, `arXiv:2310.18618v2`):

1. **Projected `(k + 1) × k` lower bidiagonal matrix and compact SVD (`genGkbBidiagMat`)**:
   entry identities, transpose action on `Pi.single 0 1`, full column rank, positive definiteness
   and symmetric tridiagonal entries of `B_kᵀ * B_k`, and the compact singular value decomposition
   `B_k = J_k * diag(θ) * P_kᵀ` with strictly decreasing positive singular values.
2. **Givens reflection QR factorization and LSQR-style iterative updates**:
   recursive Givens scalars (`givensRhoBar`–`givensPhi`), the `2 × 3` planar reflection identity,
   residual monotonicity, the `(k + 1) × (k + 1)` orthogonal QR product `givensQMat`, Pythagorean
   residual splitting, pseudoinverse equivalence, and the recursions `givensDir` and `givensSol`.
3. **Normalized characteristic polynomial and rank-deficient symmetric PSD CG identity**:
   `normCharpoly`, residual-polynomial membership, Cayley–Hamilton annihilation, spectral product
   formula, and the polynomial Moore–Penrose pseudoinverse formula for `k`-step Lanczos CG iterates.

## Main declarations

- `Papers.«arxiv-2310.18618».genGkbBidiagMat`, `mulVec_genGkbBidiagMat_injective`,
  `posDef_transpose_genGkbBidiagMat_mul_self`, `genGkbBidiagMat_compact_svd`
- `Papers.«arxiv-2310.18618».givensRhoBar`, `givensRho`, `givensC`, `givensS`, `givensPhiBar`,
  `givensTheta`, `givensPhi`, `givensQMat`, `givensRMat`, `givensGVec`, `givensDMat`,
  `givensRBarMat`, `givensDir`, `givensSol`
- `Papers.«arxiv-2310.18618».norm_genGkbBidiagMat_mulVec_sub_sq`,
  `givens_sol_eq_pinv_and_normal`, `norm_genGkbBidiagMat_residual_eq_givensPhiBar`,
  `givensSol_eq_mulVec_inv_givensRMat`
- `Papers.«arxiv-2310.18618».normCharpoly`, `normCharpoly_eval_eq_prod`,
  `lanczos_cg_poly_pinv_eq`, `lanczos_cg_poly_pinv_eq_of_unreduced`

## Source correspondence

Corresponds to `manuscript.tex`:
- Section 3.1 (`\label{GKB13}`–`\label{GKB33}`): `genGkbBidiagMat`,
  `mulVec_genGkbBidiagMat_injective`, `posDef_transpose_genGkbBidiagMat_mul_self`.
- Section 3.2 (`\label{k_dim_ls}`–`\label{up3_x}`, Algorithm `\label{up_alg}`):
  `givensRhoBar`–`givensPhi`, `givens_planar_reflection_two_by_three`, `givensQMat`, `givensRMat`,
  `givensGVec`, `norm_genGkbBidiagMat_mulVec_sub_sq`, `givens_sol_eq_pinv_and_normal`,
  `norm_genGkbBidiagMat_residual_eq_givensPhiBar`, `givensDir`, `givensSol`,
  `givensSol_eq_mulVec_inv_givensRMat`.
- Section 4 (`\label{lanc_process}`, `\label{lem4.3}`, `\label{filter_express}`):
  `genGkbBidiagMat_compact_svd`, `normCharpoly`, `normCharpoly_eval_eq_prod`,
  `lanczos_cg_poly_pinv_eq`, `lanczos_cg_poly_pinv_eq_of_unreduced`.
-/

@[expose] public section

open Matrix Polynomial
open scoped InnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Rectangular `(k + 1) × k` Lower Bidiagonal Matrix & Unreduced Tridiagonal SVD -/

/-- The `(k + 1) × k` lower bidiagonal matrix with main diagonal `α` at `(j, j)` and subdiagonal
`βSub` at `(j + 1, j)`. -/
def genGkbBidiagMat {k : ℕ} (α βSub : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then α j else if i.1 = j.1 + 1 then βSub j else 0

/-- Definitional unfolding of `genGkbBidiagMat`. -/
theorem genGkbBidiagMat_def {k : ℕ} (α βSub : Fin k → ℝ) :
    genGkbBidiagMat α βSub =
      Matrix.of fun i j ↦ if i.1 = j.1 then α j else if i.1 = j.1 + 1 then βSub j else 0 := rfl

/-- Entry formula for `genGkbBidiagMat`. -/
theorem genGkbBidiagMat_apply {k : ℕ} (α βSub : Fin k → ℝ) (i : Fin (k + 1)) (j : Fin k) :
    genGkbBidiagMat α βSub i j =
      if i.1 = j.1 then α j else if i.1 = j.1 + 1 then βSub j else 0 := rfl

/-- Main-diagonal entry `(j.castSucc, j)` of `genGkbBidiagMat α βSub`. -/
@[simp, grind =] theorem genGkbBidiagMat_castSucc_self {k : ℕ} (α βSub : Fin k → ℝ) (j : Fin k) :
    genGkbBidiagMat α βSub j.castSucc j = α j := by simp [genGkbBidiagMat]

/-- Subdiagonal entry `(j.succ, j)` of `genGkbBidiagMat α βSub`. -/
@[simp, grind =] theorem genGkbBidiagMat_succ_self {k : ℕ} (α βSub : Fin k → ℝ) (j : Fin k) :
    genGkbBidiagMat α βSub j.succ j = βSub j := by simp [genGkbBidiagMat]

/-- Off-band entries of `genGkbBidiagMat α βSub` vanish. -/
theorem genGkbBidiagMat_apply_of_ne {k : ℕ} (α βSub : Fin k → ℝ) {i : Fin (k + 1)} {j : Fin k}
    (hij0 : i.1 ≠ j.1) (hij1 : i.1 ≠ j.1 + 1) :
    genGkbBidiagMat α βSub i j = 0 := by simp [genGkbBidiagMat, hij0, hij1]

/-- `genGkbBidiagMat α βSub` is lower bidiagonal. -/
theorem isLowerBidiagonal_genGkbBidiagMat {k : ℕ} (α βSub : Fin k → ℝ) :
    (genGkbBidiagMat α βSub).IsLowerBidiagonal :=
  fun _ _ hij ↦ genGkbBidiagMat_apply_of_ne α βSub hij.1 hij.2

/-- The transpose of `genGkbBidiagMat α βSub` is `Matrix.rectUpperBidiag α βSub`. -/
theorem transpose_genGkbBidiagMat {k : ℕ} (α βSub : Fin k → ℝ) :
    (genGkbBidiagMat α βSub)ᵀ = Matrix.rectUpperBidiag α βSub := by ext; rfl

/-- Action of `(genGkbBidiagMat α βSub)ᵀ` on the first standard basis vector `Pi.single 0 1`. -/
theorem transpose_genGkbBidiagMat_mulVec_single_zero {k : ℕ} (α βSub : Fin k → ℝ) (hk : 0 < k) :
    (genGkbBidiagMat α βSub)ᵀ *ᵥ Pi.single (0 : Fin (k + 1)) (1 : ℝ) =
      α ⟨0, hk⟩ • Pi.single ⟨0, hk⟩ 1 := by
  ext j
  rw [mulVec_single_one, col_apply, transpose_apply, genGkbBidiagMat_apply, Pi.smul_apply,
    Pi.single_apply, show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl]
  by_cases hj0 : j = ⟨0, hk⟩
  · subst hj0; simp
  · simp [hj0, show (0 : ℕ) ≠ j.1 from fun h ↦ hj0 (Fin.ext h.symm)]

/-- Action of `(genGkbBidiagMat α βSub)ᵀ` on a scalar multiple of `Pi.single 0 1`. -/
theorem transpose_genGkbBidiagMat_mulVec_smul_single_zero {k : ℕ} (α βSub : Fin k → ℝ) (c : ℝ)
    (hk : 0 < k) :
    (genGkbBidiagMat α βSub)ᵀ *ᵥ (c • Pi.single (0 : Fin (k + 1)) (1 : ℝ)) =
      (c * α ⟨0, hk⟩) • Pi.single ⟨0, hk⟩ 1 := by
  rw [mulVec_smul, transpose_genGkbBidiagMat_mulVec_single_zero α βSub hk, smul_smul]

/-- When all main-diagonal entries `α j` are nonzero, `genGkbBidiagMat α βSub` has full column rank
(injective `mulVec`). -/
theorem mulVec_genGkbBidiagMat_injective {k : ℕ} {α βSub : Fin k → ℝ} (hα : ∀ j : Fin k, α j ≠ 0) :
    Function.Injective (genGkbBidiagMat α βSub).mulVec := by
  intro x y hxy
  suffices hz : ∀ z : Fin k → ℝ, genGkbBidiagMat α βSub *ᵥ z = 0 → z = 0 from
    sub_eq_zero.mp (hz (x - y) (by rw [mulVec_sub, hxy, sub_self]))
  intro z hz
  have hcoord : ∀ m : ℕ, (hm : m < k) → z ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let j : Fin k := ⟨m, hm⟩
      have hrow := congr_fun hz j.castSucc
      simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single j] at hrow
      · rw [genGkbBidiagMat_castSucc_self] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hα j)
      · intro r _ hrj
        by_cases hrm : m = r.1 + 1
        · rw [show r = ⟨r.1, r.2⟩ from rfl, ih r.1 (by omega) r.2, mul_zero]
        · rw [genGkbBidiagMat_apply_of_ne α βSub
            (by simpa [j] using fun h ↦ hrj (Fin.ext h.symm))
            (by simpa [j] using hrm), zero_mul]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  exact funext fun j ↦ hcoord j.1 j.2

/-- When all main-diagonal entries `α j` are nonzero, the normal matrix
`(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub` is positive definite. -/
theorem posDef_transpose_genGkbBidiagMat_mul_self {k : ℕ} {α βSub : Fin k → ℝ}
    (hα : ∀ j : Fin k, α j ≠ 0) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (genGkbBidiagMat α βSub)
      (mulVec_genGkbBidiagMat_injective hα)

/-- When all main-diagonal entries `α j` are nonzero, the normal matrix
`(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub` is invertible (`IsUnit`). -/
theorem isUnit_transpose_genGkbBidiagMat_mul_self {k : ℕ} {α βSub : Fin k → ℝ}
    (hα : ∀ j : Fin k, α j ≠ 0) :
    IsUnit ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) :=
  (posDef_transpose_genGkbBidiagMat_mul_self hα).isUnit

/-- The normal matrix `(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub` is symmetric. -/
theorem isSymm_transpose_genGkbBidiagMat_mul_self {k : ℕ} (α βSub : Fin k → ℝ) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- Diagonal entry `(j, j)` of `(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub` equals
`α j ^ 2 + βSub j ^ 2`. -/
@[simp, grind =]
theorem transpose_genGkbBidiagMat_mul_self_diag {k : ℕ} (α βSub : Fin k → ℝ) (j : Fin k) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) j j = α j ^ 2 + βSub j ^ 2 := by
  rw [Matrix.mul_apply]
  have hne : j.castSucc ≠ j.succ := fun h ↦ by simpa using congr_arg Fin.val h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase j.castSucc).erase j.succ,
      (genGkbBidiagMat α βSub)ᵀ j x * genGkbBidiagMat α βSub x j = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
      rcases Finset.mem_erase.mp hx0 with ⟨hx0, -⟩
      rw [transpose_apply, genGkbBidiagMat_apply_of_ne α βSub (fun h ↦ hx0 (Fin.ext h))
        (fun h ↦ hx1 (Fin.ext h)), zero_mul]
  rw [hrest, add_zero, transpose_apply, transpose_apply, genGkbBidiagMat_castSucc_self,
    genGkbBidiagMat_succ_self, sq, sq]

/-- Subdiagonal entry `(j + 1, j)` of `(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub`. -/
theorem transpose_genGkbBidiagMat_mul_self_subdiag {k : ℕ} (α βSub : Fin k → ℝ) (j : ℕ)
    (hj : j + 1 < k) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) ⟨j + 1, hj⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ =
      α ⟨j + 1, hj⟩ * βSub ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  let r : Fin k := ⟨j + 1, hj⟩
  let s : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩
  change ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) r s = α r * βSub s
  rw [Matrix.mul_apply, Finset.sum_eq_single s.succ]
  · rw [transpose_apply, genGkbBidiagMat_succ_self, show s.succ = r.castSucc from Fin.ext rfl,
      genGkbBidiagMat_castSucc_self]
  · intro x _ hxs
    by_cases hxr : x.1 = j
    · rw [transpose_apply, genGkbBidiagMat_apply_of_ne α βSub (by dsimp [r]; omega)
        (by dsimp [r]; omega), zero_mul]
    · rw [genGkbBidiagMat_apply_of_ne α βSub (by dsimp [s]; exact hxr)
        (fun h ↦ hxs (Fin.ext h)), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Superdiagonal entry `(j, j + 1)` of `(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub`. -/
theorem transpose_genGkbBidiagMat_mul_self_superdiag {k : ℕ} (α βSub : Fin k → ℝ) (j : ℕ)
    (hj : j + 1 < k) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ =
      α ⟨j + 1, hj⟩ * βSub ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  rw [← (isSymm_transpose_genGkbBidiagMat_mul_self α βSub).apply,
    transpose_genGkbBidiagMat_mul_self_subdiag α βSub j hj]

/-- Entries `(i, j)` of `(genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub` with `|i - j| > 1`
vanish. -/
theorem transpose_genGkbBidiagMat_mul_self_apply_of_gt_one {k : ℕ} (α βSub : Fin k → ℝ)
    {i j : Fin k} (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [transpose_apply]
  by_cases hxi : x.1 = i.1 ∨ x.1 = i.1 + 1
  · rw [genGkbBidiagMat_apply_of_ne α βSub (i := x) (j := j) (by omega) (by omega), mul_zero]
  · rw [genGkbBidiagMat_apply_of_ne α βSub (i := x) (j := i) (by omega) (by omega), zero_mul]

private lemma eq_zero_of_unreduced_tridiag_eigenvector {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hTri : ∀ i j : Fin k, i.1 + 1 < j.1 → T i j = 0)
    (hUnred : ∀ j : Fin k, (hj : j.1 + 1 < k) → T j ⟨j.1 + 1, hj⟩ ≠ 0)
    (hk : 0 < k) {v : Fin k → ℝ} {μ : ℝ} (hv : T *ᵥ v = μ • v) (hv0 : v ⟨0, hk⟩ = 0) :
    v = 0 := by
  have hcoord : ∀ m : ℕ, (hm : m < k) → v ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rcases m with _ | p
      · exact hv0
      · have hp : p < k := Nat.lt_of_succ_lt hm
        have hrow := congr_fun hv ⟨p, hp⟩
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ih p (Nat.lt_succ_self p) hp,
          mul_zero] at hrow
        rw [Finset.sum_eq_single ⟨p + 1, hm⟩] at hrow
        · exact (mul_eq_zero.mp hrow).resolve_left (hUnred ⟨p, hp⟩ hm)
        · intro s _ hs
          by_cases hsp : s.1 ≤ p
          · rw [show s = ⟨s.1, s.2⟩ from rfl, ih s.1 (Nat.lt_succ_of_le hsp) s.2, mul_zero]
          · have hgt : (⟨p, hp⟩ : Fin k).1 + 1 < s.1 := by
              have hne : s.1 ≠ p + 1 := fun h ↦ hs (Fin.ext h); dsimp; omega
            rw [hTri ⟨p, hp⟩ s hgt, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact funext fun j ↦ hcoord j.1 j.2

/-- Compact singular value decomposition of `genGkbBidiagMat α βSub` with strictly decreasing
positive singular values when `α > 0` and interior subdiagonal entries of `βSub` are positive. -/
theorem genGkbBidiagMat_compact_svd {k : ℕ} {α βSub : Fin k → ℝ}
    (hα : ∀ j : Fin k, 0 < α j) (hβ : ∀ j : Fin k, j.1 + 1 < k → 0 < βSub j) :
    ∃ (J_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (P_k : Matrix (Fin k) (Fin k) ℝ) (θ : Fin k → ℝ),
      J_kᵀ * J_k = 1 ∧ P_kᵀ * P_k = 1 ∧ P_k * P_kᵀ = 1 ∧ StrictAnti θ ∧ (∀ j, 0 < θ j) ∧
        genGkbBidiagMat α βSub = J_k * Matrix.diagonal θ * P_kᵀ ∧
        (genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub =
          P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) * P_kᵀ := by
  let B_k := genGkbBidiagMat α βSub
  let T_k := B_kᵀ * B_k
  have hPos : T_k.PosDef := posDef_transpose_genGkbBidiagMat_mul_self (fun j ↦ (hα j).ne')
  have hSym : (toEuclideanLin T_k).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hPos.isHermitian
  have hk_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp [finrank_euclideanSpace]
  let b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := hSym.eigenvectorBasis hk_dim
  let eig : Fin k → ℝ := hSym.eigenvalues hk_dim
  have heig_vec : ∀ j : Fin k, T_k *ᵥ (b j).ofLp = eig j • (b j).ofLp := fun j ↦ by
    change (toEuclideanLin T_k (b j)).ofLp = (eig j • b j).ofLp
    exact congr_arg (WithLp.ofLp (p := 2)) (hSym.apply_eigenvectorBasis hk_dim j)
  have hTri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0 :=
    fun i j hij ↦ transpose_genGkbBidiagMat_mul_self_apply_of_gt_one α βSub (Or.inl hij)
  have hUnred : ∀ j : Fin k, (hj : j.1 + 1 < k) → T_k j ⟨j.1 + 1, hj⟩ ≠ 0 := fun j hj ↦ by
    have hval := transpose_genGkbBidiagMat_mul_self_superdiag α βSub j.1 hj
    change T_k ⟨j.1, _⟩ ⟨j.1 + 1, hj⟩ = α ⟨j.1 + 1, hj⟩ * βSub ⟨j.1, _⟩ at hval
    rw [show (⟨j.1, Nat.lt_of_succ_lt hj⟩ : Fin k) = j from rfl] at hval
    exact hval ▸ (mul_pos (hα ⟨j.1 + 1, hj⟩) (hβ j hj)).ne'
  have heig_strict : StrictAnti eig := fun i j hij ↦ by
    have hk : 0 < k := Nat.zero_lt_of_lt j.2
    refine lt_of_le_of_ne (hSym.eigenvalues_antitone hk_dim hij.le) fun heq ↦ ?_
    let u : Fin k → ℝ := (b i).ofLp
    let w : Fin k → ℝ := (b j).ofLp
    have hu_ne : u ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero i)
    have hu0 : u ⟨0, hk⟩ ≠ 0 := fun h0 ↦
      hu_ne (eq_zero_of_unreduced_tridiag_eigenvector hTri hUnred hk (heig_vec i) h0)
    let z : Fin k → ℝ := w ⟨0, hk⟩ • u - u ⟨0, hk⟩ • w
    have hz_eig : T_k *ᵥ z = eig i • z := by
      dsimp [z]
      rw [mulVec_sub, mulVec_smul, mulVec_smul, heig_vec i, heig_vec j, ← heq, smul_sub,
        smul_comm (w ⟨0, hk⟩), smul_comm (u ⟨0, hk⟩)]
    have hz : z = 0 :=
      eq_zero_of_unreduced_tridiag_eigenvector hTri hUnred hk hz_eig (by simp [z, mul_comm])
    have hz_eucl : w ⟨0, hk⟩ • b i - u ⟨0, hk⟩ • b j = 0 :=
      (WithLp.ofLp_injective 2) (by simpa [z] using hz)
    have hinner := congr_arg (fun v ↦ ⟪b j, v⟫_ℝ) hz_eucl
    simp only [inner_sub_right, inner_smul_right, b.orthonormal.2 hij.ne', mul_zero,
      real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one, zero_sub, inner_zero_right,
      neg_eq_zero] at hinner
    exact hu0 hinner
  have heig_pos : ∀ j : Fin k, 0 < eig j := fun j ↦ by
    have hu_ne : (b j).ofLp ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero j)
    have hpos := hPos.dotProduct_mulVec_pos hu_ne
    rw [star_trivial, heig_vec j, dotProduct_smul, smul_eq_mul] at hpos
    have hnorm : (b j).ofLp ⬝ᵥ (b j).ofLp = 1 := by
      have h1 : ‖b j‖ ^ 2 = 1 := by rw [b.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
    rwa [hnorm, mul_one] at hpos
  let θ : Fin k → ℝ := fun j ↦ Real.sqrt (eig j)
  have hθ_pos : ∀ j : Fin k, 0 < θ j := fun j ↦ Real.sqrt_pos.mpr (heig_pos j)
  have hθ_sq : ∀ j : Fin k, θ j ^ 2 = eig j := fun j ↦ Real.sq_sqrt (heig_pos j).le
  have hθ_strict : StrictAnti θ := fun i j hij ↦
    Real.sqrt_lt_sqrt (heig_pos j).le (heig_strict hij)
  let P_k : Matrix (Fin k) (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.toMatrix b.toBasis
  have hP_mem : P_k ∈ Matrix.unitaryGroup (Fin k) ℝ :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hPtP : P_kᵀ * P_k = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] using hP_mem
  have hPPt : P_k * P_kᵀ = 1 := mul_eq_one_comm.mp hPtP
  have hTP : T_k * P_k = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) := by
    ext r s
    have hcol := congr_fun (heig_vec s) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hθ_sq s] at hcol
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simpa [P_k, Module.Basis.toMatrix_apply, mul_comm] using hcol
  have hT_decomp : T_k = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) * P_kᵀ := by
    rw [← hTP, Matrix.mul_assoc, hPPt, Matrix.mul_one]
  let J_k : Matrix (Fin (k + 1)) (Fin k) ℝ := B_k * P_k * Matrix.diagonal (fun j ↦ (θ j)⁻¹)
  have hJtJ : J_kᵀ * J_k = 1 := by
    have hPtTP : P_kᵀ * T_k * P_k = Matrix.diagonal (fun j ↦ θ j ^ 2) := by
      rw [Matrix.mul_assoc, hTP, ← Matrix.mul_assoc, hPtP, Matrix.one_mul]
    calc J_kᵀ * J_k
        = Matrix.diagonal (fun j ↦ (θ j)⁻¹) * (P_kᵀ * T_k * P_k) *
            Matrix.diagonal (fun j ↦ (θ j)⁻¹) := by
          dsimp [J_k, T_k]; simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (θ j)⁻¹ * θ j ^ 2 * (θ j)⁻¹) := by
          rw [hPtTP, diagonal_mul_diagonal, diagonal_mul_diagonal]
      _ = 1 := by
          rw [← diagonal_one]
          refine congr_arg Matrix.diagonal (funext fun j ↦ ?_)
          have hne := (hθ_pos j).ne'; field_simp [hne]
  have hB_decomp : B_k = J_k * Matrix.diagonal θ * P_kᵀ := by
    dsimp [J_k]
    rw [Matrix.mul_assoc (B_k * P_k), diagonal_mul_diagonal,
      show Matrix.diagonal (fun j ↦ (θ j)⁻¹ * θ j) = 1 from
        diagonal_one (n := Fin k) (α := ℝ) ▸
          congr_arg Matrix.diagonal (funext fun j ↦ inv_mul_cancel₀ (hθ_pos j).ne'),
      Matrix.mul_one, Matrix.mul_assoc, hPPt, Matrix.mul_one]
  exact ⟨J_k, P_k, θ, hJtJ, hPtP, hPPt, hθ_strict, hθ_pos, hB_decomp, hT_decomp⟩

/-! ### 2. Givens Reflection QR Factorization & LSQR-Style Iterative Update -/

/-- Recursive scalar `ρ̄_i` of the Givens QR bidiagonal update (`ρ̄_0 = α 0`,
`ρ̄_{i+1} = -c_i * α (i + 1)`). -/
noncomputable def givensRhoBar (α β : ℕ → ℝ) : ℕ → ℝ
  | 0 => α 0
  | i + 1 =>
    -(givensRhoBar α β i / Real.sqrt (givensRhoBar α β i ^ 2 + β (i + 1) ^ 2)) * α (i + 1)

/-- Recursive norm scalar `ρ_i = √(ρ̄_i ^ 2 + β (i + 1) ^ 2)`. -/
noncomputable def givensRho (α β : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (givensRhoBar α β i ^ 2 + β (i + 1) ^ 2)

/-- Givens reflection cosine `c_i = ρ̄_i / ρ_i`. -/
noncomputable def givensC (α β : ℕ → ℝ) (i : ℕ) : ℝ := givensRhoBar α β i / givensRho α β i

/-- Givens reflection sine `s_i = β (i + 1) / ρ_i`. -/
noncomputable def givensS (α β : ℕ → ℝ) (i : ℕ) : ℝ := β (i + 1) / givensRho α β i

/-- Recursive right-hand residual scalar `φ̄_i` (`φ̄_0 = β 0`, `φ̄_{i+1} = s_i * φ̄_i`). -/
noncomputable def givensPhiBar (α β : ℕ → ℝ) : ℕ → ℝ
  | 0 => β 0
  | i + 1 => givensS α β i * givensPhiBar α β i

/-- Superdiagonal QR scalar `θ_i` (`θ_0 = 0`, `θ_{i+1} = s_i * α (i + 1)`). -/
noncomputable def givensTheta (α β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => givensS α β i * α (i + 1)

/-- Projected right-hand side scalar `φ_i = c_i * φ̄_i`. -/
noncomputable def givensPhi (α β : ℕ → ℝ) (i : ℕ) : ℝ := givensC α β i * givensPhiBar α β i

/-- Base-case unfolding of `givensRhoBar` at `0`. -/
@[simp, grind =] theorem givensRhoBar_zero (α β : ℕ → ℝ) : givensRhoBar α β 0 = α 0 := rfl

/-- Step recurrence for `givensRhoBar` at `i + 1`. -/
@[simp, grind =] theorem givensRhoBar_succ (α β : ℕ → ℝ) (i : ℕ) :
    givensRhoBar α β (i + 1) = -givensC α β i * α (i + 1) := rfl

/-- Definitional unfolding of `givensRho`. -/
theorem givensRho_def (α β : ℕ → ℝ) (i : ℕ) :
    givensRho α β i = Real.sqrt (givensRhoBar α β i ^ 2 + β (i + 1) ^ 2) := rfl

/-- Definitional unfolding of `givensC`. -/
theorem givensC_def (α β : ℕ → ℝ) (i : ℕ) :
    givensC α β i = givensRhoBar α β i / givensRho α β i := rfl

/-- Definitional unfolding of `givensS`. -/
theorem givensS_def (α β : ℕ → ℝ) (i : ℕ) :
    givensS α β i = β (i + 1) / givensRho α β i := rfl

/-- Base-case unfolding of `givensPhiBar` at `0`. -/
@[simp, grind =] theorem givensPhiBar_zero (α β : ℕ → ℝ) : givensPhiBar α β 0 = β 0 := rfl

/-- Step recurrence for `givensPhiBar` at `i + 1`. -/
@[simp, grind =] theorem givensPhiBar_succ (α β : ℕ → ℝ) (i : ℕ) :
    givensPhiBar α β (i + 1) = givensS α β i * givensPhiBar α β i := rfl

/-- Base-case unfolding of `givensTheta` at `0`. -/
@[simp, grind =] theorem givensTheta_zero (α β : ℕ → ℝ) : givensTheta α β 0 = 0 := rfl

/-- Step recurrence for `givensTheta` at `i + 1`. -/
@[simp, grind =] theorem givensTheta_succ (α β : ℕ → ℝ) (i : ℕ) :
    givensTheta α β (i + 1) = givensS α β i * α (i + 1) := rfl

/-- Definitional unfolding of `givensPhi`. -/
theorem givensPhi_def (α β : ℕ → ℝ) (i : ℕ) :
    givensPhi α β i = givensC α β i * givensPhiBar α β i := rfl

/-- Nonnegativity of `givensRho`. -/
theorem givensRho_nonneg (α β : ℕ → ℝ) (i : ℕ) : 0 ≤ givensRho α β i := Real.sqrt_nonneg _

/-- If `α j ≠ 0` for all `j < k`, then `givensRhoBar α β i ≠ 0` for all `i < k`. -/
theorem givensRhoBar_ne_zero {α : ℕ → ℝ} (β : ℕ → ℝ) {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    ∀ i < k, givensRhoBar α β i ≠ 0
  | 0, hi => hα 0 hi
  | i + 1, hi => by
    have hprev : givensRhoBar α β i ≠ 0 := givensRhoBar_ne_zero β hα i (Nat.lt_of_succ_lt hi)
    have hrho : 0 < givensRho α β i := Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hprev) (sq_nonneg _))
    rw [givensRhoBar_succ]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hprev hrho.ne')) (hα (i + 1) hi)

/-- If `α j ≠ 0` for all `j < k`, then `0 < givensRho α β i` for all `i < k`. -/
theorem givensRho_pos {α : ℕ → ℝ} (β : ℕ → ℝ) {k : ℕ} (hα : ∀ i < k, α i ≠ 0) {i : ℕ}
    (hi : i < k) : 0 < givensRho α β i :=
  Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (givensRhoBar_ne_zero β hα i hi)) (sq_nonneg _))

/-- Pythagorean identity `c_i ^ 2 + s_i ^ 2 = 1` when `α j ≠ 0` for all `j < k` and `i < k`. -/
theorem givensC_sq_add_givensS_sq {α : ℕ → ℝ} (β : ℕ → ℝ) {k : ℕ} (hα : ∀ i < k, α i ≠ 0)
    {i : ℕ} (hi : i < k) : givensC α β i ^ 2 + givensS α β i ^ 2 = 1 := by
  have hrho : 0 < givensRho α β i := givensRho_pos β hα hi
  have hsq : givensRho α β i ^ 2 = givensRhoBar α β i ^ 2 + β (i + 1) ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [givensC_def, givensS_def, div_pow, div_pow, ← add_div, ← hsq]
  exact div_self (pow_ne_zero 2 hrho.ne')

private lemma givensC_mul_rhoBar_add_givensS_mul_beta (α β : ℕ → ℝ) (i : ℕ) :
    givensC α β i * givensRhoBar α β i + givensS α β i * β (i + 1) = givensRho α β i := by
  by_cases hrho : givensRho α β i = 0
  · simp [givensC_def, givensS_def, hrho]
  · have hsq : givensRho α β i ^ 2 = givensRhoBar α β i ^ 2 + β (i + 1) ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc givensC α β i * givensRhoBar α β i + givensS α β i * β (i + 1)
        = (givensRhoBar α β i ^ 2 + β (i + 1) ^ 2) / givensRho α β i := by
          rw [givensC_def, givensS_def]; field_simp [hrho]
      _ = givensRho α β i ^ 2 / givensRho α β i := by rw [hsq]
      _ = givensRho α β i := by field_simp [hrho]

private lemma givensS_mul_rhoBar_sub_givensC_mul_beta (α β : ℕ → ℝ) (i : ℕ) :
    givensS α β i * givensRhoBar α β i - givensC α β i * β (i + 1) = 0 := by
  rw [givensC_def, givensS_def]; ring

/-- Exact `2 × 3` planar Givens reflection identity eliminating `β (i + 1)` and updating
`(ρ̄_i, φ̄_i)` to `(ρ_i, θ_{i+1}, φ_i)` and `(0, ρ̄_{i+1}, φ̄_{i+1})`. -/
theorem givens_planar_reflection_two_by_three (α β : ℕ → ℝ) (i : ℕ) :
    Matrix.of ![![givensC α β i, givensS α β i], ![givensS α β i, -givensC α β i]] *
      Matrix.of ![![givensRhoBar α β i, 0, givensPhiBar α β i], ![β (i + 1), α (i + 1), 0]] =
      Matrix.of ![![givensRho α β i, givensTheta α β (i + 1), givensPhi α β i],
        ![0, givensRhoBar α β (i + 1), givensPhiBar α β (i + 1)]] := by
  ext r c; fin_cases r <;> fin_cases c
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using givensC_mul_rhoBar_add_givensS_mul_beta α β i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, givensTheta_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, givensPhi_def]
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using
      givensS_mul_rhoBar_sub_givensC_mul_beta α β i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, givensRhoBar_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, givensPhiBar_succ]

/-- Every Givens sine `givensS α β i` satisfies `givensS α β i ≤ 1`. -/
theorem givensS_le_one (α β : ℕ → ℝ) (i : ℕ) : givensS α β i ≤ 1 := by
  by_cases hrho : givensRho α β i = 0
  · simp [givensS_def, hrho]
  · rw [givensS_def, div_le_one (lt_of_le_of_ne (givensRho_nonneg α β i) (Ne.symm hrho))]
    calc β (i + 1) ≤ |β (i + 1)| := le_abs_self _
      _ = Real.sqrt (β (i + 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ givensRho α β i := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- When `0 ≤ β 0` and `0 ≤ β (i + 1)` for all `i < k`, `0 ≤ givensPhiBar α β k`. -/
theorem givensPhiBar_nonneg (α : ℕ → ℝ) {β : ℕ → ℝ} {k : ℕ} (hβ0 : 0 ≤ β 0)
    (hβ : ∀ i < k, 0 ≤ β (i + 1)) : 0 ≤ givensPhiBar α β k := by
  induction k with
  | zero => exact hβ0
  | succ m ih =>
    rw [givensPhiBar_succ]
    exact mul_nonneg (div_nonneg (hβ m (Nat.lt_succ_self m)) (givensRho_nonneg α β m))
      (ih fun i hi ↦ hβ i (Nat.lt_succ_of_lt hi))

/-- Monotonic decrease of the residual norm scalar `givensPhiBar` when `β` is nonnegative. -/
theorem givensPhiBar_succ_le (α : ℕ → ℝ) {β : ℕ → ℝ} {k : ℕ} (hβ0 : 0 ≤ β 0)
    (hβ : ∀ j < k, 0 ≤ β (j + 1)) {i : ℕ} (hi : i < k) :
    givensPhiBar α β (i + 1) ≤ givensPhiBar α β i := by
  rw [givensPhiBar_succ]
  exact mul_le_of_le_one_left (givensPhiBar_nonneg α hβ0 fun j hj ↦ hβ j (lt_trans hj hi))
    (givensS_le_one α β i)

/-- Planar `(k + 2) × (k + 2)` Givens reflection acting by `[[c, s], [s, -c]]` on coordinates
`k` and `k + 1` and as the identity on coordinates `< k`. -/
def givensPlaneMat (c s : ℝ) (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = k ∧ j.1 = k then c
    else if i.1 = k ∧ j.1 = k + 1 then s
    else if i.1 = k + 1 ∧ j.1 = k then s
    else if i.1 = k + 1 ∧ j.1 = k + 1 then -c
    else if i = j then 1 else 0

/-- Definitional unfolding of `givensPlaneMat`. -/
theorem givensPlaneMat_def (c s : ℝ) (k : ℕ) :
    givensPlaneMat c s k = Matrix.of fun i j ↦
      if i.1 = k ∧ j.1 = k then c
      else if i.1 = k ∧ j.1 = k + 1 then s
      else if i.1 = k + 1 ∧ j.1 = k then s
      else if i.1 = k + 1 ∧ j.1 = k + 1 then -c
      else if i = j then 1 else 0 := rfl

private lemma givensPlaneMat_transpose (c s : ℝ) (k : ℕ) :
    (givensPlaneMat c s k)ᵀ = givensPlaneMat c s k := by
  ext i j; simp only [transpose_apply, givensPlaneMat, of_apply]
  by_cases hik : i.1 = k <;> by_cases hjk : j.1 = k <;>
    by_cases hik1 : i.1 = k + 1 <;> by_cases hjk1 : j.1 = k + 1
  all_goals simp [hik, hjk, hik1, hjk1, eq_comm]

private lemma givensPlaneMat_mulVec_lt (c s : ℝ) (k : ℕ) (v : Fin (k + 2) → ℝ)
    {i : Fin (k + 2)} (hi : i.1 < k) : (givensPlaneMat c s k *ᵥ v) i = v i := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [givensPlaneMat, show i.1 ≠ k by omega, show i.1 ≠ k + 1 by omega]
  · intro j _ hji; simp [givensPlaneMat, show i.1 ≠ k by omega, show i.1 ≠ k + 1 by omega, hji.symm]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma givensPlaneMat_mulVec_eq_k (c s : ℝ) (k : ℕ) (v : Fin (k + 2) → ℝ) :
    (givensPlaneMat c s k *ᵥ v) ⟨k, by omega⟩ =
      c * v ⟨k, by omega⟩ + s * v ⟨k + 1, by omega⟩ := by
  let ik : Fin (k + 2) := ⟨k, by omega⟩
  let ik1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hne : ik ≠ ik1 := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [ik, ik1] at hv; omega
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ ik),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ik1⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase ik).erase ik1, givensPlaneMat c s k ik x * v x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
      rcases Finset.mem_erase.mp hx0 with ⟨hx0, -⟩
      simp [givensPlaneMat, ik, show x.1 ≠ k from fun h ↦ hx0 (Fin.ext h),
        show x.1 ≠ k + 1 from fun h ↦ hx1 (Fin.ext h), hx0.symm]
  rw [hrest, add_zero]; simp [givensPlaneMat, ik, ik1]

private lemma givensPlaneMat_mulVec_eq_succ (c s : ℝ) (k : ℕ) (v : Fin (k + 2) → ℝ) :
    (givensPlaneMat c s k *ᵥ v) ⟨k + 1, by omega⟩ =
      s * v ⟨k, by omega⟩ - c * v ⟨k + 1, by omega⟩ := by
  let ik : Fin (k + 2) := ⟨k, by omega⟩
  let ik1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hne : ik ≠ ik1 := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [ik, ik1] at hv; omega
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ ik),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ ik1⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase ik).erase ik1, givensPlaneMat c s k ik1 x * v x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
      rcases Finset.mem_erase.mp hx0 with ⟨hx0, -⟩
      simp [givensPlaneMat, ik1, show x.1 ≠ k from fun h ↦ hx0 (Fin.ext h),
        show x.1 ≠ k + 1 from fun h ↦ hx1 (Fin.ext h), hx1.symm]
  rw [hrest, add_zero]; simp [givensPlaneMat, ik, ik1, sub_eq_add_neg]

private lemma givensPlaneMat_mul_self {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (k : ℕ) :
    givensPlaneMat c s k * givensPlaneMat c s k = 1 := by
  ext i j
  change (givensPlaneMat c s k *ᵥ (givensPlaneMat c s k).col j) i = (1 : Matrix _ _ ℝ) i j
  let ik : Fin (k + 2) := ⟨k, by omega⟩
  let ik1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hne : ik ≠ ik1 := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [ik, ik1] at hv; omega
  by_cases hik : i.1 < k
  · rw [givensPlaneMat_mulVec_lt c s k _ hik, col_apply]
    simp [givensPlaneMat, show i.1 ≠ k by omega, show i.1 ≠ k + 1 by omega, Matrix.one_apply]
  · by_cases hik_eq : i.1 = k
    · rw [show i = ik from Fin.ext hik_eq, givensPlaneMat_mulVec_eq_k, col_apply, col_apply]
      by_cases hjk : j.1 = k
      · rw [show j = ik from Fin.ext hjk]; simp [givensPlaneMat, ik]; nlinarith
      · by_cases hjk1 : j.1 = k + 1
        · rw [show j = ik1 from Fin.ext hjk1]; simp [givensPlaneMat, ik, ik1, hne]; ring
        · simp [givensPlaneMat, ik, ik1, hjk, hjk1,
            show ik ≠ j from fun h ↦ hjk (congr_arg Fin.val h.symm),
            show ik1 ≠ j from fun h ↦ hjk1 (congr_arg Fin.val h.symm)]
    · have hi : i = ik1 := Fin.ext (by have hi2 := i.2; dsimp [ik1]; omega)
      rw [hi, givensPlaneMat_mulVec_eq_succ, col_apply, col_apply]
      by_cases hjk : j.1 = k
      · rw [show j = ik from Fin.ext hjk]; simp [givensPlaneMat, ik, ik1, hne.symm]; ring
      · by_cases hjk1 : j.1 = k + 1
        · rw [show j = ik1 from Fin.ext hjk1]; simp [givensPlaneMat, ik1]; nlinarith
        · simp [givensPlaneMat, ik, ik1, hjk, hjk1,
            show ik ≠ j from fun h ↦ hjk (congr_arg Fin.val h.symm),
            show ik1 ≠ j from fun h ↦ hjk1 (congr_arg Fin.val h.symm)]

/-- Block-diagonal `(n + 1) × (n + 1)` embedding placing `M` in the leading `n × n` block and `1`
in the `(n, n)` corner. -/
def givensPadOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then if hj : j.1 < n then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

/-- Definitional unfolding of `givensPadOne`. -/
theorem givensPadOne_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    givensPadOne M = Matrix.of fun i j ↦
      if hi : i.1 < n then if hj : j.1 < n then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := rfl

private def vecSnoc {n : ℕ} (u : Fin n → ℝ) (a : ℝ) : Fin (n + 1) → ℝ :=
  @Fin.snoc n (fun _ ↦ ℝ) u a

@[simp] private lemma vecSnoc_castSucc {n : ℕ} (u : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    vecSnoc u a i.castSucc = u i :=
  @Fin.snoc_castSucc n (fun _ ↦ ℝ) a u i

@[simp] private lemma vecSnoc_last {n : ℕ} (u : Fin n → ℝ) (a : ℝ) :
    vecSnoc u a (Fin.last n) = a :=
  @Fin.snoc_last n (fun _ ↦ ℝ) a u

private lemma givensPadOne_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (givensPadOne M)ᵀ = givensPadOne Mᵀ := by
  ext i j; simp only [transpose_apply, givensPadOne, of_apply]
  by_cases hi : i.1 < n
  · by_cases hj : j.1 < n
    · simp [hi, hj]
    · simp [hi, hj, show j ≠ i from fun h ↦ hj (h ▸ hi)]
  · by_cases hj : j.1 < n
    · simp [hi, hj, show i ≠ j from fun h ↦ hi (h ▸ hj)]
    · simp [hi, hj, eq_comm]

private lemma givensPadOne_mulVec_vecSnoc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) :
    givensPadOne M *ᵥ vecSnoc u a = vecSnoc (M *ᵥ u) a := by
  ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rw [vecSnoc_last, mulVec, dotProduct, Finset.sum_eq_single (Fin.last n)]
    · simp [givensPadOne, vecSnoc_last]
    · intro j _ hjl; simp [givensPadOne, hjl.symm]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [vecSnoc_castSucc, mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hlast : givensPadOne M i₀.castSucc (Fin.last n) = 0 := by simp [givensPadOne, i₀.2]
    rw [hlast, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [givensPadOne, i₀.2, j.2, vecSnoc_castSucc]

private lemma givensPadOne_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    givensPadOne M * givensPadOne N = givensPadOne (M * N) := by
  ext i j
  change (givensPadOne M *ᵥ (givensPadOne N).col j) i = givensPadOne (M * N) i j
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · have hcol : (givensPadOne N).col (Fin.last n) = vecSnoc 0 1 := by
      ext r; refine Fin.lastCases (by simp [givensPadOne]) (fun r₀ ↦ by simp [givensPadOne, r₀.2]) r
    rw [hcol, givensPadOne_mulVec_vecSnoc, mulVec_zero]
    refine Fin.lastCases (by simp [givensPadOne]) (fun i₀ ↦ by simp [givensPadOne, i₀.2]) i
  · have hcol : (givensPadOne N).col j₀.castSucc = vecSnoc (N.col j₀) 0 := by
      ext r; refine Fin.lastCases ?_ (fun r₀ ↦ by simp [givensPadOne, r₀.2, j₀.2]) r
      simp [givensPadOne, (Fin.castSucc_ne_last j₀).symm]
    rw [hcol, givensPadOne_mulVec_vecSnoc]
    refine Fin.lastCases ?_
      (fun i₀ ↦ by simp [givensPadOne, i₀.2, j₀.2, Matrix.mul_apply, mulVec, dotProduct]) i
    simp [givensPadOne, (Fin.castSucc_ne_last j₀).symm]

private lemma givensPadOne_one (n : ℕ) : givensPadOne (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; simp only [givensPadOne, of_apply, Matrix.one_apply]
  by_cases hi : i.1 < n
  · by_cases hj : j.1 < n
    · simp [hi, hj, Fin.ext_iff]
    · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi]

/-- The `(k + 1) × (k + 1)` product of planar Givens reflections reducing `genGkbBidiagMat` to
upper bidiagonal form. -/
noncomputable def givensQMat (α β : ℕ → ℝ) : (k : ℕ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ
  | 0 => 1
  | k + 1 => givensPlaneMat (givensC α β k) (givensS α β k) k * givensPadOne (givensQMat α β k)

/-- Base-case unfolding of `givensQMat` at `0`. -/
@[simp, grind =] theorem givensQMat_zero (α β : ℕ → ℝ) : givensQMat α β 0 = 1 := rfl

/-- Step unfolding of `givensQMat` at `k + 1`. -/
theorem givensQMat_succ (α β : ℕ → ℝ) (k : ℕ) :
    givensQMat α β (k + 1) =
      givensPlaneMat (givensC α β k) (givensS α β k) k * givensPadOne (givensQMat α β k) := rfl

/-- The `k × k` upper bidiagonal QR factor `R_k` with main diagonal `givensRho α β i` and
superdiagonal `givensTheta α β (i + 1)`. -/
noncomputable def givensRMat (α β : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then givensRho α β i.1 else if i.1 + 1 = j.1 then givensTheta α β j.1 else 0

/-- Definitional unfolding of `givensRMat`. -/
theorem givensRMat_def (α β : ℕ → ℝ) (k : ℕ) :
    givensRMat α β k = Matrix.of fun i j ↦
      if i.1 = j.1 then givensRho α β i.1
      else if i.1 + 1 = j.1 then givensTheta α β j.1 else 0 := rfl

/-- Main-diagonal entry `(i, i)` of `givensRMat α β k`. -/
@[simp, grind =] theorem givensRMat_diag (α β : ℕ → ℝ) (k : ℕ) (i : Fin k) :
    givensRMat α β k i i = givensRho α β i.1 := by simp [givensRMat]

/-- Superdiagonal entry `(i, i + 1)` of `givensRMat α β k`. -/
theorem givensRMat_superdiag (α β : ℕ → ℝ) (k i : ℕ) (hi : i + 1 < k) :
    givensRMat α β k ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ = givensTheta α β (i + 1) := by
  simp [givensRMat]

/-- Off-band entries of `givensRMat α β k` vanish. -/
theorem givensRMat_apply_of_ne (α β : ℕ → ℝ) (k : ℕ) {i j : Fin k}
    (hij0 : j.1 ≠ i.1) (hij1 : j.1 ≠ i.1 + 1) :
    givensRMat α β k i j = 0 := by simp [givensRMat, hij0.symm, hij1.symm]

/-- `givensRMat α β k` is upper bidiagonal. -/
theorem isUpperBidiagonal_givensRMat (α β : ℕ → ℝ) (k : ℕ) :
    (givensRMat α β k).IsUpperBidiagonal :=
  fun _ _ hij ↦ givensRMat_apply_of_ne α β k hij.1 hij.2

/-- Identification of `givensRMat` with `Matrix.upperBidiag`. -/
theorem givensRMat_eq_upperBidiag (α β : ℕ → ℝ) (k : ℕ) :
    givensRMat α β k =
      Matrix.upperBidiag (fun i : Fin k ↦ givensRho α β i.1)
        (fun i : Fin (k - 1) ↦ givensTheta α β (i.1 + 1)) := by
  rw [Matrix.upperBidiag_def]
  ext i j; simp only [givensRMat, of_apply]
  split_ifs with h0 h1 <;> [rfl; rw [← h1]; rfl]

/-- Determinant of `givensRMat α β k` equals `∏ i : Fin k, givensRho α β i.1`. -/
@[simp] theorem det_givensRMat (α β : ℕ → ℝ) (k : ℕ) :
    (givensRMat α β k).det = ∏ i : Fin k, givensRho α β i.1 := by
  rw [givensRMat_eq_upperBidiag, Matrix.det_upperBidiag]

/-- When `α i ≠ 0` for all `i < k`, `givensRMat α β k` is invertible (`IsUnit`). -/
theorem isUnit_givensRMat {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    IsUnit (givensRMat α β k) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_givensRMat]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (givensRho_pos β hα i.2).ne'

/-- Projected right-hand side vector `g_k = (φ_1, ..., φ_k)ᵀ` of the Givens QR factorization. -/
noncomputable def givensGVec (α β : ℕ → ℝ) (k : ℕ) : Fin k → ℝ := fun i ↦ givensPhi α β i.1

/-- Definitional unfolding of `givensGVec`. -/
theorem givensGVec_def (α β : ℕ → ℝ) (k : ℕ) :
    givensGVec α β k = fun i ↦ givensPhi α β i.1 := rfl

/-- Coordinate access for `givensGVec`. -/
@[simp, grind =] theorem givensGVec_apply (α β : ℕ → ℝ) (k : ℕ) (i : Fin k) :
    givensGVec α β k i = givensPhi α β i.1 := rfl

/-- Row-orthogonality `givensQMat α β k * (givensQMat α β k)ᵀ = 1` when `∀ i < k, α i ≠ 0`. -/
theorem givensQMat_mul_transpose {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    givensQMat α β k * (givensQMat α β k)ᵀ = 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hPad : givensPadOne (givensQMat α β m) * (givensPadOne (givensQMat α β m))ᵀ = 1 := by
      rw [givensPadOne_transpose, givensPadOne_mul,
        ih (fun i hi ↦ hα i (Nat.lt_succ_of_lt hi)), givensPadOne_one]
    have hPlane : givensPlaneMat (givensC α β m) (givensS α β m) m *
        (givensPlaneMat (givensC α β m) (givensS α β m) m)ᵀ = 1 := by
      rw [givensPlaneMat_transpose]
      exact givensPlaneMat_mul_self (givensC_sq_add_givensS_sq β hα (Nat.lt_succ_self m)) m
    rw [givensQMat_succ, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (givensPadOne (givensQMat α β m)), hPad, Matrix.one_mul, hPlane]

/-- Column-orthogonality `(givensQMat α β k)ᵀ * givensQMat α β k = 1` when `∀ i < k, α i ≠ 0`. -/
theorem transpose_mul_givensQMat {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    (givensQMat α β k)ᵀ * givensQMat α β k = 1 :=
  mul_eq_one_comm.mp (givensQMat_mul_transpose hα)

private lemma givensQMat_mulVec_single_last (α β : ℕ → ℝ) (k : ℕ) :
    givensQMat α β k *ᵥ Pi.single (Fin.last k) 1 =
      match k with
      | 0 => Pi.single 0 1
      | m + 1 => fun i ↦
          if i.1 = m then givensS α β m else if i.1 = m + 1 then -givensC α β m else 0 := by
  cases k with
  | zero => rw [givensQMat_zero, one_mulVec]; rfl
  | succ m =>
    have hsnoc : Pi.single (Fin.last (m + 1)) (1 : ℝ) = vecSnoc 0 1 := by
      ext i; refine Fin.lastCases (by simp) (fun i₀ ↦ by simp [Fin.castSucc_ne_last]) i
    rw [givensQMat_succ, ← mulVec_mulVec, hsnoc, givensPadOne_mulVec_vecSnoc, mulVec_zero]
    ext i
    by_cases him : i.1 < m
    · rw [givensPlaneMat_mulVec_lt _ _ m _ him,
        show vecSnoc (0 : Fin (m + 1) → ℝ) 1 i = 0 from
          vecSnoc_castSucc 0 1 ⟨i.1, by omega⟩]
      simp [show i.1 ≠ m by omega, show i.1 ≠ m + 1 by omega]
    · by_cases heq : i.1 = m
      · rw [show i = ⟨m, by omega⟩ from Fin.ext heq, givensPlaneMat_mulVec_eq_k,
          show vecSnoc (0 : Fin (m + 1) → ℝ) 1 ⟨m, by omega⟩ = 0 from
            vecSnoc_castSucc 0 1 ⟨m, Nat.lt_succ_self m⟩,
          show vecSnoc (0 : Fin (m + 1) → ℝ) 1 ⟨m + 1, by omega⟩ = 1 from vecSnoc_last 0 1]; simp
      · have hi_eq : i.1 = m + 1 := by have hi2 := i.2; omega
        rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi_eq, givensPlaneMat_mulVec_eq_succ,
          show vecSnoc (0 : Fin (m + 1) → ℝ) 1 ⟨m, by omega⟩ = 0 from
            vecSnoc_castSucc 0 1 ⟨m, Nat.lt_succ_self m⟩,
          show vecSnoc (0 : Fin (m + 1) → ℝ) 1 ⟨m + 1, by omega⟩ = 1 from vecSnoc_last 0 1]; simp

/-- Action of `givensQMat α β k` on the right-hand vector `β 0 • Pi.single 0 1`, yielding
`@Fin.snoc k (fun _ ↦ ℝ) (givensGVec α β k) (givensPhiBar α β k)`. -/
theorem givensQMat_mulVec_smul_single_zero (α β : ℕ → ℝ) (k : ℕ) :
    givensQMat α β k *ᵥ (β 0 • Pi.single (0 : Fin (k + 1)) (1 : ℝ)) =
      @Fin.snoc k (fun _ ↦ ℝ) (givensGVec α β k) (givensPhiBar α β k) := by
  change _ = vecSnoc (givensGVec α β k) (givensPhiBar α β k)
  induction k with
  | zero =>
    ext i; fin_cases i; rw [givensQMat_zero, one_mulVec]
    simpa using (vecSnoc_last (givensGVec α β 0) (givensPhiBar α β 0)).symm
  | succ m ih =>
    have hsnoc0 : (β 0 • Pi.single (0 : Fin (m + 2)) (1 : ℝ)) =
        vecSnoc (β 0 • Pi.single (0 : Fin (m + 1)) (1 : ℝ)) 0 := by
      ext i; refine Fin.lastCases (by simp [Fin.last_pos.ne'])
        (fun i₀ ↦ by simp [Pi.single_apply, Fin.castSucc_eq_zero_iff]) i
    rw [givensQMat_succ, ← mulVec_mulVec, hsnoc0, givensPadOne_mulVec_vecSnoc, ih]
    set w := vecSnoc (vecSnoc (givensGVec α β m) (givensPhiBar α β m)) 0
    have hw_m : w ⟨m, by omega⟩ = givensPhiBar α β m :=
      (vecSnoc_castSucc _ 0 (Fin.last m)).trans (vecSnoc_last _ _)
    have hw_m1 : w ⟨m + 1, by omega⟩ = 0 := vecSnoc_last _ 0
    ext i
    by_cases him : i.1 < m
    · rw [givensPlaneMat_mulVec_lt _ _ m _ him]
      exact ((vecSnoc_castSucc _ 0 ⟨i.1, by omega⟩).trans
        (vecSnoc_castSucc (givensGVec α β m) (givensPhiBar α β m) ⟨i.1, him⟩)).trans
        (vecSnoc_castSucc (givensGVec α β (m + 1)) (givensPhiBar α β (m + 1)) ⟨i.1, by omega⟩).symm
    · by_cases heq : i.1 = m
      · rw [show i = ⟨m, by omega⟩ from Fin.ext heq, givensPlaneMat_mulVec_eq_k, hw_m, hw_m1,
          mul_zero, add_zero, ← givensPhi_def]
        exact (vecSnoc_castSucc (givensGVec α β (m + 1)) (givensPhiBar α β (m + 1))
          ⟨m, Nat.lt_succ_self m⟩).symm
      · have hi_eq : i.1 = m + 1 := by have hi2 := i.2; omega
        rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi_eq, givensPlaneMat_mulVec_eq_succ,
          hw_m, hw_m1, mul_zero, sub_zero, ← givensPhiBar_succ]
        exact (vecSnoc_last (givensGVec α β (m + 1)) (givensPhiBar α β (m + 1))).symm

/-- Exact Givens QR bidiagonal reduction: multiplying `genGkbBidiagMat` on the left by
`givensQMat α β k` yields `givensRMat α β k` in the top `k` rows and `0` in row `k`. -/
theorem givensQMat_mul_genGkbBidiagMat (α β : ℕ → ℝ) (k : ℕ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    givensQMat α β k * B_k =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦
        if hi : i.1 < k then givensRMat α β k ⟨i.1, hi⟩ j else 0 := by
  induction k with
  | zero => intro B_0; ext i j; exact Fin.elim0 j
  | succ m ih =>
    intro B_succ
    let B_m := genGkbBidiagMat (fun j : Fin m ↦ α j.1) (fun j : Fin m ↦ β (j.1 + 1))
    ext i j
    change (givensQMat α β (m + 1) *ᵥ B_succ.col j) i = _
    refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · have hcol : B_succ.col (Fin.last m) =
          vecSnoc (α m • Pi.single (Fin.last m) (1 : ℝ)) (β (m + 1)) := by
        ext r; refine Fin.lastCases (by simp [B_succ, genGkbBidiagMat]) (fun r₀ ↦ ?_) r
        refine Fin.lastCases (by simp [B_succ, genGkbBidiagMat]) (fun r₁ ↦ ?_) r₀
        simp [B_succ, genGkbBidiagMat, show r₁.1 ≠ m by omega, show r₁.1 ≠ m + 1 by omega,
          Fin.castSucc_ne_last r₁]
      rw [givensQMat_succ, ← mulVec_mulVec, hcol, givensPadOne_mulVec_vecSnoc, mulVec_smul]
      set u := vecSnoc (α m • (givensQMat α β m *ᵥ Pi.single (Fin.last m) 1)) (β (m + 1))
      have hu_m : u ⟨m, by omega⟩ = givensRhoBar α β m := by
        rw [show u ⟨m, by omega⟩ =
            (α m • (givensQMat α β m *ᵥ Pi.single (Fin.last m) 1)) (Fin.last m) from
          vecSnoc_castSucc _ (β (m + 1)) (Fin.last m),
          Pi.smul_apply, givensQMat_mulVec_single_last]
        cases m with
        | zero => simp
        | succ p =>
          change α (p + 1) * (if p + 1 = p then _ else if p + 1 = p + 1 then _ else _) = _
          simp [givensRhoBar_succ, mul_comm]
      have hu_m1 : u ⟨m + 1, by omega⟩ = β (m + 1) := vecSnoc_last _ _
      by_cases him : i.1 < m
      · rw [givensPlaneMat_mulVec_lt _ _ m _ him]
        cases m with
        | zero => omega
        | succ p =>
          rw [show u i = α (p + 1) *
              (givensQMat α β (p + 1) *ᵥ Pi.single (Fin.last (p + 1)) 1) ⟨i.1, by omega⟩ from
            vecSnoc_castSucc _ _ ⟨i.1, by omega⟩, givensQMat_mulVec_single_last]
          have hlt2 : i.1 < p + 1 + 1 := by omega
          rw [of_apply, dite_eq_left hlt2]
          by_cases hip : i.1 = p
          · simp [hip, givensRMat, givensTheta_succ, mul_comm]
          · simp [hip, show i.1 ≠ p + 1 by omega, givensRMat]
      · by_cases heq : i.1 = m
        · rw [show i = ⟨m, by omega⟩ from Fin.ext heq, givensPlaneMat_mulVec_eq_k, hu_m, hu_m1,
            givensC_mul_rhoBar_add_givensS_mul_beta]; simp [givensRMat]
        · have hi_eq : i.1 = m + 1 := by have hi2 := i.2; omega
          rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi_eq, givensPlaneMat_mulVec_eq_succ,
            hu_m, hu_m1, givensS_mul_rhoBar_sub_givensC_mul_beta]; simp
    · have hj0_lt := j₀.2
      have hcol : B_succ.col j₀.castSucc = vecSnoc (B_m.col j₀) 0 := by
        ext r; refine Fin.lastCases ?_ (fun r₀ ↦ by simp [B_succ, B_m, genGkbBidiagMat]) r
        simp [B_succ, genGkbBidiagMat, show m + 1 ≠ j₀.1 by omega, show m ≠ j₀.1 by omega]
      have hih_col : givensQMat α β m *ᵥ B_m.col j₀ = vecSnoc ((givensRMat α β m).col j₀) 0 := by
        ext r
        have hm : (givensQMat α β m * B_m) r j₀ =
            if hr : r.1 < m then givensRMat α β m ⟨r.1, hr⟩ j₀ else 0 :=
          congr_arg (fun M ↦ M r j₀) ih
        change (givensQMat α β m * B_m) r j₀ = _
        rw [hm]; refine Fin.lastCases (by simp) (fun r₀ ↦ by simp [r₀.2]) r
      rw [givensQMat_succ, ← mulVec_mulVec, hcol, givensPadOne_mulVec_vecSnoc, hih_col]
      set u := vecSnoc (vecSnoc ((givensRMat α β m).col j₀) 0) 0
      have hu_m : u ⟨m, by omega⟩ = 0 :=
        (vecSnoc_castSucc _ 0 (Fin.last m)).trans (vecSnoc_last _ 0)
      have hu_m1 : u ⟨m + 1, by omega⟩ = 0 := vecSnoc_last _ 0
      by_cases him : i.1 < m
      · rw [givensPlaneMat_mulVec_lt _ _ m _ him,
          show u i = givensRMat α β m ⟨i.1, him⟩ j₀ from
            (vecSnoc_castSucc _ 0 ⟨i.1, by omega⟩).trans
              (vecSnoc_castSucc ((givensRMat α β m).col j₀) 0 ⟨i.1, him⟩),
          of_apply, dite_eq_left (show i.1 < m + 1 by omega)]
        simp [givensRMat]
      · by_cases heq : i.1 = m
        · rw [show i = ⟨m, by omega⟩ from Fin.ext heq, givensPlaneMat_mulVec_eq_k, hu_m, hu_m1]
          simp [givensRMat, show m ≠ j₀.1 by omega, show m + 1 ≠ j₀.1 by omega]
        · have hi_eq : i.1 = m + 1 := by have hi2 := i.2; omega
          rw [show i = ⟨m + 1, by omega⟩ from Fin.ext hi_eq, givensPlaneMat_mulVec_eq_succ,
            hu_m, hu_m1]; simp

/-- Vector form of the Givens QR bidiagonal reduction: for every `y : Fin k → ℝ`,
`givensQMat α β k *ᵥ (B_k *ᵥ y) = @Fin.snoc k (fun _ ↦ ℝ) (givensRMat α β k *ᵥ y) 0`. -/
theorem givensQMat_mulVec_genGkbBidiagMat_mulVec (α β : ℕ → ℝ) (k : ℕ) (y : Fin k → ℝ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    givensQMat α β k *ᵥ (B_k *ᵥ y) =
      @Fin.snoc k (fun _ ↦ ℝ) (givensRMat α β k *ᵥ y) 0 := by
  intro B_k; rw [mulVec_mulVec, givensQMat_mul_genGkbBidiagMat]
  change _ = vecSnoc (givensRMat α β k *ᵥ y) 0
  ext i; refine Fin.lastCases (by simp [mulVec, dotProduct])
    (fun i₀ ↦ by simp [i₀.2, mulVec, dotProduct]) i

private lemma norm_toLp_two_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_two_orth_mulVec_sq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hdot : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := fun u ↦ by
    rw [norm_toLp_two_sq]; simp [dotProduct, sq]
  rw [hdot, hdot, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm (Qᵀ *ᵥ (Q *ᵥ v)) v,
    mulVec_mulVec, hQ, one_mulVec, dotProduct_comm]

/-- Pythagorean Givens QR residual identity: when `α i ≠ 0` for all `i < k`,
`‖B_k *ᵥ y - β 0 • e_0‖_2 ^ 2 = ‖R_k *ᵥ y - g_k‖_2 ^ 2 + φ̄_k ^ 2`. -/
theorem norm_genGkbBidiagMat_mulVec_sub_sq {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0)
    (y : Fin k → ℝ) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    ‖WithLp.toLp 2 (B_k *ᵥ y - β 0 • Pi.single 0 1)‖ ^ 2 =
      ‖WithLp.toLp 2 (givensRMat α β k *ᵥ y - givensGVec α β k)‖ ^ 2 +
        givensPhiBar α β k ^ 2 := by
  intro B_k
  rw [← norm_toLp_two_orth_mulVec_sq (transpose_mul_givensQMat hα), mulVec_sub,
    givensQMat_mulVec_genGkbBidiagMat_mulVec, givensQMat_mulVec_smul_single_zero,
    norm_toLp_two_sq, Fin.sum_univ_castSucc, norm_toLp_two_sq]
  change (∑ i : Fin k, (vecSnoc (givensRMat α β k *ᵥ y) 0 i.castSucc -
      vecSnoc (givensGVec α β k) (givensPhiBar α β k) i.castSucc) ^ 2) +
    (vecSnoc (givensRMat α β k *ᵥ y) 0 (Fin.last k) -
      vecSnoc (givensGVec α β k) (givensPhiBar α β k) (Fin.last k)) ^ 2 = _
  simp only [vecSnoc_castSucc, vecSnoc_last, Pi.sub_apply, zero_sub, neg_sq]

/-- Unique minimizer property of `y_k := (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k` for the
projected Euclidean least-squares problem `min_y ‖B_k *ᵥ y - β 0 • e_0‖_2`. -/
theorem givens_leastSquares_sol_unique {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    let y_k := (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k
    (∀ y : Fin k → ℝ, ‖WithLp.toLp 2 (B_k *ᵥ y_k - β 0 • Pi.single 0 1)‖ ≤
      ‖WithLp.toLp 2 (B_k *ᵥ y - β 0 • Pi.single 0 1)‖) ∧
      ∀ y : Fin k → ℝ, (∀ z : Fin k → ℝ, ‖WithLp.toLp 2 (B_k *ᵥ y - β 0 • Pi.single 0 1)‖ ≤
        ‖WithLp.toLp 2 (B_k *ᵥ z - β 0 • Pi.single 0 1)‖) → y = y_k := by
  intro B_k y_k
  have hRdet : IsUnit (givensRMat α β k).det := (isUnit_iff_isUnit_det _).mp (isUnit_givensRMat hα)
  have hRy : givensRMat α β k *ᵥ y_k = givensGVec α β k := by
    dsimp [y_k]; rw [mulVec_mulVec, mul_nonsing_inv _ hRdet, one_mulVec]
  have hy_sq : ‖WithLp.toLp 2 (B_k *ᵥ y_k - β 0 • Pi.single 0 1)‖ ^ 2 = givensPhiBar α β k ^ 2 := by
    rw [norm_genGkbBidiagMat_mulVec_sub_sq hα y_k, hRy, sub_self, WithLp.toLp_zero, norm_zero,
      zero_pow two_ne_zero, zero_add]
  refine ⟨fun y ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_, fun y hmin ↦ ?_⟩
  · rw [hy_sq, norm_genGkbBidiagMat_mulVec_sub_sq hα y]; exact le_add_of_nonneg_left (sq_nonneg _)
  · have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mpr (hmin y_k)
    rw [hy_sq, norm_genGkbBidiagMat_mulVec_sub_sq hα y] at hle
    have hzero : givensRMat α β k *ᵥ y = givensGVec α β k :=
      sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp
        (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))))
    rw [← one_mulVec y, ← nonsing_inv_mul _ hRdet, ← mulVec_mulVec, hzero]

/-- Equivalence between the QR-backsolved vector `(givensRMat α β k)⁻¹ *ᵥ givensGVec α β k`, the
Moore–Penrose solution `B_k.pinv *ᵥ (β 0 • Pi.single 0 1)`, and the normal-equation solution
`(B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β 0 • Pi.single 0 1))`. -/
theorem givens_sol_eq_pinv_and_normal {α β : ℕ → ℝ} {k : ℕ} (hα : ∀ i < k, α i ≠ 0) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k = B_k.pinv *ᵥ (β 0 • Pi.single 0 1) ∧
      B_k.pinv *ᵥ (β 0 • Pi.single 0 1) = (B_kᵀ * B_k)⁻¹ *ᵥ (B_kᵀ *ᵥ (β 0 • Pi.single 0 1)) := by
  intro B_k
  have hpinv_eq : B_k.pinv = (B_kᵀ * B_k)⁻¹ * B_kᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      pinv_eq_of_mulVec_injective (mulVec_genGkbBidiagMat_injective fun j ↦ hα j.1 j.2)
  refine ⟨?_, by rw [hpinv_eq, mulVec_mulVec]⟩
  let b : Fin (k + 1) → ℝ := β 0 • Pi.single 0 1
  exact (((givens_leastSquares_sol_unique hα).2 (B_k.pinv *ᵥ b) fun z ↦
    isLeastSquaresSol_pinv B_k (WithLp.toLp 2 b) (WithLp.toLp 2 z))).symm

/-- Exact Euclidean residual norm formula `‖B_k *ᵥ y_k - β 0 • e_0‖_2 = givensPhiBar α β k` when
`α i ≠ 0` (`i < k`) and `β` is nonnegative. -/
theorem norm_genGkbBidiagMat_residual_eq_givensPhiBar {α β : ℕ → ℝ} {k : ℕ}
    (hα : ∀ i < k, α i ≠ 0) (hβ0 : 0 ≤ β 0) (hβ : ∀ i < k, 0 ≤ β (i + 1)) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    let y_k := (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k
    ‖WithLp.toLp 2 (B_k *ᵥ y_k - β 0 • Pi.single 0 1)‖ = givensPhiBar α β k := by
  intro B_k y_k
  have hRdet : IsUnit (givensRMat α β k).det := (isUnit_iff_isUnit_det _).mp (isUnit_givensRMat hα)
  have hRy : givensRMat α β k *ᵥ y_k = givensGVec α β k := by
    dsimp [y_k]; rw [mulVec_mulVec, mul_nonsing_inv _ hRdet, one_mulVec]
  have hsq : ‖WithLp.toLp 2 (B_k *ᵥ y_k - β 0 • Pi.single 0 1)‖ ^ 2 = givensPhiBar α β k ^ 2 := by
    rw [norm_genGkbBidiagMat_mulVec_sub_sq hα y_k, hRy, sub_self, WithLp.toLp_zero, norm_zero,
      zero_pow two_ne_zero, zero_add]
  have h1 := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (givensPhiBar_nonneg α hβ0 hβ)] at h1

/-- Diagonal factor `D_k = diag(ρ_0, ..., ρ_{k-1})` of `givensRMat α β k`. -/
noncomputable def givensDMat (α β : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ givensRho α β i.1

/-- Definitional unfolding of `givensDMat`. -/
theorem givensDMat_def (α β : ℕ → ℝ) (k : ℕ) :
    givensDMat α β k = Matrix.diagonal fun i ↦ givensRho α β i.1 := rfl

/-- Unit upper bidiagonal factor `R̄_k` of `givensRMat α β k` with `1` on the main diagonal and
`θ_{i+1} / ρ_i` on the superdiagonal. -/
noncomputable def givensRBarMat (α β : ℕ → ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 else if i.1 + 1 = j.1 then givensTheta α β j.1 / givensRho α β i.1 else 0

/-- Definitional unfolding of `givensRBarMat`. -/
theorem givensRBarMat_def (α β : ℕ → ℝ) (k : ℕ) :
    givensRBarMat α β k = Matrix.of fun i j ↦
      if i.1 = j.1 then 1
      else if i.1 + 1 = j.1 then givensTheta α β j.1 / givensRho α β i.1 else 0 := rfl

/-- `givensRBarMat α β k` has determinant `1` and is unconditionally invertible. -/
theorem isUnit_givensRBarMat (α β : ℕ → ℝ) (k : ℕ) : IsUnit (givensRBarMat α β k) := by
  have htri : (givensRBarMat α β k).IsUpperTriangular := fun i j hij ↦ by
    have hij_lt : j.1 < i.1 := hij
    simp [givensRBarMat, show i.1 ≠ j.1 by omega, show i.1 + 1 ≠ j.1 by omega]
  rw [Matrix.isUnit_iff_isUnit_det, det_of_isUpperTriangular htri]; simp [givensRBarMat]

/-- Factorization `givensRMat α β k = givensDMat α β k * givensRBarMat α β k` when
`∀ i < k, α i ≠ 0`. -/
theorem givensRMat_eq_givensDMat_mul_givensRBarMat {α β : ℕ → ℝ} {k : ℕ}
    (hα : ∀ i < k, α i ≠ 0) :
    givensRMat α β k = givensDMat α β k * givensRBarMat α β k := by
  ext i j
  rw [givensDMat, diagonal_mul, givensRMat, givensRBarMat, of_apply, of_apply]
  split_ifs with h0 h1 <;> [ring; exact (mul_div_cancel₀ _ (givensRho_pos β hα i.2).ne').symm; ring]

/-- Recursive LSQR-style search direction vectors `w_i` (`w_0 = v 0`,
`w_{i+1} = v (i + 1) - (θ_{i+1} / ρ_i) • w_i`). -/
noncomputable def givensDir {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) : ℕ → VType
  | 0 => v 0
  | i + 1 => v (i + 1) - (givensTheta α β (i + 1) / givensRho α β i) • givensDir v α β i

/-- Recursive LSQR-style approximate solution iterates `x_k` (`x_0 = 0`,
`x_{i+1} = x_i + (φ_i / ρ_i) • w_i`). -/
noncomputable def givensSol {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) : ℕ → VType
  | 0 => 0
  | i + 1 => givensSol v α β i + (givensPhi α β i / givensRho α β i) • givensDir v α β i

/-- Base-case unfolding of `givensDir` at `0`. -/
@[simp, grind =] theorem givensDir_zero {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) : givensDir v α β 0 = v 0 := rfl

/-- Step recurrence for `givensDir` at `i + 1`. -/
@[simp, grind =] theorem givensDir_succ {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) (i : ℕ) :
    givensDir v α β (i + 1) =
      v (i + 1) - (givensTheta α β (i + 1) / givensRho α β i) • givensDir v α β i := rfl

/-- Base-case unfolding of `givensSol` at `0`. -/
@[simp, grind =] theorem givensSol_zero {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) : givensSol v α β 0 = 0 := rfl

/-- Step recurrence for `givensSol` at `i + 1`. -/
@[simp, grind =] theorem givensSol_succ {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) (i : ℕ) :
    givensSol v α β (i + 1) =
      givensSol v α β i + (givensPhi α β i / givensRho α β i) • givensDir v α β i := rfl

/-- Any `ℝ`-linear map commutes with the recursive direction update `givensDir`. -/
theorem map_givensDir {VType WType : Type*} [AddCommGroup VType] [Module ℝ VType]
    [AddCommGroup WType] [Module ℝ WType] (f : VType →ₗ[ℝ] WType) (v : ℕ → VType)
    (α β : ℕ → ℝ) (i : ℕ) : f (givensDir v α β i) = givensDir (f ∘ v) α β i := by
  induction i with
  | zero => rfl
  | succ m ih => simp [givensDir_succ, map_sub, map_smul, ih]

/-- Any `ℝ`-linear map commutes with the recursive solution update `givensSol`. -/
theorem map_givensSol {VType WType : Type*} [AddCommGroup VType] [Module ℝ VType]
    [AddCommGroup WType] [Module ℝ WType] (f : VType →ₗ[ℝ] WType) (v : ℕ → VType)
    (α β : ℕ → ℝ) (k : ℕ) : f (givensSol v α β k) = givensSol (f ∘ v) α β k := by
  induction k with
  | zero => exact map_zero f
  | succ m ih => simp [givensSol_succ, map_add, map_smul, ih, map_givensDir]

/-- Matrix-vector multiplication commutes with `givensDir`. -/
theorem mulVec_givensDir {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin n → ℝ)
    (α β : ℕ → ℝ) (i : ℕ) : M *ᵥ givensDir v α β i = givensDir (fun j ↦ M *ᵥ v j) α β i :=
  map_givensDir M.mulVecLin v α β i

/-- Matrix-vector multiplication commutes with `givensSol`. -/
theorem mulVec_givensSol {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : ℕ → Fin n → ℝ)
    (α β : ℕ → ℝ) (k : ℕ) : M *ᵥ givensSol v α β k = givensSol (fun j ↦ M *ᵥ v j) α β k :=
  map_givensSol M.mulVecLin v α β k

private lemma givensSol_eq_sum {VType : Type*} [AddCommGroup VType] [Module ℝ VType]
    (v : ℕ → VType) (α β : ℕ → ℝ) (k : ℕ) :
    givensSol v α β k =
      ∑ j : Fin k, (givensPhi α β j.1 / givensRho α β j.1) • givensDir v α β j.1 := by
  induction k with
  | zero => simp
  | succ m ih => rw [givensSol_succ, ih, Fin.sum_univ_castSucc]; rfl

/-- Equivalence between the step-by-step LSQR update `givensSol v α β k` and the direct projected
least-squares formula `V_k *ᵥ ((givensRMat α β k)⁻¹ *ᵥ givensGVec α β k)` (as well as the factored
form `(V_k * (givensRBarMat α β k)⁻¹) *ᵥ ((givensDMat α β k)⁻¹ *ᵥ givensGVec α β k)`). -/
theorem givensSol_eq_mulVec_inv_givensRMat {n k : ℕ} (V_k : Matrix (Fin n) (Fin k) ℝ)
    (v : ℕ → Fin n → ℝ) (hV : ∀ i : Fin k, V_k.col i = v i.1) {α β : ℕ → ℝ}
    (hα : ∀ i < k, α i ≠ 0) :
    givensSol v α β k = V_k *ᵥ ((givensRMat α β k)⁻¹ *ᵥ givensGVec α β k) ∧
      givensSol v α β k =
        (V_k * (givensRBarMat α β k)⁻¹) *ᵥ ((givensDMat α β k)⁻¹ *ᵥ givensGVec α β k) := by
  let W_k : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun r j ↦ givensDir v α β j.1 r
  have hWR : W_k * givensRBarMat α β k = V_k := by
    ext r j
    have hvj : V_k r j = v j.1 r := congr_fun (hV j) r
    rw [hvj, Matrix.mul_apply]
    rcases eq_or_ne j.1 0 with hj0 | hj_pos
    · rw [Finset.sum_eq_single j]
      · simp [W_k, givensRBarMat, hj0]
      · intro s _ hsj
        simp [givensRBarMat, show s.1 ≠ j.1 from fun h ↦ hsj (Fin.ext h),
          show s.1 + 1 ≠ j.1 by omega]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
      let jp : Fin k := ⟨p, by omega⟩
      have hpj : jp ≠ j := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [jp] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jp),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpj.symm, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase jp).erase j,
          W_k r x * givensRBarMat α β k x j = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hxj, hxp⟩
          rcases Finset.mem_erase.mp hxp with ⟨hxp, -⟩
          simp [givensRBarMat, show x.1 ≠ j.1 from fun h ↦ hxj (Fin.ext h),
            show x.1 + 1 ≠ j.1 from fun h ↦ hxp (Fin.ext (by dsimp [jp]; omega))]
      rw [hrest, add_zero]
      have hjp0 : jp.1 ≠ j.1 := by dsimp [jp]; omega
      have hjp1 : jp.1 + 1 = j.1 := by dsimp [jp]; omega
      simp only [W_k, of_apply, givensRBarMat, hjp0, ↓reduceIte, hjp1]
      have hdir := congr_fun (givensDir_succ v α β p) r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, jp, hp] at hdir ⊢; linarith
  have hRBar_det : IsUnit (givensRBarMat α β k).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_givensRBarMat α β k)
  have hW_eq : W_k = V_k * (givensRBarMat α β k)⁻¹ := by
    rw [← hWR, Matrix.mul_assoc, mul_nonsing_inv _ hRBar_det, Matrix.mul_one]
  let u : Fin k → ℝ := fun j ↦ givensPhi α β j.1 / givensRho α β j.1
  have hSol_W : givensSol v α β k = W_k *ᵥ u := by
    rw [givensSol_eq_sum]; ext r; simp [W_k, u, mulVec, dotProduct, mul_comm]
  have hD_inv : (givensDMat α β k)⁻¹ = Matrix.diagonal fun i ↦ (givensRho α β i.1)⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [givensDMat_def, diagonal_mul_diagonal, ← diagonal_one]
    exact congr_arg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (givensRho_pos β hα i.2).ne')
  have hDu : (givensDMat α β k)⁻¹ *ᵥ givensGVec α β k = u := by
    rw [hD_inv]; ext j; simp [mulVec_diagonal, givensGVec, u, div_eq_inv_mul]
  have hR_det : IsUnit (givensRMat α β k).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_givensRMat hα)
  have hRz : givensRMat α β k *ᵥ ((givensRBarMat α β k)⁻¹ *ᵥ u) = givensGVec α β k := by
    calc givensRMat α β k *ᵥ ((givensRBarMat α β k)⁻¹ *ᵥ u)
        = givensDMat α β k *ᵥ ((givensRBarMat α β k * (givensRBarMat α β k)⁻¹) *ᵥ u) := by
          rw [givensRMat_eq_givensDMat_mul_givensRBarMat hα, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = givensDMat α β k *ᵥ u := by rw [mul_nonsing_inv _ hRBar_det, one_mulVec]
      _ = givensGVec α β k := by
          ext j; simp [givensDMat, mulVec_diagonal, u, givensGVec,
            mul_div_cancel₀ _ (givensRho_pos β hα j.2).ne']
  have hz_eq : (givensRBarMat α β k)⁻¹ *ᵥ u = (givensRMat α β k)⁻¹ *ᵥ givensGVec α β k := by
    rw [← hRz, mulVec_mulVec, nonsing_inv_mul _ hR_det, one_mulVec]
  exact ⟨by rw [hSol_W, hW_eq, ← mulVec_mulVec, hz_eq], by rw [hSol_W, hW_eq, hDu]⟩

/-! ### 3. Normalized Characteristic Polynomial & Rank-Deficient PSD Lanczos CG Identity -/

/-- The normalized characteristic polynomial `(T.charpoly.eval 0)⁻¹ • T.charpoly` of a `k × k` real
matrix `T`. -/
noncomputable def normCharpoly {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) : Polynomial ℝ :=
  (T.charpoly.eval 0)⁻¹ • T.charpoly

/-- Definitional unfolding of `normCharpoly`. -/
theorem normCharpoly_def {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    normCharpoly T = (T.charpoly.eval 0)⁻¹ • T.charpoly := rfl

/-- For an invertible matrix `T`, `T.charpoly.eval 0 ≠ 0`. -/
theorem charpoly_eval_zero_ne_zero {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsUnit T) :
    T.charpoly.eval 0 ≠ 0 := by
  have hdet : T.det ≠ 0 := isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det T).mp hT)
  rw [Matrix.eval_charpoly, map_zero, zero_sub, det_neg, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) hdet

/-- For an invertible matrix `T`, `(normCharpoly T).eval 0 = 1`. -/
@[simp, grind =] theorem normCharpoly_eval_zero {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ}
    (hT : IsUnit T) : (normCharpoly T).eval 0 = 1 := by
  rw [normCharpoly_def, Polynomial.eval_smul, smul_eq_mul]
  exact inv_mul_cancel₀ (charpoly_eval_zero_ne_zero hT)

/-- For an invertible `k × k` matrix `T`, `normCharpoly T ∈ Polynomial.residualPolySet ℝ k`. -/
theorem normCharpoly_mem_residualPolySet {k : ℕ} {T : Matrix (Fin k) (Fin k) ℝ} (hT : IsUnit T) :
    normCharpoly T ∈ Polynomial.residualPolySet ℝ k := by
  rw [Polynomial.mem_residualPolySet_iff]
  refine ⟨Polynomial.mem_degreeLE.mpr ?_, normCharpoly_eval_zero hT⟩
  rw [normCharpoly_def]
  refine (Polynomial.degree_smul_le _ _).trans ?_
  rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]

/-- Cayley–Hamilton annihilation for `normCharpoly`: `Polynomial.aeval T (normCharpoly T) = 0`. -/
@[simp, grind =] theorem aeval_self_normCharpoly {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    Polynomial.aeval T (normCharpoly T) = 0 := by
  rw [normCharpoly_def, map_smul, Matrix.aeval_self_charpoly, smul_zero]

/-- Eigenvalue product expansion of `normCharpoly T`: if `T = P * diagonal d * Pᵀ` with orthogonal
`P` (`Pᵀ * P = 1`) and `∀ j, d j ≠ 0`, then `(normCharpoly T).eval θ = ∏ j, (d j - θ) / d j`. -/
theorem normCharpoly_eval_eq_prod {k : ℕ} {T P : Matrix (Fin k) (Fin k) ℝ} {d : Fin k → ℝ}
    (hT : T = P * Matrix.diagonal d * Pᵀ) (hP : Pᵀ * P = 1) (hd : ∀ j : Fin k, d j ≠ 0)
    (θ : ℝ) : (normCharpoly T).eval θ = ∏ j : Fin k, (d j - θ) / d j := by
  have hchar : T.charpoly = ∏ j : Fin k, (X - C (d j)) := by
    rw [hT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have heval : ∀ x : ℝ, T.charpoly.eval x = ∏ j : Fin k, (x - d j) := fun x ↦ by
    rw [hchar, Polynomial.eval_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp
  rw [normCharpoly_def, Polynomial.eval_smul, smul_eq_mul, heval 0, heval θ,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdj := hd j; field_simp [hdj]; ring

private lemma tridiag_pow_single_zero_eq_zero {k : ℕ} (hk : 0 < k)
    {T : Matrix (Fin k) (Fin k) ℝ} (hTsymm : T.IsSymm)
    (hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T i j = 0) :
    ∀ m : ℕ, ∀ r : Fin k, m < r.1 → ((T ^ m) *ᵥ Pi.single ⟨0, hk⟩ 1) r = 0
  | 0, r, hr => by rw [pow_zero, one_mulVec, Pi.single_eq_of_ne (fun h ↦ by simp [h] at hr)]
  | m + 1, r, hr => by
    rw [pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsr : s.1 + 1 < r.1
    · rw [← hTsymm.apply, hTtri s r hsr, zero_mul]
    · rw [tridiag_pow_single_zero_eq_zero hk hTsymm hTtri m s (by omega), mul_zero]

private lemma lanczos_aeval_mulVec_single_zero {n k : ℕ} (hk : 0 < k)
    {C : Matrix (Fin n) (Fin n) ℝ} {Q_k : Matrix (Fin n) (Fin k) ℝ}
    {T_k : Matrix (Fin k) (Fin k) ℝ} (hTsymm : T_k.IsSymm)
    (hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0)
    {qNext : Fin n → ℝ} {δNext : ℝ}
    (hLanc : C * Q_k =
      Q_k * T_k + δNext • Matrix.vecMulVec qNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1))
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLT ℝ k) :
    (Polynomial.aeval C q) *ᵥ (Q_k *ᵥ Pi.single ⟨0, hk⟩ 1) =
      Q_k *ᵥ ((Polynomial.aeval T_k q) *ᵥ Pi.single ⟨0, hk⟩ 1) := by
  have hpow : ∀ m < k,
      (C ^ m) *ᵥ (Q_k *ᵥ Pi.single ⟨0, hk⟩ 1) =
        Q_k *ᵥ ((T_k ^ m) *ᵥ Pi.single ⟨0, hk⟩ 1) := fun m hm ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hm), mulVec_mulVec, hLanc,
        add_mulVec, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
      let v : Fin k → ℝ := (T_k ^ m) *ᵥ Pi.single ⟨0, hk⟩ 1
      have hlast : v ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ = 0 :=
        tridiag_pow_single_zero_eq_zero hk hTsymm hTtri m ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
          (by dsimp; omega)
      have htail : (δNext • Matrix.vecMulVec qNext
          (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) *ᵥ v = 0 := by
        ext i; simp [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, hlast]
      rw [htail, add_zero]
  rw [q.as_sum_support_C_mul_X_pow]
  simp only [map_sum, sum_mulVec, mulVec_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < k := WithBot.coe_lt_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hm)).trans_lt
      (Polynomial.mem_degreeLT.mp hq))
  simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_mulVec, mulVec_smul, hpow m hm_lt]

/-- In an unreduced `k`-step symmetric Lanczos tridiagonalization starting from `d ∈ range C`, every
Lanczos basis column `Q_k.col j` lies in `Set.range C.mulVec`. -/
theorem lanczos_col_mem_range {n k : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : d ∈ Set.range C.mulVec) (hk : 0 < k) {Q_k : Matrix (Fin n) (Fin k) ℝ}
    {T_k : Matrix (Fin k) (Fin k) ℝ} (hTsymm : T_k.IsSymm)
    (hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0)
    (hSub : ∀ j : Fin k, (hj : j.1 + 1 < k) → T_k ⟨j.1 + 1, hj⟩ j ≠ 0)
    {qNext : Fin n → ℝ} {δ₁ δNext : ℝ} (hδ₁ : δ₁ ≠ 0) (hd_col : δ₁ • Q_k.col ⟨0, hk⟩ = d)
    (hLanc : C * Q_k =
      Q_k * T_k + δNext • Matrix.vecMulVec qNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) :
    ∀ j : Fin k, Q_k.col j ∈ Set.range C.mulVec := by
  let R : Submodule ℝ (Fin n → ℝ) := LinearMap.range C.mulVecLin
  suffices hcoord : ∀ m : ℕ, (hm : m < k) → Q_k.col ⟨m, hm⟩ ∈ R from fun j ↦ hcoord j.1 j.2
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rcases m with _ | p
    · have hdR : d ∈ R := hd
      have hcol0 : Q_k.col ⟨0, hk⟩ = δ₁⁻¹ • d := by rw [← hd_col, inv_smul_smul₀ hδ₁]
      exact hcol0 ▸ R.smul_mem δ₁⁻¹ hdR
    · have hp : p < k := Nat.lt_of_succ_lt hm
      let jp : Fin k := ⟨p, hp⟩
      let jp1 : Fin k := ⟨p + 1, hm⟩
      have hcol_eq := congr_arg (fun M ↦ M *ᵥ Pi.single jp (1 : ℝ)) hLanc
      have hlhs : (C * Q_k) *ᵥ Pi.single jp 1 = C *ᵥ Q_k.col jp := by
        rw [← mulVec_mulVec, mulVec_single_one]
      have htail : (δNext • Matrix.vecMulVec qNext
          (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) *ᵥ Pi.single jp 1 = 0 := by
        have hne : jp ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ :=
          fun h ↦ by have hv := congr_arg Fin.val h; dsimp [jp] at hv; omega
        ext i; rw [mulVec_single_one]; simp [col_apply, vecMulVec_apply, Pi.single_eq_of_ne hne]
      rw [hlhs, add_mulVec, htail, add_zero, ← mulVec_mulVec, mulVec_single_one] at hcol_eq
      have hrhs_expand : Q_k *ᵥ T_k.col jp = ∑ r : Fin k, T_k r jp • Q_k.col r := by
        ext i; simp [mulVec, dotProduct, mul_comm]
      rw [hrhs_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ jp1)] at hcol_eq
      have hrest_mem : (∑ r ∈ Finset.univ.erase jp1, T_k r jp • Q_k.col r) ∈ R := by
        refine R.sum_mem fun r hr ↦ ?_
        have hr_ne : r ≠ jp1 := (Finset.mem_erase.mp hr).1
        by_cases hrp : r.1 ≤ p
        · exact R.smul_mem _ (ih r.1 (Nat.lt_succ_of_le hrp) r.2)
        · have hgt : jp.1 + 1 < r.1 := by
            have hne_val : r.1 ≠ p + 1 := fun h ↦ hr_ne (Fin.ext h); dsimp [jp]; omega
          rw [← hTsymm.apply, hTtri jp r hgt, zero_smul]
          exact R.zero_mem
      have hsmul_mem : T_k jp1 jp • Q_k.col jp1 ∈ R := by
        have heq : T_k jp1 jp • Q_k.col jp1 =
            C *ᵥ Q_k.col jp - ∑ r ∈ Finset.univ.erase jp1, T_k r jp • Q_k.col r :=
          eq_sub_of_add_eq hcol_eq.symm
        exact heq ▸ R.sub_mem ⟨Q_k.col jp, rfl⟩ hrest_mem
      have hinv := R.smul_mem (T_k jp1 jp)⁻¹ hsmul_mem
      rwa [inv_smul_smul₀ (hSub jp hm)] at hinv

/-- Polynomial Moore–Penrose pseudoinverse formula for `k`-step Lanczos conjugate gradients on a
rank-deficient symmetric positive semidefinite system `C *ᵥ f = d` whenever the orthonormal Lanczos
basis columns `Q_k.col j` lie in `Set.range C.mulVec`. -/
theorem lanczos_cg_poly_pinv_eq {n k : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {d : Fin n → ℝ}
    (hd : d ∈ Set.range C.mulVec) (hk : 0 < k) {Q_k : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Q_kᵀ * Q_k = 1) {T_k : Matrix (Fin k) (Fin k) ℝ} (hTsymm : T_k.IsSymm)
    (hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0)
    (hCol : ∀ j : Fin k, Q_k.col j ∈ Set.range C.mulVec)
    {qNext : Fin n → ℝ} (hqNext : Q_kᵀ *ᵥ qNext = 0) {δ₁ δNext : ℝ}
    (hd_col : δ₁ • Q_k.col ⟨0, hk⟩ = d)
    (hLanc : C * Q_k =
      Q_k * T_k + δNext • Matrix.vecMulVec qNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) :
    let f_k := Q_k *ᵥ (T_k⁻¹ *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1))
    T_k.PosDef ∧ IsUnit T_k ∧
      Q_kᵀ *ᵥ (d - C *ᵥ f_k) = 0 ∧
      (∀ g : Fin n → ℝ, g ∈ LinearMap.range Q_k.mulVecLin → Q_kᵀ *ᵥ (d - C *ᵥ g) = 0 → g = f_k) ∧
      f_k = ((1 - Polynomial.aeval C (normCharpoly T_k)) * C.pinv) *ᵥ d := by
  intro f_k
  have hCSymm : C.IsSymm := isHermitian_iff_isSymm.mp hC.isHermitian
  have hQtCQ : Q_kᵀ * C * Q_k = T_k := by
    let eLast : Fin k → ℝ := Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1
    have hzero : Q_kᵀ * (δNext • Matrix.vecMulVec qNext eLast) = 0 := by
      ext r s
      have hr := congr_fun hqNext r
      simp only [mulVec, dotProduct, Pi.zero_apply] at hr
      rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : ∑ i : Fin n, Q_kᵀ r i * vecMulVec qNext eLast i s =
          (∑ i : Fin n, Q_kᵀ r i * qNext i) * eLast s := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by simp [vecMulVec_apply]; ring
      rw [hsum, hr, zero_mul, mul_zero]
    rw [Matrix.mul_assoc, hLanc, Matrix.mul_add, ← Matrix.mul_assoc, hQ, Matrix.one_mul, hzero,
      add_zero]
  have hTPos : T_k.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hTsymm) fun y hy ↦ ?_
    rw [star_trivial, ← hQtCQ, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose, ← mulVec_mulVec]
    let z : Fin n → ℝ := Q_k *ᵥ y
    change 0 < z ⬝ᵥ (C *ᵥ z)
    have hz_ne : z ≠ 0 := fun hz ↦ hy (by
      have hz' : Q_k *ᵥ y = 0 := hz
      rw [← one_mulVec y, ← hQ, ← mulVec_mulVec, hz', mulVec_zero])
    have hz_mem : z ∈ Set.range C.mulVec := by
      change z ∈ LinearMap.range C.mulVecLin
      rw [show z = ∑ j : Fin k, y j • Q_k.col j by ext i; simp [z, mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hCol j)
    obtain ⟨w, hCw⟩ := hz_mem
    have hnn := hC.dotProduct_mulVec_nonneg z; rw [star_trivial] at hnn
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    have hCz : C *ᵥ z = 0 := hC.dotProduct_mulVec_zero_iff.mp (by simpa using heq.symm)
    have hzz : z ⬝ᵥ z = 0 := by
      calc z ⬝ᵥ z = z ⬝ᵥ (C *ᵥ w) := by rw [hCw]
        _ = w ⬝ᵥ (C *ᵥ z) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hCSymm.eq, dotProduct_comm]
        _ = 0 := by rw [hCz, dotProduct_zero]
    exact hz_ne (dotProduct_self_eq_zero.mp hzz)
  have hTUnit : IsUnit T_k := hTPos.isUnit
  have hTdet : IsUnit T_k.det := (isUnit_iff_isUnit_det T_k).mp hTUnit
  have hd_mulVec : d = Q_k *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1) := by
    rw [← hd_col, mulVec_smul, mulVec_single_one]
  have hQtd : Q_kᵀ *ᵥ d = δ₁ • Pi.single ⟨0, hk⟩ 1 := by
    rw [hd_mulVec, mulVec_mulVec, hQ, one_mulVec]
  have hQtCQ_mulVec : ∀ y : Fin k → ℝ, Q_kᵀ *ᵥ (C *ᵥ (Q_k *ᵥ y)) = T_k *ᵥ y := fun y ↦ by
    rw [← hQtCQ, ← mulVec_mulVec, ← mulVec_mulVec]
  have hGal : Q_kᵀ *ᵥ (d - C *ᵥ f_k) = 0 := by
    rw [mulVec_sub, hQtd, hQtCQ_mulVec, mulVec_mulVec, mul_nonsing_inv _ hTdet, one_mulVec,
      sub_self]
  have hUniq : ∀ g : Fin n → ℝ, g ∈ LinearMap.range Q_k.mulVecLin →
      Q_kᵀ *ᵥ (d - C *ᵥ g) = 0 → g = f_k := by
    intro g hg_mem hg
    rcases LinearMap.mem_range.mp hg_mem with ⟨y, rfl⟩
    change Q_k *ᵥ y = f_k
    rw [mulVecLin_apply, mulVec_sub, hQtd, hQtCQ_mulVec, sub_eq_zero] at hg
    rw [show y = T_k⁻¹ *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1) by
      rw [hg, mulVec_mulVec, nonsing_inv_mul _ hTdet, one_mulVec]]
  have hPoly : f_k = ((1 - Polynomial.aeval C (normCharpoly T_k)) * C.pinv) *ᵥ d := by
    obtain ⟨q, hq_deg, hq_eq⟩ :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mp
        (normCharpoly_mem_residualPolySet hTUnit)
    have h1_sub : 1 - normCharpoly T_k = q * X := by rw [hq_eq, mul_comm X q, sub_sub_cancel]
    have haeval_C : 1 - Polynomial.aeval C (normCharpoly T_k) = Polynomial.aeval C q * C := by
      simpa only [map_sub, map_one, map_mul, aeval_X] using congr_arg (Polynomial.aeval C) h1_sub
    obtain ⟨u, rfl⟩ := hd
    have hCpinv_d : (C * C.pinv) *ᵥ (C *ᵥ u) = C *ᵥ u := by
      rw [mulVec_mulVec, mul_pinv_mul_self]
    have haeval_T : Polynomial.aeval T_k q = T_k⁻¹ := by
      have h := congr_arg (Polynomial.aeval T_k) h1_sub
      simp only [map_sub, map_one, aeval_self_normCharpoly, sub_zero, map_mul, aeval_X] at h
      calc Polynomial.aeval T_k q
          = Polynomial.aeval T_k q * (T_k * T_k⁻¹) := by
            rw [mul_nonsing_inv _ hTdet, Matrix.mul_one]
        _ = (Polynomial.aeval T_k q * T_k) * T_k⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = T_k⁻¹ := by rw [← h, Matrix.one_mul]
    rw [haeval_C, Matrix.mul_assoc, ← mulVec_mulVec, hCpinv_d, hd_mulVec, mulVec_smul,
      mulVec_smul, lanczos_aeval_mulVec_single_zero hk hTsymm hTtri hLanc hq_deg, haeval_T,
      ← mulVec_smul, ← mulVec_smul]
  exact ⟨hTPos, hTUnit, hGal, hUniq, hPoly⟩

/-- Unreduced Lanczos specialization of `lanczos_cg_poly_pinv_eq`: when `δ₁ ≠ 0` and all interior
subdiagonal entries of `T_k` are nonzero, the range condition `Q_k.col j ∈ Set.range C.mulVec`
holds automatically by induction along the three-term recurrence. -/
theorem lanczos_cg_poly_pinv_eq_of_unreduced {n k : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) {d : Fin n → ℝ}
    (hd : d ∈ Set.range C.mulVec) (hk : 0 < k) {Q_k : Matrix (Fin n) (Fin k) ℝ}
    (hQ : Q_kᵀ * Q_k = 1) {T_k : Matrix (Fin k) (Fin k) ℝ} (hTsymm : T_k.IsSymm)
    (hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0)
    (hSub : ∀ j : Fin k, (hj : j.1 + 1 < k) → T_k ⟨j.1 + 1, hj⟩ j ≠ 0)
    {qNext : Fin n → ℝ} (hqNext : Q_kᵀ *ᵥ qNext = 0) {δ₁ δNext : ℝ} (hδ₁ : δ₁ ≠ 0)
    (hd_col : δ₁ • Q_k.col ⟨0, hk⟩ = d)
    (hLanc : C * Q_k =
      Q_k * T_k + δNext • Matrix.vecMulVec qNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) :
    let f_k := Q_k *ᵥ (T_k⁻¹ *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1))
    T_k.PosDef ∧ IsUnit T_k ∧
      Q_kᵀ *ᵥ (d - C *ᵥ f_k) = 0 ∧
      (∀ g : Fin n → ℝ, g ∈ LinearMap.range Q_k.mulVecLin → Q_kᵀ *ᵥ (d - C *ᵥ g) = 0 → g = f_k) ∧
      f_k = ((1 - Polynomial.aeval C (normCharpoly T_k)) * C.pinv) *ᵥ d :=
  lanczos_cg_poly_pinv_eq hC hd hk hQ hTsymm hTtri
    (lanczos_col_mem_range hd hk hTsymm hTtri hSub hδ₁ hd_col hLanc) hqNext hd_col hLanc

end Papers.arxiv_2310_18618
