module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Papers.arxiv_2304_04092.GivensQR
public import Papers.arxiv_2304_04092.SSS

/-!
# Shifted Skew-Symmetric Lanczos Algorithm and Equivalence with Arnoldi

This module formalizes Section 3.1 and the
Section 3.2 Krylov basis property of R. Idema and C. Vuik, *A comparison of Krylov methods for
Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`).

## Main declarations

- `lanczosP`, `lanczosBeta`, `lanczosQ`, `lanczosMatQ`: constructive 1-based shifted
  skew-symmetric (SSS) Lanczos sequences $\mathbf{p}_k$, $\beta_k = \|\mathbf{p}_k\|_2$,
  $\mathbf{q}_k = -\mathbf{p}_k / \beta_k$ ($\mathbf{q}_0 = 0$), and column matrix
  $Q_j = [\mathbf{q}_1, \dots, \mathbf{q}_j]$.
- `lanczosBeta_eq_zero_iff`, `lanczosBeta_succ_eq_zero_iff`: absence of serious breakdown
  ($\beta_k = 0 \iff \mathbf{p}_k = 0$).
- `shifted_toEuclideanLin_lanczosQ_succ`, `mul_lanczosMatQ_eq`, `mul_lanczosMatQ_eq_topSquare`:
  three-term shifted skew-symmetric recurrence and matrix relation
  $A Q_j = Q_{j+1} \tilde{T}_j$ with `extendedRitz α (lanczosBeta S p₁) j`, plus invariant
  truncation at happy breakdown $\beta_{j+1} = 0$.
- `orthonormal_lanczosQ`, `transpose_lanczosMatQ_mul_self`, `isUnitaryCols_lanczosMatQ`,
  `isRectArnoldi_lanczosMatQ`, `isBiLanczosDecomp_lanczosMatQ`, `isArnoldiDecomp_lanczosMatQ`:
  orthonormality of the Lanczos vectors under `IsSkewSymm S` and realization of
  `Matrix.IsRectArnoldi`, `Matrix.IsBiLanczosDecomp`, and `Matrix.IsArnoldiDecomp`.
- `span_lanczosQ_eq_krylovSubspace`, `finrank_krylovSubspace_eq_of_lanczosBeta_ne_zero`,
  `lanczosOrthonormalBasis`: exact Krylov subspace identity and orthonormal basis construction.
- `lanczosQ_eq_neg_one_pow_smul_arnoldiVec`, `arnoldiSubdiag_eq_lanczosBeta`,
  `arnoldiH_eq_diagonal_mul_extendedRitz_topSquare`,
  `finrank_krylovSubspace_eq_iff_lanczosBeta_ne_zero`: exact equivalence (up to alternating
  signs $(-1)^{k+1}$) with Modified Gram--Schmidt Arnoldi.

## Source correspondence

Corresponds to `mrs3paper.tex`:
- Section 3.1, Algorithm `\ref{algo:lanczos_sss}`:
  `lanczosP`, `lanczosBeta`, `lanczosQ`, `lanczosMatQ`, `lanczosP_one`, `lanczosP_succ`,
  `lanczosQ_zero`, `lanczosQ_succ`, `lanczosQ_smul_beta`.
- Section 3.1 no-serious-breakdown property: `lanczosBeta_eq_zero_iff`,
  `lanczosBeta_succ_eq_zero_iff`.
- Section 3.1 `\eqref{eq:lanczos_sss_recurrences_ext}`: `mul_lanczosMatQ_eq`,
  `isRectArnoldi_lanczosMatQ`, `isArnoldiDecomp_lanczosMatQ`.
- Section 3.1 Arnoldi equivalence: `lanczosQ_eq_neg_one_pow_smul_arnoldiVec`,
  `arnoldiSubdiag_eq_lanczosBeta`, `arnoldiH_eq_diagonal_mul_extendedRitz_topSquare`,
  `isTridiagonal_arnoldiH_of_isSkewSymm`.
- Section 3.2, `\eqref{eq:q1}` Krylov basis property:
  `span_lanczosQ_eq_krylovSubspace`, `krylovSubspace_lanczosQ_one_eq`, `lanczosOrthonormalBasis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2304_04092

/-! ### 1. Constructive SSS Lanczos Sequences -/

section LanczosSeq

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unnormalized 1-based SSS Lanczos vector sequence `p_k` for skew-symmetric matrix `S` and
initial vector `p₁`: `p_0 = 0`, `p_1 = p₁`, and `p_{j+1} = S q_j - β_j q_{j-1}` for `j ≥ 1`. -/
def lanczosP (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => 0
  | 1 => p₁
  | j + 2 =>
    let pj := lanczosP S p₁ (j + 1)
    let bj := ‖pj‖
    let qj := -(bj)⁻¹ • pj
    let qprev :=
      match j with
      | 0 => (0 : EuclideanSpace ℝ I)
      | m + 1 => -(‖lanczosP S p₁ (m + 1)‖)⁻¹ • lanczosP S p₁ (m + 1)
    S.toEuclideanLin qj - bj • qprev
termination_by k => k
decreasing_by all_goals omega

/-- Scalar subdiagonal sequence `β_k = ‖p_k‖` in the SSS Lanczos algorithm (`β_0 = 0`,
`β_1 = ‖p₁‖`). -/
def lanczosBeta (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) : ℝ :=
  ‖lanczosP S p₁ k‖

/-- Definitional expansion of `lanczosBeta`. -/
theorem lanczosBeta_def (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta S p₁ k = ‖lanczosP S p₁ k‖ := by rfl

/-- Normalized 1-based SSS Lanczos vector sequence `q_k`: `q_0 = 0` and
`q_{k+1} = -(β_{k+1})⁻¹ • p_{k+1}` (returning `0` when `β_{k+1} = 0`). -/
def lanczosQ (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => 0
  | k + 1 => -(lanczosBeta S p₁ (k + 1))⁻¹ • lanczosP S p₁ (k + 1)

/-- Rectangular matrix `Q_j : Matrix I (Fin j) ℝ` whose column `c : Fin j` is `q_{c + 1}`. -/
def lanczosMatQ (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) : Matrix I (Fin j) ℝ :=
  Matrix.of fun i c ↦ (lanczosQ S p₁ (c + 1)).ofLp i

/-- Definitional expansion of `lanczosMatQ`. -/
theorem lanczosMatQ_def (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) :
    lanczosMatQ S p₁ j = Matrix.of fun (i : I) (c : Fin j) ↦ (lanczosQ S p₁ (c + 1)).ofLp i := by
  rfl

/-- Entrywise evaluation of `lanczosMatQ`. -/
@[simp, grind =]
theorem lanczosMatQ_apply (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ)
    (i : I) (c : Fin j) :
    lanczosMatQ S p₁ j i c = (lanczosQ S p₁ (c + 1)).ofLp i := by rfl

/-- Leading `j` columns of `lanczosMatQ S p₁ (j + 1)` coincide with `lanczosMatQ S p₁ j`. -/
@[simp, grind =]
theorem lanczosMatQ_firstCols (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) :
    (lanczosMatQ S p₁ (j + 1)).firstCols = lanczosMatQ S p₁ j := by
  ext i c
  simp [Matrix.firstCols_apply]

/-- Prefix column restriction of `lanczosMatQ`. -/
theorem lanczosMatQ_castSucc (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ)
    (i : I) (c : Fin j) :
    lanczosMatQ S p₁ (j + 1) i c.castSucc = lanczosMatQ S p₁ j i c := by rfl

/-- Final column of `lanczosMatQ S p₁ (j + 1)`. -/
theorem lanczosMatQ_last (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) (i : I) :
    lanczosMatQ S p₁ (j + 1) i (Fin.last j) = (lanczosQ S p₁ (j + 1)).ofLp i := by rfl

@[simp, grind =]
theorem lanczosP_zero (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) : lanczosP S p₁ 0 = 0 := by
  rw [lanczosP.eq_1]

@[simp, grind =]
theorem lanczosP_one (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) : lanczosP S p₁ 1 = p₁ := by
  rw [lanczosP.eq_2]

@[simp, grind =]
theorem lanczosBeta_zero (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) :
    lanczosBeta S p₁ 0 = 0 := by
  simp [lanczosBeta]

@[simp, grind =]
theorem lanczosBeta_one (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) :
    lanczosBeta S p₁ 1 = ‖p₁‖ := by
  rw [lanczosBeta_def, lanczosP_one]

@[simp, grind =]
theorem lanczosQ_zero (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) : lanczosQ S p₁ 0 = 0 := by
  rfl

@[simp, grind =]
theorem lanczosQ_succ (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosQ S p₁ (k + 1) = -(lanczosBeta S p₁ (k + 1))⁻¹ • lanczosP S p₁ (k + 1) := by
  rfl

/-- Unconditional three-term `p_{j+2}` recurrence: `p_{j+2} = S q_{j+1} - β_{j+1} q_j`. -/
theorem lanczosP_add_two (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) :
    lanczosP S p₁ (j + 2) =
      S.toEuclideanLin (lanczosQ S p₁ (j + 1)) - lanczosBeta S p₁ (j + 1) • lanczosQ S p₁ j := by
  cases j with
  | zero => rw [lanczosP.eq_def]; rfl
  | succ m => rw [lanczosP.eq_def]; rfl

/-- Three-term recurrence `p_{j+1} = S q_j - β_j q_{j-1}` for all `j ≥ 1`. -/
theorem lanczosP_succ (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) :
    lanczosP S p₁ (j + 1) =
      S.toEuclideanLin (lanczosQ S p₁ j) - lanczosBeta S p₁ j • lanczosQ S p₁ (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  exact lanczosP_add_two S p₁ m

/-- Every `lanczosBeta S p₁ k` is nonnegative. -/
theorem lanczosBeta_nonneg (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    0 ≤ lanczosBeta S p₁ k :=
  norm_nonneg _

/-- Absence of serious breakdown: `β_k = 0 ↔ p_k = 0`. -/
theorem lanczosBeta_eq_zero_iff (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta S p₁ k = 0 ↔ lanczosP S p₁ k = 0 :=
  norm_eq_zero

/-- Absence of serious breakdown at step `k + 1`: `β_{k+1} = 0 ↔ p_{k+1} = 0`. -/
theorem lanczosBeta_succ_eq_zero_iff (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta S p₁ (k + 1) = 0 ↔ lanczosP S p₁ (k + 1) = 0 :=
  norm_eq_zero

/-- Positivity equivalence for `lanczosBeta`: `0 < β_k ↔ β_k ≠ 0`. -/
theorem lanczosBeta_pos_iff_ne_zero (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    0 < lanczosBeta S p₁ k ↔ lanczosBeta S p₁ k ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (lanczosBeta_nonneg S p₁ k) h.symm⟩

/-- When `β_k = 0`, the vector `q_k` vanishes. -/
theorem lanczosQ_eq_zero_of_beta_eq_zero {S : Matrix I I ℝ} {p₁ : EuclideanSpace ℝ I} {k : ℕ}
    (hk : lanczosBeta S p₁ k = 0) : lanczosQ S p₁ k = 0 := by
  cases k with
  | zero => rfl
  | succ m => simp [lanczosQ_succ, hk]

/-- Unconditional scaling identity `-(β_k • q_k) = p_k` (valid even when `β_k = 0`). -/
theorem lanczosQ_smul_beta (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    -(lanczosBeta S p₁ k • lanczosQ S p₁ k) = lanczosP S p₁ k := by
  cases k with
  | zero => simp
  | succ m =>
    rcases eq_or_ne (lanczosBeta S p₁ (m + 1)) 0 with h0 | hne
    · have hp0 : lanczosP S p₁ (m + 1) = 0 := (lanczosBeta_eq_zero_iff S p₁ (m + 1)).mp h0
      simp [h0, hp0]
    · rw [lanczosQ_succ, smul_smul, mul_neg, mul_inv_cancel₀ hne, neg_smul, one_smul, neg_neg]

/-- Unconditional scaling identity `β_k • q_k = -p_k`. -/
theorem lanczosBeta_smul_lanczosQ (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    lanczosBeta S p₁ k • lanczosQ S p₁ k = -lanczosP S p₁ k :=
  neg_eq_iff_eq_neg.mp (lanczosQ_smul_beta S p₁ k)

/-- Whenever `β_{k+1} ≠ 0`, `q_{k+1}` is a unit vector (`‖q_{k+1}‖ = 1`). -/
theorem norm_lanczosQ_succ_of_ne_zero {S : Matrix I I ℝ} {p₁ : EuclideanSpace ℝ I} {k : ℕ}
    (hk : lanczosBeta S p₁ (k + 1) ≠ 0) : ‖lanczosQ S p₁ (k + 1)‖ = 1 := by
  rw [lanczosQ_succ, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
    abs_of_nonneg (lanczosBeta_nonneg S p₁ (k + 1)), ← lanczosBeta_def, inv_mul_cancel₀ hk]

/-- Every Lanczos vector `q_k` has norm `0` or `1`. -/
theorem norm_lanczosQ_eq_zero_or_one (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    ‖lanczosQ S p₁ k‖ = 0 ∨ ‖lanczosQ S p₁ k‖ = 1 := by
  cases k with
  | zero => left; simp
  | succ m =>
    rcases eq_or_ne (lanczosBeta S p₁ (m + 1)) 0 with h0 | hne
    · left; rw [lanczosQ_eq_zero_of_beta_eq_zero h0, norm_zero]
    · right; exact norm_lanczosQ_succ_of_ne_zero hne

/-- Breakdown propagation: if `β_{k+1} = 0`, then `p_{k+2} = 0`. -/
theorem lanczosP_add_two_eq_zero_of_beta_eq_zero {S : Matrix I I ℝ} {p₁ : EuclideanSpace ℝ I}
    {k : ℕ} (hk : lanczosBeta S p₁ (k + 1) = 0) : lanczosP S p₁ (k + 2) = 0 := by
  rw [lanczosP_add_two, lanczosQ_eq_zero_of_beta_eq_zero hk, hk, map_zero, zero_smul, sub_zero]

end LanczosSeq

/-! ### 2. Shifted Skew-Symmetric Relation (`A Q_j = Q_{j+1} \tilde{T}_j`) -/

section ShiftedRelation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Unconditional three-term action of `A = α • 1 + S` on `q_{k+1}`:
`A q_{k+1} = β_{k+1} q_k + α q_{k+1} - β_{k+2} q_{k+2}`. -/
theorem shifted_toEuclideanLin_lanczosQ_succ (α : ℝ) (S : Matrix I I ℝ)
    (p₁ : EuclideanSpace ℝ I) (k : ℕ) :
    (α • (1 : Matrix I I ℝ) + S).toEuclideanLin (lanczosQ S p₁ (k + 1)) =
      lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k +
        α • lanczosQ S p₁ (k + 1) -
        lanczosBeta S p₁ (k + 2) • lanczosQ S p₁ (k + 2) := by
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin (lanczosQ S p₁ (k + 1)) = lanczosQ S p₁ (k + 1) := by
    ext i; simp
  have hS : S.toEuclideanLin (lanczosQ S p₁ (k + 1)) =
      lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k -
        lanczosBeta S p₁ (k + 2) • lanczosQ S p₁ (k + 2) := by
    calc
      S.toEuclideanLin (lanczosQ S p₁ (k + 1))
          = (S.toEuclideanLin (lanczosQ S p₁ (k + 1)) -
              lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k) +
              lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k := by abel
      _ = lanczosP S p₁ (k + 2) + lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k := by
            rw [← lanczosP_add_two]
      _ = -(lanczosBeta S p₁ (k + 2) • lanczosQ S p₁ (k + 2)) +
            lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k := by
            rw [lanczosQ_smul_beta]
      _ = lanczosBeta S p₁ (k + 1) • lanczosQ S p₁ k -
            lanczosBeta S p₁ (k + 2) • lanczosQ S p₁ (k + 2) := by abel
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, hS]
  abel

private lemma extendedRitz_apply_eq_add (α : ℝ) (β : ℕ → ℝ) {j : ℕ}
    (r : Fin (j + 1)) (c : Fin j) :
    extendedRitz α β j r c =
      (if (r : ℕ) = (c : ℕ) then α else 0) +
      (if (r : ℕ) = (c : ℕ) + 1 then -β ((c : ℕ) + 2) else 0) +
      (if (r : ℕ) + 1 = (c : ℕ) then β ((r : ℕ) + 2) else 0) := by
  by_cases h1 : (r : ℕ) = (c : ℕ)
  · have hr : r = c.castSucc := Fin.ext h1
    rw [hr, extendedRitz_apply_castSucc]
    split_ifs <;> first | omega | ring
  · by_cases h2 : (r : ℕ) = (c : ℕ) + 1
    · have hr : r = c.succ := Fin.ext h2
      rw [hr, extendedRitz_apply_succ]
      split_ifs <;> first | omega | ring
    · by_cases h3 : (r : ℕ) + 1 = (c : ℕ)
      · have hrhs :
            (if (r : ℕ) = (c : ℕ) then α else 0) +
            (if (r : ℕ) = (c : ℕ) + 1 then -β ((c : ℕ) + 2) else 0) +
            (if (r : ℕ) + 1 = (c : ℕ) then β ((r : ℕ) + 2) else 0) = β ((r : ℕ) + 2) := by
          simp only [h1, h2, h3, ↓reduceIte, zero_add]
        let r' : Fin j := ⟨(r : ℕ), by omega⟩
        have hr : r = r'.castSucc := Fin.ext rfl
        rw [hrhs, hr, extendedRitz_apply_superdiag α β (r := r') (c := c) h3, Fin.val_castSucc]
      · rw [extendedRitz_apply_of_off_tridiag α β (by omega)]
        simp only [h1, h2, h3, ↓reduceIte, add_zero]

/-- Matrix-form shifted skew-symmetric Lanczos relation:
`(α • 1 + S) * lanczosMatQ S p₁ j = lanczosMatQ S p₁ (j + 1) * extendedRitz α (lanczosBeta S p₁) j`,
valid unconditionally for every `α`, `S`, `p₁`, and `j`. -/
theorem mul_lanczosMatQ_eq (α : ℝ) (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) (j : ℕ) :
    (α • (1 : Matrix I I ℝ) + S) * lanczosMatQ S p₁ j =
      lanczosMatQ S p₁ (j + 1) * extendedRitz α (lanczosBeta S p₁) j := by
  ext i c
  have hcol : ((α • (1 : Matrix I I ℝ) + S) * lanczosMatQ S p₁ j) i c =
      ((α • (1 : Matrix I I ℝ) + S).toEuclideanLin (lanczosQ S p₁ (c + 1))).ofLp i := rfl
  rw [hcol, shifted_toEuclideanLin_lanczosQ_succ]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mul_apply,
    lanczosMatQ_apply, extendedRitz_apply_eq_add]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ r : Fin (j + 1), (lanczosQ S p₁ ((r : ℕ) + 1)).ofLp i *
      (if (r : ℕ) = (c : ℕ) then α else 0) =
      (lanczosQ S p₁ ((c : ℕ) + 1)).ofLp i * α := by
    rw [Finset.sum_eq_single c.castSucc]
    · simp
    · intro r _ hne
      have hne' : (r : ℕ) ≠ (c : ℕ) := fun h ↦ hne (Fin.ext h)
      split_ifs with h
      · exact absurd h hne'
      · exact mul_zero _
    · intro h; exact absurd (Finset.mem_univ c.castSucc) h
  have hsum2 : ∑ r : Fin (j + 1), (lanczosQ S p₁ ((r : ℕ) + 1)).ofLp i *
      (if (r : ℕ) = (c : ℕ) + 1 then -lanczosBeta S p₁ ((c : ℕ) + 2) else 0) =
      (lanczosQ S p₁ ((c : ℕ) + 2)).ofLp i * (-lanczosBeta S p₁ ((c : ℕ) + 2)) := by
    rw [Finset.sum_eq_single c.succ]
    · simp
    · intro r _ hne
      have hne' : (r : ℕ) ≠ (c : ℕ) + 1 := fun h ↦ hne (Fin.ext h)
      split_ifs with h
      · exact absurd h hne'
      · exact mul_zero _
    · intro h; exact absurd (Finset.mem_univ c.succ) h
  have hsum3 : ∑ r : Fin (j + 1), (lanczosQ S p₁ ((r : ℕ) + 1)).ofLp i *
      (if (r : ℕ) + 1 = (c : ℕ) then lanczosBeta S p₁ ((r : ℕ) + 2) else 0) =
      lanczosBeta S p₁ ((c : ℕ) + 1) * (lanczosQ S p₁ c).ofLp i := by
    cases hcn : (c : ℕ) with
    | zero => simp
    | succ m =>
      let rprev : Fin (j + 1) := ⟨m, by omega⟩
      rw [Finset.sum_eq_single rprev]
      · simp [rprev, mul_comm]
      · intro r _ hne
        have hne' : (r : ℕ) + 1 ≠ m + 1 := by
          intro heq
          exact hne (Fin.ext (by simp [rprev]; omega))
        split_ifs with h
        · exact absurd h hne'
        · exact mul_zero _
      · intro h; exact absurd (Finset.mem_univ rprev) h
  rw [hsum1, hsum2, hsum3]
  ring

/-- Happy-breakdown truncation: when `β_{j+1} = 0`, `lanczosMatQ S p₁ j` spans an invariant
subspace of `A = α • 1 + S` with square compression
`(extendedRitz α (lanczosBeta S p₁) j).topSquare`. -/
theorem mul_lanczosMatQ_eq_topSquare (α : ℝ) (S : Matrix I I ℝ)
    (p₁ : EuclideanSpace ℝ I) {j : ℕ} (hj : lanczosBeta S p₁ (j + 1) = 0) :
    (α • (1 : Matrix I I ℝ) + S) * lanczosMatQ S p₁ j =
      lanczosMatQ S p₁ j * (extendedRitz α (lanczosBeta S p₁) j).topSquare := by
  rw [mul_lanczosMatQ_eq]
  ext i c
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [lanczosMatQ_castSucc, topSquare_apply, lanczosMatQ_last]
  suffices extendedRitz α (lanczosBeta S p₁) j (Fin.last j) c = 0 by
    rw [this, mul_zero, add_zero]
  by_cases hc : (c : ℕ) + 1 = j
  · have hlast : Fin.last j = c.succ := Fin.ext (by simp [hc])
    rw [hlast, extendedRitz_apply_succ, show (c : ℕ) + 2 = j + 1 by omega, hj, neg_zero]
  · exact extendedRitz_apply_of_off_tridiag _ _ (Or.inl (by simp; omega))

end ShiftedRelation

/-! ### 3. Orthonormality and Arnoldi / Bi-Lanczos Realizations -/

section Orthogonality

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Skew-symmetry inner product identity on `EuclideanSpace ℝ I`:
`⟪S.toEuclideanLin x, y⟫_ℝ = -⟪x, S.toEuclideanLin y⟫_ℝ`. -/
theorem IsSkewSymm.inner_toEuclideanLin_left {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (x y : EuclideanSpace ℝ I) :
    ⟪S.toEuclideanLin x, y⟫_ℝ = -⟪x, S.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hS.transpose_eq,
    show (-S).toEuclideanLin = -S.toEuclideanLin by ext; simp, LinearMap.neg_apply, inner_neg_right]

private lemma lanczos_ortho_aux {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (p₁ : EuclideanSpace ℝ I) :
    ∀ n : ℕ, (∀ k, 1 ≤ k → k ≤ n → lanczosBeta S p₁ k ≠ 0) →
      (∀ i k, 1 ≤ i → i ≤ n → 1 ≤ k → k ≤ n →
        ⟪lanczosQ S p₁ i, lanczosQ S p₁ k⟫_ℝ = if i = k then 1 else 0) ∧
      (∀ i, 1 ≤ i → i ≤ n → ⟪lanczosQ S p₁ i, lanczosP S p₁ (n + 1)⟫_ℝ = 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ _ hi1 hi0 _ _ ↦ absurd (hi1.trans hi0) (by decide),
      fun _ hi1 hi0 ↦ absurd (hi1.trans hi0) (by decide)⟩
  | succ n ih =>
    intro hβ
    have hβn : ∀ k, 1 ≤ k → k ≤ n → lanczosBeta S p₁ k ≠ 0 :=
      fun k hk1 hkn ↦ hβ k hk1 (Nat.le_succ_of_le hkn)
    rcases ih hβn with ⟨hortho_n, hp_n⟩
    have hβ_last : lanczosBeta S p₁ (n + 1) ≠ 0 := hβ (n + 1) (Nat.le_add_left 1 n) le_rfl
    have hnorm_last : ⟪lanczosQ S p₁ (n + 1), lanczosQ S p₁ (n + 1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_lanczosQ_succ_of_ne_zero hβ_last, one_pow]
    have hortho_succ : ∀ i k, 1 ≤ i → i ≤ n + 1 → 1 ≤ k → k ≤ n + 1 →
        ⟪lanczosQ S p₁ i, lanczosQ S p₁ k⟫_ℝ = if i = k then 1 else 0 := by
      intro i k hi1 hin hk1 hkn
      rcases Nat.eq_or_lt_of_le hin with rfl | hin_lt
      · rcases Nat.eq_or_lt_of_le hkn with rfl | hkn_lt
        · split_ifs with h
          · exact hnorm_last
          · exact absurd rfl h
        · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hkn_lt
          split_ifs with h
          · omega
          · rw [real_inner_comm, lanczosQ_succ, inner_smul_right, hp_n k hk1 hk_le, mul_zero]
      · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hin_lt
        rcases Nat.eq_or_lt_of_le hkn with rfl | hkn_lt
        · split_ifs with h
          · omega
          · rw [lanczosQ_succ, inner_smul_right, hp_n i hi1 hi_le, mul_zero]
        · exact hortho_n i k hi1 hi_le hk1 (Nat.lt_succ_iff.mp hkn_lt)
    refine ⟨hortho_succ, fun i hi1 hin ↦ ?_⟩
    rw [lanczosP_add_two, inner_sub_right, inner_smul_right]
    rcases Nat.eq_or_lt_of_le hin with rfl | hin_lt
    · have hself : ⟪lanczosQ S p₁ (n + 1), S.toEuclideanLin (lanczosQ S p₁ (n + 1))⟫_ℝ = 0 :=
        hS.inner_toEuclideanLin_self_eq_zero _
      have hprev : ⟪lanczosQ S p₁ (n + 1), lanczosQ S p₁ n⟫_ℝ = 0 := by
        cases hn : n with
        | zero => simp
        | succ m =>
          have h := hortho_succ (m + 2) (m + 1) (by omega) (by omega) (by omega) (by omega)
          split_ifs at h with heq
          · omega
          · exact h
      rw [hself, hprev, mul_zero, sub_zero]
    · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hin_lt
      rcases Nat.eq_or_lt_of_le hi_le with rfl | hi_lt
      · have hn1 : 1 ≤ i := hi1
        have hself : ⟪lanczosQ S p₁ i, lanczosQ S p₁ i⟫_ℝ = 1 := by
          have h := hortho_n i i hn1 le_rfl hn1 le_rfl
          split_ifs at h with heq
          · exact h
          · exact absurd rfl heq
        have hSq : ⟪lanczosQ S p₁ i, S.toEuclideanLin (lanczosQ S p₁ (i + 1))⟫_ℝ =
            lanczosBeta S p₁ (i + 1) := by
          rw [← neg_neg ⟪lanczosQ S p₁ i, S.toEuclideanLin (lanczosQ S p₁ (i + 1))⟫_ℝ,
            ← hS.inner_toEuclideanLin_left]
          have hSn : S.toEuclideanLin (lanczosQ S p₁ i) =
              lanczosP S p₁ (i + 1) + lanczosBeta S p₁ i • lanczosQ S p₁ (i - 1) := by
            rw [lanczosP_succ S p₁ hn1, sub_add_cancel]
          have hp_inner : ⟪lanczosP S p₁ (i + 1), lanczosQ S p₁ (i + 1)⟫_ℝ =
              -lanczosBeta S p₁ (i + 1) := by
            rw [← lanczosQ_smul_beta, inner_neg_left, inner_smul_left, starRingEnd_apply,
              star_trivial, hnorm_last, mul_one]
          have hqprev_inner : ⟪lanczosQ S p₁ (i - 1), lanczosQ S p₁ (i + 1)⟫_ℝ = 0 := by
            rcases eq_or_lt_of_le hn1 with hi_eq1 | hi2
            · simp [← hi_eq1]
            · have h := hortho_succ (i - 1) (i + 1) (by omega) (by omega) (by omega) le_rfl
              split_ifs at h with heq
              · omega
              · exact h
          rw [hSn, inner_add_left, inner_smul_left, hp_inner, hqprev_inner, mul_zero, add_zero,
            neg_neg]
        rw [hSq, hself, mul_one, sub_self]
      · have hi1' : 1 ≤ i := hi1
        have hi_lt' : i < n := hi_lt
        have hprev : ⟪lanczosQ S p₁ i, lanczosQ S p₁ n⟫_ℝ = 0 := by
          have h := hortho_n i n hi1' hi_le (by omega) le_rfl
          split_ifs at h with heq
          · exact absurd heq hi_lt'.ne
          · exact h
        have hSq : ⟪lanczosQ S p₁ i, S.toEuclideanLin (lanczosQ S p₁ (n + 1))⟫_ℝ = 0 := by
          rw [← neg_neg ⟪lanczosQ S p₁ i, S.toEuclideanLin (lanczosQ S p₁ (n + 1))⟫_ℝ,
            ← hS.inner_toEuclideanLin_left]
          have hSi : S.toEuclideanLin (lanczosQ S p₁ i) =
              -(lanczosBeta S p₁ (i + 1) • lanczosQ S p₁ (i + 1)) +
                lanczosBeta S p₁ i • lanczosQ S p₁ (i - 1) := by
            rw [lanczosQ_smul_beta, lanczosP_succ S p₁ hi1', sub_add_cancel]
          have h1 : ⟪lanczosQ S p₁ (i + 1), lanczosQ S p₁ (n + 1)⟫_ℝ = 0 := by
            have h := hortho_succ (i + 1) (n + 1) (by omega) (by omega) (by omega) le_rfl
            split_ifs at h with heq
            · omega
            · exact h
          have h2 : ⟪lanczosQ S p₁ (i - 1), lanczosQ S p₁ (n + 1)⟫_ℝ = 0 := by
            rcases eq_or_lt_of_le hi1' with hi_eq1 | hi2
            · simp [← hi_eq1]
            · have h := hortho_succ (i - 1) (n + 1) (by omega) (by omega) (by omega) le_rfl
              split_ifs at h with heq
              · omega
              · exact h
          rw [hSi, inner_add_left, inner_neg_left, inner_smul_left, inner_smul_left, h1, h2,
            mul_zero, neg_zero, mul_zero, add_zero, neg_zero]
        rw [hSq, hprev, mul_zero, sub_zero]

/-- Pairwise inner product formula `⟪q_i, q_k⟫ = δ_{ik}` for `1 ≤ i, k ≤ j` under skew-symmetry
and non-breakdown `β_m ≠ 0` (`1 ≤ m ≤ j`). -/
theorem inner_lanczosQ_eq_ite {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0)
    {i k : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hk1 : 1 ≤ k) (hkj : k ≤ j) :
    ⟪lanczosQ S p₁ i, lanczosQ S p₁ k⟫_ℝ = if i = k then 1 else 0 :=
  (lanczos_ortho_aux hS p₁ j hβ).1 i k hi1 hij hk1 hkj

/-- Orthogonality of the next residual `p_{j+1}` to all preceding Lanczos vectors `q_1, ..., q_j`
(valid even if `β_{j+1} = 0`). -/
theorem inner_lanczosQ_lanczosP_succ {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    ⟪lanczosQ S p₁ i, lanczosP S p₁ (j + 1)⟫_ℝ = 0 :=
  (lanczos_ortho_aux hS p₁ j hβ).2 i hi1 hij

/-- Orthogonality of `q_{j+1}` to all preceding Lanczos vectors `q_1, ..., q_j`
(valid even if `β_{j+1} = 0`). -/
theorem inner_lanczosQ_succ {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    ⟪lanczosQ S p₁ i, lanczosQ S p₁ (j + 1)⟫_ℝ = 0 := by
  rw [lanczosQ_succ, inner_smul_right, inner_lanczosQ_lanczosP_succ hS hβ hi1 hij, mul_zero]

/-- Orthonormality of `(q_1, ..., q_j)` in `EuclideanSpace ℝ I` under `IsSkewSymm S` and
non-breakdown `β_k ≠ 0` (`1 ≤ k ≤ j`). -/
theorem orthonormal_lanczosQ {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    Orthonormal ℝ (fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) := by
  rw [orthonormal_iff_ite]
  intro c d
  have h := inner_lanczosQ_eq_ite hS hβ (by omega : 1 ≤ (c : ℕ) + 1) c.2
    (by omega : 1 ≤ (d : ℕ) + 1) d.2
  simpa [Fin.ext_iff] using h

/-- Matrix orthonormality `(lanczosMatQ S p₁ j)ᵀ * lanczosMatQ S p₁ j = 1` under `IsSkewSymm S`
and non-breakdown `β_k ≠ 0` (`1 ≤ k ≤ j`). -/
theorem transpose_lanczosMatQ_mul_self {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    (lanczosMatQ S p₁ j)ᵀ * lanczosMatQ S p₁ j = 1 := by
  ext r c
  have hcol := inner_matrix_col_col (𝕜 := ℝ) (lanczosMatQ S p₁ j) (lanczosMatQ S p₁ j) r c
  have htr : WithLp.toLp 2 ((lanczosMatQ S p₁ j)ᵀ r) = lanczosQ S p₁ (r + 1) := by ext i; rfl
  have htc : WithLp.toLp 2 ((lanczosMatQ S p₁ j)ᵀ c) = lanczosQ S p₁ (c + 1) := by ext i; rfl
  rw [htr, htc, (orthonormal_iff_ite.mp (orthonormal_lanczosQ hS hβ)) r c] at hcol
  simpa [Matrix.one_apply] using hcol.symm

/-- `lanczosMatQ S p₁ j` has unitary (orthonormal) columns (`Matrix.IsUnitaryCols`). -/
theorem isUnitaryCols_lanczosMatQ {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    (lanczosMatQ S p₁ j).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_lanczosMatQ_mul_self hS hβ

/-- Rectangular Arnoldi realization (`Matrix.IsRectArnoldi`) for the SSS Lanczos decomposition
`(α • 1 + S) * Q_j = Q_{j+1} \tilde{T}_j`. -/
theorem isRectArnoldi_lanczosMatQ (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j + 1 → lanczosBeta S p₁ k ≠ 0) :
    (α • (1 : Matrix I I ℝ) + S).IsRectArnoldi (lanczosMatQ S p₁ (j + 1))
      (extendedRitz α (lanczosBeta S p₁) j) := by
  rw [Matrix.isRectArnoldi_iff]
  refine ⟨isUnitaryCols_lanczosMatQ hS hβ,
    (isRectTridiagonal_extendedRitz α (lanczosBeta S p₁) j).isRectUpperHessenberg, ?_⟩
  rw [lanczosMatQ_firstCols]
  exact mul_lanczosMatQ_eq α S p₁ j

/-- Symmetric bi-Lanczos realization (`Matrix.IsBiLanczosDecomp`) with `V = W = Q_{j+1}` and
rectangular tridiagonal matrix `extendedRitz α (lanczosBeta S p₁) j`. -/
theorem isBiLanczosDecomp_lanczosMatQ (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {p₁ : EuclideanSpace ℝ I} {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j + 1 → lanczosBeta S p₁ k ≠ 0) :
    (α • (1 : Matrix I I ℝ) + S).IsBiLanczosDecomp (lanczosMatQ S p₁ (j + 1))
      (lanczosMatQ S p₁ (j + 1)) (extendedRitz α (lanczosBeta S p₁) j) := by
  rw [Matrix.isBiLanczosDecomp_iff]
  refine ⟨Matrix.isBiorthogonalPair_self_iff_isUnitaryCols.mpr (isUnitaryCols_lanczosMatQ hS hβ),
    isRectTridiagonal_extendedRitz α (lanczosBeta S p₁) j, ?_⟩
  rw [lanczosMatQ_firstCols]
  exact mul_lanczosMatQ_eq α S p₁ j

/-- Square `j`-step Arnoldi realization (`Matrix.IsArnoldiDecomp`) valid up to happy breakdown at
step `j` (requiring `β_k ≠ 0` only for `1 ≤ k ≤ j`, not for `β_{j+1}`). -/
theorem isArnoldiDecomp_lanczosMatQ (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {p₁ : EuclideanSpace ℝ I} {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    (α • (1 : Matrix I I ℝ) + S).IsArnoldiDecomp (lanczosMatQ S p₁ j)
      (extendedRitz α (lanczosBeta S p₁) j).topSquare (-lanczosBeta S p₁ (j + 1))
      (lanczosQ S p₁ (j + 1)) := by
  rw [Matrix.isArnoldiDecomp_iff]
  have hQ : (lanczosMatQ S p₁ j)ᴴ * lanczosMatQ S p₁ j = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_lanczosMatQ_mul_self hS hβ
  have horth : (lanczosMatQ S p₁ j)ᴴ.toEuclideanLin (lanczosQ S p₁ (j + 1)) = 0 := by
    apply WithLp.ofLp_injective 2
    ext r
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, conjTranspose_apply,
      lanczosMatQ_apply, star_trivial, WithLp.ofLp_zero, Pi.zero_apply]
    have hinner := inner_lanczosQ_succ hS hβ (by omega : 1 ≤ (r : ℕ) + 1) r.2
    rw [PiLp.inner_apply] at hinner
    simpa [RCLike.inner_apply, mul_comm] using hinner
  have hH : (extendedRitz α (lanczosBeta S p₁) j).topSquare.IsUpperHessenberg :=
    (isRectTridiagonal_extendedRitz α
      (lanczosBeta S p₁) j).isRectUpperHessenberg.topSquare_isUpperHessenberg
  refine ⟨hQ, horth, norm_lanczosQ_eq_zero_or_one S p₁ (j + 1), hH, ?_⟩
  rw [mul_lanczosMatQ_eq]
  ext i c
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_castSucc]
  simp only [lanczosMatQ_castSucc, topSquare_apply, lanczosMatQ_last]
  congr 1
  split_ifs with hc
  · have hlast : Fin.last j = c.succ := Fin.ext (by simp [hc])
    rw [hlast, extendedRitz_apply_succ, show (c : ℕ) + 2 = j + 1 by omega]
    ring
  · have hoff : (c : ℕ) + 1 < (Fin.last j : ℕ) := by simp; omega
    rw [extendedRitz_apply_of_off_tridiag _ _ (Or.inl hoff), mul_zero]

/-- Galerkin tridiagonal compression `Q_jᵀ * (α • 1 + S) * Q_j = (extendedRitz α β j).topSquare`
under `IsSkewSymm S` and non-breakdown `β_k ≠ 0` (`1 ≤ k ≤ j`). -/
theorem transpose_lanczosMatQ_mul_mul (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {p₁ : EuclideanSpace ℝ I} {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    (lanczosMatQ S p₁ j)ᵀ * (α • (1 : Matrix I I ℝ) + S) * lanczosMatQ S p₁ j =
      (extendedRitz α (lanczosBeta S p₁) j).topSquare := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isArnoldiDecomp_lanczosMatQ α hS hβ).conjTranspose_mul_mul

end Orthogonality

/-! ### 4. Krylov Subspace Basis Property -/

section KrylovBasis

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma map_krylovSubspace_le_succ {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : Module.End R M) (v : M) (n : ℕ) :
    (f.krylovSubspace v n).map f ≤ f.krylovSubspace v (n + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  change f ((f ^ k) v) ∈ f.krylovSubspace v (n + 1)
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hk)

private lemma lanczosP_and_lanczosQ_mem_krylovSubspace (α : ℝ) (S : Matrix I I ℝ)
    (p₁ : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
      lanczosP S p₁ k ∈
          Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ k ∧
        lanczosQ S p₁ k ∈
          Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ k := by
  let A := α • (1 : Matrix I I ℝ) + S
  let f : Module.End ℝ (EuclideanSpace ℝ I) := A.toEuclideanLin
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have hp1 : lanczosP S p₁ 1 ∈ f.krylovSubspace p₁ 1 := by
        rw [lanczosP_one]
        exact f.mem_krylovSubspace_self le_rfl
      refine ⟨hp1, ?_⟩
      rw [lanczosQ_succ]
      exact Submodule.smul_mem _ _ hp1
    | m + 2 =>
      have hqm1 : lanczosQ S p₁ (m + 1) ∈ f.krylovSubspace p₁ (m + 1) :=
        (ih (m + 1) (by omega)).2
      have hqm : lanczosQ S p₁ m ∈ f.krylovSubspace p₁ m := (ih m (by omega)).2
      have hqm_le : lanczosQ S p₁ m ∈ f.krylovSubspace p₁ (m + 2) :=
        Module.End.krylovSubspace_mono f p₁ (by omega) hqm
      have hqm1_le : lanczosQ S p₁ (m + 1) ∈ f.krylovSubspace p₁ (m + 2) :=
        Module.End.krylovSubspace_mono f p₁ (by omega) hqm1
      have hAq : f (lanczosQ S p₁ (m + 1)) ∈ f.krylovSubspace p₁ (m + 2) :=
        map_krylovSubspace_le_succ f p₁ (m + 1) (Submodule.mem_map_of_mem hqm1)
      have hSq : S.toEuclideanLin (lanczosQ S p₁ (m + 1)) ∈ f.krylovSubspace p₁ (m + 2) := by
        have h1 : (1 : Matrix I I ℝ).toEuclideanLin (lanczosQ S p₁ (m + 1)) =
            lanczosQ S p₁ (m + 1) := by
          ext i; simp
        have hsplit : S.toEuclideanLin (lanczosQ S p₁ (m + 1)) =
            f (lanczosQ S p₁ (m + 1)) - α • lanczosQ S p₁ (m + 1) := by
          dsimp only [f, A]
          rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1]
          abel
        rw [hsplit]
        exact Submodule.sub_mem _ hAq (Submodule.smul_mem _ _ hqm1_le)
      have hp_mem : lanczosP S p₁ (m + 2) ∈ f.krylovSubspace p₁ (m + 2) := by
        rw [lanczosP_add_two]
        exact Submodule.sub_mem _ hSq (Submodule.smul_mem _ _ hqm_le)
      refine ⟨hp_mem, ?_⟩
      rw [lanczosQ_succ]
      exact Submodule.smul_mem _ _ hp_mem

/-- Every SSS Lanczos vector `q_k` (`k ≤ j`) lies in `krylovSubspace (α • 1 + S) p₁ j`. -/
theorem lanczosQ_mem_krylovSubspace (α : ℝ) (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I)
    {k j : ℕ} (hkj : k ≤ j) :
    lanczosQ S p₁ k ∈
      Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j :=
  Module.End.krylovSubspace_mono _ p₁ hkj (lanczosP_and_lanczosQ_mem_krylovSubspace α S p₁ k).2

private lemma shifted_toEuclideanLin_lanczosQ_mem_span (α : ℝ) (S : Matrix I I ℝ)
    (p₁ : EuclideanSpace ℝ I) (m : ℕ) (c : Fin (m + 1)) :
    (α • (1 : Matrix I I ℝ) + S).toEuclideanLin (lanczosQ S p₁ (c + 1)) ∈
      Submodule.span ℝ (Set.range fun d : Fin (m + 2) ↦ lanczosQ S p₁ (d + 1)) := by
  rw [shifted_toEuclideanLin_lanczosQ_succ]
  have h1 : lanczosQ S p₁ ((c : ℕ) + 1) ∈
      Submodule.span ℝ (Set.range fun d : Fin (m + 2) ↦ lanczosQ S p₁ (d + 1)) :=
    Submodule.subset_span ⟨c.castSucc, rfl⟩
  have h2 : lanczosQ S p₁ ((c : ℕ) + 2) ∈
      Submodule.span ℝ (Set.range fun d : Fin (m + 2) ↦ lanczosQ S p₁ (d + 1)) :=
    Submodule.subset_span ⟨c.succ, rfl⟩
  have h0 : lanczosQ S p₁ (c : ℕ) ∈
      Submodule.span ℝ (Set.range fun d : Fin (m + 2) ↦ lanczosQ S p₁ (d + 1)) := by
    cases hcn : (c : ℕ) with
    | zero => rw [lanczosQ_zero]; exact Submodule.zero_mem _
    | succ r => exact Submodule.subset_span ⟨⟨r, by omega⟩, rfl⟩
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)

private lemma pow_apply_mem_span_lanczosQ (α : ℝ) (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I) :
    ∀ r : ℕ, ((α • (1 : Matrix I I ℝ) + S).toEuclideanLin ^ r) p₁ ∈
      Submodule.span ℝ (Set.range fun c : Fin (r + 1) ↦ lanczosQ S p₁ (c + 1))
  | 0 => by
    have hp1 : p₁ = -(lanczosBeta S p₁ 1 • lanczosQ S p₁ 1) := by
      rw [lanczosQ_smul_beta, lanczosP_one]
    rw [pow_zero, one_apply_eq_self]
    conv_rhs => rw [hp1]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  | r + 1 => by
    rw [pow_succ', mul_apply_eq_comp]
    have hprev := pow_apply_mem_span_lanczosQ α S p₁ r
    have hmap : (Submodule.span ℝ
        (Set.range fun c : Fin (r + 1) ↦ lanczosQ S p₁ (c + 1))).map
          (α • (1 : Matrix I I ℝ) + S).toEuclideanLin ≤
        Submodule.span ℝ (Set.range fun d : Fin (r + 2) ↦ lanczosQ S p₁ (d + 1)) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact shifted_toEuclideanLin_lanczosQ_mem_span α S p₁ r c
    exact hmap (Submodule.mem_map_of_mem hprev)

/-- Unconditional Krylov span identity: for every `α`, `S`, `p₁`, and `j`, the first `j` SSS
Lanczos vectors `q_1, ..., q_j` span `krylovSubspace (α • 1 + S) p₁ j`. -/
theorem span_lanczosQ_eq_krylovSubspace (α : ℝ) (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I)
    (j : ℕ) :
    Submodule.span ℝ (Set.range fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) =
      Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact lanczosQ_mem_krylovSubspace α S p₁ (by omega : (c : ℕ) + 1 ≤ j)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    have hrj : r + 1 ≤ j := hr
    have hmono : Submodule.span ℝ (Set.range fun c : Fin (r + 1) ↦ lanczosQ S p₁ (c + 1)) ≤
        Submodule.span ℝ (Set.range fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact Submodule.subset_span ⟨⟨(c : ℕ), by omega⟩, rfl⟩
    exact hmono (pow_apply_mem_span_lanczosQ α S p₁ r)

/-- Shift-normalization invariance: `K_j(A, q_1) = K_j(A, p_1)`. -/
theorem krylovSubspace_lanczosQ_one_eq (α : ℝ) (S : Matrix I I ℝ) (p₁ : EuclideanSpace ℝ I)
    (j : ℕ) :
    Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin
        (lanczosQ S p₁ 1) j =
      Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j := by
  let f : Module.End ℝ (EuclideanSpace ℝ I) := (α • (1 : Matrix I I ℝ) + S).toEuclideanLin
  have hp1 : p₁ = -(lanczosBeta S p₁ 1 • lanczosQ S p₁ 1) := by
    rw [lanczosQ_smul_beta, lanczosP_one]
  refine le_antisymm ?_ ?_
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    rw [lanczosQ_succ, show (0 + 1 : ℕ) = 1 from rfl, lanczosP_one, map_smul]
    exact Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace p₁ hr)
  · rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    conv_rhs => rw [hp1, map_neg, map_smul]
    exact neg_mem (Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace _ hr))

/-- Linear independence of `(q_1, ..., q_j)` under `IsSkewSymm S` and non-breakdown `β_k ≠ 0`
(`1 ≤ k ≤ j`). -/
theorem linearIndependent_lanczosQ {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    LinearIndependent ℝ (fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) :=
  (orthonormal_lanczosQ hS hβ).linearIndependent

/-- Full Krylov dimension `finrank ℝ (K_j(A, p_1)) = j` under `IsSkewSymm S` and non-breakdown
`β_k ≠ 0` (`1 ≤ k ≤ j`). -/
theorem finrank_krylovSubspace_eq_of_lanczosBeta_ne_zero (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {p₁ : EuclideanSpace ℝ I} {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    Module.finrank ℝ
        (Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j) = j := by
  rw [← span_lanczosQ_eq_krylovSubspace α S p₁ j,
    finrank_span_eq_card (linearIndependent_lanczosQ hS hβ), Fintype.card_fin]

/-- Explicit orthonormal basis of `K_j(α • 1 + S, p₁)` formed by the SSS Lanczos vectors
`(q_1, ..., q_j)` under `IsSkewSymm S` and non-breakdown `β_k ≠ 0` (`1 ≤ k ≤ j`). -/
def lanczosOrthonormalBasis (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    OrthonormalBasis (Fin j) ℝ
      (Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j) :=
  let K := Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j
  let v : Fin j → K :=
    fun c ↦ ⟨lanczosQ S p₁ (c + 1), lanczosQ_mem_krylovSubspace α S p₁ (by omega)⟩
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro c d
    exact (orthonormal_iff_ite.mp (orthonormal_lanczosQ hS hβ)) c d
  have hK_eq : Submodule.span ℝ (Set.range fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) = K :=
    span_lanczosQ_eq_krylovSubspace α S p₁ j
  have hmem_span : ∀ y : EuclideanSpace ℝ I,
      y ∈ Submodule.span ℝ (Set.range fun c : Fin j ↦ lanczosQ S p₁ (c + 1)) →
      ∀ hy : y ∈ K, (⟨y, hy⟩ : K) ∈ Submodule.span ℝ (Set.range v) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      intro _
      rcases hz with ⟨c, rfl⟩
      exact Submodule.subset_span ⟨c, rfl⟩
    | zero =>
      intro _
      exact Submodule.zero_mem _
    | add x₁ x₂ hx₁ hx₂ ha hb =>
      intro _
      have hx₁K : x₁ ∈ K := by rw [← hK_eq]; exact hx₁
      have hx₂K : x₂ ∈ K := by rw [← hK_eq]; exact hx₂
      exact Submodule.add_mem _ (ha hx₁K) (hb hx₂K)
    | smul a x hx ha =>
      intro _
      have hxK : x ∈ K := by rw [← hK_eq]; exact hx
      exact Submodule.smul_mem _ a (ha hxK)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    exact hmem_span x (by rw [hK_eq]; exact hx) hx
  OrthonormalBasis.mk hon hsp

/-- Coordinate coercion for `lanczosOrthonormalBasis`: the `c`-th basis vector equals
`lanczosQ S p₁ (c + 1)`. -/
@[simp]
theorem coe_lanczosOrthonormalBasis (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0)
    (c : Fin j) :
    ((lanczosOrthonormalBasis α hS hβ c :
      Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j) :
        EuclideanSpace ℝ I) =
      lanczosQ S p₁ (c + 1) := by
  simp [lanczosOrthonormalBasis]

end KrylovBasis

/-! ### 5. Equivalence with Modified Gram--Schmidt Arnoldi -/

section ArnoldiEquivalence

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma neg_one_pow_succ_mul_self (n : ℕ) :
    ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma arnoldi_lanczos_aux (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (p₁ : EuclideanSpace ℝ I) :
    ∀ r : ℕ, (∀ k, 1 ≤ k → k ≤ r + 1 → lanczosBeta S p₁ k ≠ 0) →
      lanczosQ S p₁ (r + 1) =
          (-1 : ℝ) ^ (r + 1) • Matrix.arnoldiVec (α • (1 : Matrix I I ℝ) + S) p₁ r ∧
        (∀ s : Fin (r + 1),
          Matrix.arnoldiColCoeff (α • (1 : Matrix I I ℝ) + S) p₁ r s =
            if (s : ℕ) = r then α
            else if (s : ℕ) + 1 = r then -lanczosBeta S p₁ (r + 1)
            else 0) ∧
        Matrix.arnoldiRes (α • (1 : Matrix I I ℝ) + S) p₁ r =
          (-1 : ℝ) ^ (r + 1) • lanczosP S p₁ (r + 2) ∧
        Matrix.arnoldiSubdiag (α • (1 : Matrix I I ℝ) + S) p₁ r = lanczosBeta S p₁ (r + 2) := by
  let A := α • (1 : Matrix I I ℝ) + S
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hβ
    have hq_le : ∀ s : ℕ, s ≤ r →
        lanczosQ S p₁ (s + 1) = (-1 : ℝ) ^ (s + 1) • Matrix.arnoldiVec A p₁ s := by
      intro s hs
      cases s with
      | zero =>
        rw [lanczosQ_succ, Matrix.arnoldiVec_zero, lanczosP_one, lanczosBeta_one]
        simp [pow_one, neg_smul]
      | succ m =>
        have hβm : ∀ k, 1 ≤ k → k ≤ m + 1 → lanczosBeta S p₁ k ≠ 0 :=
          fun k hk1 hkm ↦ hβ k hk1 (by omega)
        obtain ⟨_, _, hres_m, hsub_m⟩ := ih m (by omega) hβm
        rw [Matrix.arnoldiVec_succ, hsub_m, hres_m, smul_smul, smul_smul, lanczosQ_succ,
          show m + 1 + 1 = m + 2 from rfl]
        congr 1
        change -(lanczosBeta S p₁ (m + 2))⁻¹ =
          (-1 : ℝ) ^ (m + 2) * (lanczosBeta S p₁ (m + 2))⁻¹ * (-1 : ℝ) ^ (m + 1)
        rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, pow_succ (_ : ℝ) (m + 1)]
        calc -(lanczosBeta S p₁ (m + 2))⁻¹
            = (1 * (-1 : ℝ)) * (lanczosBeta S p₁ (m + 2))⁻¹ := by ring
          _ = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) * (-1 : ℝ)) *
                (lanczosBeta S p₁ (m + 2))⁻¹ := by rw [neg_one_pow_succ_mul_self]
          _ = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) * (lanczosBeta S p₁ (m + 2))⁻¹ *
                (-1 : ℝ) ^ (m + 1) := by ring
    have harn_eq : ∀ s : Fin (r + 1),
        Matrix.arnoldiVec A p₁ s = (-1 : ℝ) ^ ((s : ℕ) + 1) • lanczosQ S p₁ ((s : ℕ) + 1) := by
      intro s
      rw [hq_le s (Nat.lt_succ_iff.mp s.2), smul_smul, neg_one_pow_succ_mul_self s, one_smul]
    have hq_orth : Orthonormal ℝ (fun s : Fin (r + 1) ↦ lanczosQ S p₁ ((s : ℕ) + 1)) :=
      orthonormal_lanczosQ hS hβ
    have harn_pair : Pairwise fun a b : Fin (r + 1) ↦
        ⟪Matrix.arnoldiVec A p₁ a, Matrix.arnoldiVec A p₁ b⟫_ℝ = 0 := by
      intro a b hab
      rw [harn_eq a, harn_eq b, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, (orthonormal_iff_ite.mp hq_orth) a b]
      simp [hab]
    have hcoeff : ∀ s : Fin (r + 1),
        Matrix.arnoldiColCoeff A p₁ r s =
          if (s : ℕ) = r then α
          else if (s : ℕ) + 1 = r then -lanczosBeta S p₁ (r + 1)
          else 0 := by
      intro s
      have hlast_r : Matrix.arnoldiVec A p₁ r =
          (-1 : ℝ) ^ (r + 1) • lanczosQ S p₁ (r + 1) := by
        simpa using harn_eq (Fin.last r)
      rw [Matrix.arnoldiColCoeff_apply,
        InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal harn_pair,
        harn_eq s, hlast_r, map_smul,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        shifted_toEuclideanLin_lanczosQ_succ, inner_sub_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right]
      have hp_orth : ⟪lanczosQ S p₁ ((s : ℕ) + 1), lanczosQ S p₁ (r + 2)⟫_ℝ = 0 :=
        inner_lanczosQ_succ hS hβ (by omega) s.isLt
      have hdiag_orth : ⟪lanczosQ S p₁ ((s : ℕ) + 1), lanczosQ S p₁ (r + 1)⟫_ℝ =
          if (s : ℕ) = r then 1 else 0 := by
        have h := inner_lanczosQ_eq_ite hS hβ (by omega : 1 ≤ (s : ℕ) + 1)
          s.isLt (by omega : 1 ≤ r + 1) le_rfl
        simpa using h
      have hprev_orth : ⟪lanczosQ S p₁ ((s : ℕ) + 1), lanczosQ S p₁ r⟫_ℝ =
          if (s : ℕ) + 1 = r then 1 else 0 := by
        by_cases hr0 : r = 0
        · simp [hr0, lanczosQ_zero]
        · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
          have h := inner_lanczosQ_eq_ite hS hβ (by omega : 1 ≤ (s : ℕ) + 1) (by omega)
            hr1 (Nat.le_succ r)
          exact h
      rw [hp_orth, hdiag_orth, hprev_orth]
      by_cases h1 : (s : ℕ) = r
      · simp only [h1, Nat.add_one_ne_self, ↓reduceIte]
        rw [show (-1 : ℝ) ^ (r + 1) * ((-1 : ℝ) ^ (r + 1) *
            (lanczosBeta S p₁ (r + 1) * 0 + α * 1 - lanczosBeta S p₁ (r + 2) * 0)) =
            ((-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1)) * α by ring,
          neg_one_pow_succ_mul_self, one_mul]
      · by_cases h2 : (s : ℕ) + 1 = r
        · have hs_r : (-1 : ℝ) ^ ((s : ℕ) + 1) * (-1 : ℝ) ^ (r + 1) = -1 := by
            have hpow : (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ ((s : ℕ) + 1) * (-1 : ℝ) := by
              conv_lhs => rw [show r + 1 = ((s : ℕ) + 1) + 1 from congr_arg Nat.succ h2.symm]
              exact pow_succ _ _
            rw [hpow, ← mul_assoc, neg_one_pow_succ_mul_self, one_mul]
          rw [show (-1 : ℝ) ^ ((s : ℕ) + 1) * ((-1 : ℝ) ^ (r + 1) *
              (lanczosBeta S p₁ (r + 1) * (if (s : ℕ) + 1 = r then 1 else 0) +
                α * (if (s : ℕ) = r then 1 else 0) - lanczosBeta S p₁ (r + 2) * 0)) =
              ((-1 : ℝ) ^ ((s : ℕ) + 1) * (-1 : ℝ) ^ (r + 1)) *
                (lanczosBeta S p₁ (r + 1) * (if (s : ℕ) + 1 = r then 1 else 0) +
                  α * (if (s : ℕ) = r then 1 else 0)) by ring,
            hs_r]
          simp only [h1, h2, ↓reduceIte]
          ring
        · simp only [h1, h2, ↓reduceIte]
          ring
    have hres : Matrix.arnoldiRes A p₁ r = (-1 : ℝ) ^ (r + 1) • lanczosP S p₁ (r + 2) := by
      rw [Matrix.arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum]
      simp_rw [← Matrix.arnoldiColCoeff_apply, hcoeff]
      have hsum : ∑ s : Fin (r + 1),
          (if (s : ℕ) = r then α else if (s : ℕ) + 1 = r then -lanczosBeta S p₁ (r + 1) else 0) •
            Matrix.arnoldiVec A p₁ s =
          (-1 : ℝ) ^ (r + 1) •
            (lanczosBeta S p₁ (r + 1) • lanczosQ S p₁ r + α • lanczosQ S p₁ (r + 1)) := by
        cases r with
        | zero =>
          rw [Fin.sum_univ_one]
          simp [lanczosQ_zero, smul_smul]
        | succ m =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hzero : ∑ s : Fin m,
              (if (s.castSucc.castSucc : ℕ) = m + 1 then α
                else if (s.castSucc.castSucc : ℕ) + 1 = m + 1 then -lanczosBeta S p₁ (m + 2)
                else 0) •
                Matrix.arnoldiVec A p₁ s.castSucc.castSucc = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hs1 : (s.castSucc.castSucc : ℕ) ≠ m + 1 := by simp; omega
            have hs2 : (s.castSucc.castSucc : ℕ) + 1 ≠ m + 1 := by simp; omega
            simp only [hs1, hs2, ↓reduceIte, zero_smul]
          have hmid : (if ((Fin.last m).castSucc : ℕ) = m + 1 then α
                else if ((Fin.last m).castSucc : ℕ) + 1 = m + 1 then -lanczosBeta S p₁ (m + 2)
                else 0) •
                Matrix.arnoldiVec A p₁ (Fin.last m).castSucc =
              (-1 : ℝ) ^ (m + 2) • (lanczosBeta S p₁ (m + 2) • lanczosQ S p₁ (m + 1)) := by
            have hm1 : ((Fin.last m).castSucc : ℕ) ≠ m + 1 := by simp
            have hm2 : ((Fin.last m).castSucc : ℕ) + 1 = m + 1 := by simp
            simp only [hm1, hm2, ↓reduceIte]
            rw [harn_eq (Fin.last m).castSucc, Fin.val_castSucc, Fin.val_last, smul_smul,
              smul_smul]
            congr 1
            rw [pow_succ (_ : ℝ) (m + 1)]
            ring
          have hlast : (if (Fin.last (m + 1) : ℕ) = m + 1 then α
                else if (Fin.last (m + 1) : ℕ) + 1 = m + 1 then -lanczosBeta S p₁ (m + 2)
                else 0) •
                Matrix.arnoldiVec A p₁ (Fin.last (m + 1)) =
              (-1 : ℝ) ^ (m + 2) • (α • lanczosQ S p₁ (m + 2)) := by
            have hl1 : (Fin.last (m + 1) : ℕ) = m + 1 := by simp
            simp only [hl1, ↓reduceIte]
            have harn_last := harn_eq (Fin.last (m + 1))
            rw [Fin.val_last] at harn_last
            rw [harn_last, smul_smul, smul_smul, mul_comm]
          rw [hzero, zero_add, hmid, hlast, ← smul_add]
      have hlast_vec : Matrix.arnoldiVec A p₁ r =
          (-1 : ℝ) ^ (r + 1) • lanczosQ S p₁ (r + 1) := by
        simpa using harn_eq (Fin.last r)
      rw [hsum, hlast_vec, map_smul, shifted_toEuclideanLin_lanczosQ_succ, ← smul_sub,
        show (lanczosBeta S p₁ (r + 1) • lanczosQ S p₁ r + α • lanczosQ S p₁ (r + 1) -
            lanczosBeta S p₁ (r + 2) • lanczosQ S p₁ (r + 2)) -
          (lanczosBeta S p₁ (r + 1) • lanczosQ S p₁ r + α • lanczosQ S p₁ (r + 1)) =
          -(lanczosBeta S p₁ (r + 2) • lanczosQ S p₁ (r + 2)) by abel,
        lanczosQ_smul_beta]
    have hsub : Matrix.arnoldiSubdiag A p₁ r = lanczosBeta S p₁ (r + 2) := by
      rw [Matrix.arnoldiSubdiag_def, hres, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, ← lanczosBeta_def]
    exact ⟨hq_le r le_rfl, hcoeff, hres, hsub⟩

/-- Exact vector equivalence between SSS Lanczos and Modified Gram--Schmidt Arnoldi:
`lanczosQ S p₁ (r + 1) = (-1 : ℝ) ^ (r + 1) • arnoldiVec (α • 1 + S) p₁ r`. -/
theorem lanczosQ_eq_neg_one_pow_smul_arnoldiVec (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j r : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) (hr : r < j) :
    lanczosQ S p₁ (r + 1) =
      (-1 : ℝ) ^ (r + 1) • Matrix.arnoldiVec (α • (1 : Matrix I I ℝ) + S) p₁ r :=
  (arnoldi_lanczos_aux α hS p₁ r (fun k hk1 hkr ↦ hβ k hk1 (by omega))).1

/-- Reverse vector equivalence:
`arnoldiVec (α • 1 + S) p₁ r = (-1 : ℝ) ^ (r + 1) • lanczosQ S p₁ (r + 1)`. -/
theorem arnoldiVec_eq_neg_one_pow_smul_lanczosQ (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j r : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) (hr : r < j) :
    Matrix.arnoldiVec (α • (1 : Matrix I I ℝ) + S) p₁ r =
      (-1 : ℝ) ^ (r + 1) • lanczosQ S p₁ (r + 1) := by
  rw [lanczosQ_eq_neg_one_pow_smul_arnoldiVec α hS hβ hr, smul_smul,
    neg_one_pow_succ_mul_self, one_smul]

/-- Exact subdiagonal norm equivalence: `arnoldiSubdiag (α • 1 + S) p₁ r = lanczosBeta S p₁ (r + 2)`
for all `r < j` (including `r = j - 1` at breakdown). -/
theorem arnoldiSubdiag_eq_lanczosBeta (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j r : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) (hr : r < j) :
    Matrix.arnoldiSubdiag (α • (1 : Matrix I I ℝ) + S) p₁ r = lanczosBeta S p₁ (r + 2) :=
  (arnoldi_lanczos_aux α hS p₁ r (fun k hk1 hkr ↦ hβ k hk1 (by omega))).2.2.2

/-- Exact Arnoldi column-coefficient formula for SSS matrices:
only the diagonal (`α`) and first superdiagonal (`-β_{r+1}`) entries are nonzero. -/
theorem arnoldiColCoeff_eq_extendedRitz (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j r : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) (hr : r < j) (s : Fin (r + 1)) :
    Matrix.arnoldiColCoeff (α • (1 : Matrix I I ℝ) + S) p₁ r s =
      if (s : ℕ) = r then α
      else if (s : ℕ) + 1 = r then -lanczosBeta S p₁ (r + 1)
      else 0 :=
  (arnoldi_lanczos_aux α hS p₁ r (fun k hk1 hkr ↦ hβ k hk1 (by omega))).2.1 s

/-- Matrix basis equivalence: `lanczosMatQ S p₁ j = arnoldiQ (α • 1 + S) p₁ j * D`, where
`D = diag((-1)^(c+1))` is the alternating-sign involution. -/
theorem lanczosMatQ_eq_arnoldiQ_mul_diagonal (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    lanczosMatQ S p₁ j =
      Matrix.arnoldiQ (α • (1 : Matrix I I ℝ) + S) p₁ j *
        Matrix.diagonal (fun c : Fin j ↦ (-1 : ℝ) ^ ((c : ℕ) + 1)) := by
  ext i c
  rw [lanczosMatQ_apply, lanczosQ_eq_neg_one_pow_smul_arnoldiVec α hS hβ c.2, PiLp.smul_apply,
    smul_eq_mul, Matrix.mul_diagonal, Matrix.arnoldiQ_apply, mul_comm]

/-- Reverse matrix basis equivalence: `arnoldiQ (α • 1 + S) p₁ j = lanczosMatQ S p₁ j * D`. -/
theorem arnoldiQ_eq_lanczosMatQ_mul_diagonal (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    Matrix.arnoldiQ (α • (1 : Matrix I I ℝ) + S) p₁ j =
      lanczosMatQ S p₁ j *
        Matrix.diagonal (fun c : Fin j ↦ (-1 : ℝ) ^ ((c : ℕ) + 1)) := by
  rw [lanczosMatQ_eq_arnoldiQ_mul_diagonal α hS hβ, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  have h1 : (fun c : Fin j ↦ (-1 : ℝ) ^ ((c : ℕ) + 1) * (-1 : ℝ) ^ ((c : ℕ) + 1)) = 1 := by
    ext c
    exact neg_one_pow_succ_mul_self c
  rw [h1]
  simp

/-- Hessenberg equivalence: for `A = α • 1 + S` with `IsSkewSymm S`, the Arnoldi upper-Hessenberg
matrix `arnoldiH A p₁ j` equals `D * (extendedRitz α (lanczosBeta S p₁) j).topSquare * D`, where
`D = diag((-1)^(c+1))` (diagonal `α`, subdiagonal `+β_{c+2}`, superdiagonal `-β_{s+2}`). -/
theorem arnoldiH_eq_diagonal_mul_extendedRitz_topSquare (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {p₁ : EuclideanSpace ℝ I} {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    let D : Matrix (Fin j) (Fin j) ℝ :=
      Matrix.diagonal (fun c : Fin j ↦ (-1 : ℝ) ^ ((c : ℕ) + 1))
    Matrix.arnoldiH (α • (1 : Matrix I I ℝ) + S) p₁ j =
      D * (extendedRitz α (lanczosBeta S p₁) j).topSquare * D := by
  intro D
  ext s c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, topSquare_apply]
  by_cases hsc : (s : ℕ) ≤ (c : ℕ)
  · rw [Matrix.arnoldiH_apply_of_le _ _ hsc,
      arnoldiColCoeff_eq_extendedRitz α hS hβ c.2 ⟨s, Nat.lt_succ_of_le hsc⟩]
    by_cases h1 : (s : ℕ) = (c : ℕ)
    · have hsc_eq : s = c := Fin.ext h1
      subst hsc_eq
      rw [extendedRitz_apply_castSucc]
      simp [mul_right_comm _ α, neg_one_pow_succ_mul_self]
    · by_cases h2 : (s : ℕ) + 1 = (c : ℕ)
      · rw [extendedRitz_apply_superdiag α (lanczosBeta S p₁) h2]
        have hc_eq : (c : ℕ) = (s : ℕ) + 1 := h2.symm
        simp only [h1, h2, ↓reduceIte]
        rw [hc_eq, pow_succ (_ : ℝ) ((s : ℕ) + 1)]
        calc -lanczosBeta S p₁ ((s : ℕ) + 2)
            = lanczosBeta S p₁ ((s : ℕ) + 2) * (1 * (-1 : ℝ)) := by ring
          _ = lanczosBeta S p₁ ((s : ℕ) + 2) *
                (((-1 : ℝ) ^ ((s : ℕ) + 1) * (-1 : ℝ) ^ ((s : ℕ) + 1)) * (-1 : ℝ)) := by
                rw [neg_one_pow_succ_mul_self]
          _ = (-1 : ℝ) ^ ((s : ℕ) + 1) * lanczosBeta S p₁ ((s : ℕ) + 2) *
                ((-1 : ℝ) ^ ((s : ℕ) + 1) * (-1 : ℝ)) := by ring
      · rw [extendedRitz_apply_of_off_tridiag _ _ (Or.inr (by simp; omega))]
        simp only [h1, h2, ↓reduceIte]
        ring
  · have hlt : (c : ℕ) < (s : ℕ) := Nat.lt_of_not_ge hsc
    by_cases hsub : (s : ℕ) = (c : ℕ) + 1
    · have hs_eq : s.castSucc = c.succ := Fin.ext (by simp [hsub])
      rw [Matrix.arnoldiH_apply_subdiag _ _ hsub, arnoldiSubdiag_eq_lanczosBeta α hS hβ c.2,
        hs_eq, extendedRitz_apply_succ]
      rw [hsub, pow_succ (_ : ℝ) ((c : ℕ) + 1)]
      calc lanczosBeta S p₁ ((c : ℕ) + 2)
          = (-lanczosBeta S p₁ ((c : ℕ) + 2)) * (1 * (-1 : ℝ)) := by ring
        _ = (-lanczosBeta S p₁ ((c : ℕ) + 2)) *
              (((-1 : ℝ) ^ ((c : ℕ) + 1) * (-1 : ℝ) ^ ((c : ℕ) + 1)) * (-1 : ℝ)) := by
              rw [neg_one_pow_succ_mul_self]
        _ = (-1 : ℝ) ^ ((c : ℕ) + 1) * (-1 : ℝ) * (-lanczosBeta S p₁ ((c : ℕ) + 2)) *
              (-1 : ℝ) ^ ((c : ℕ) + 1) := by ring
    · have hgt : (c : ℕ) + 1 < (s : ℕ) := by omega
      rw [Matrix.arnoldiH_apply_of_gt_succ _ _ hgt,
        extendedRitz_apply_of_off_tridiag _ _ (Or.inl (by simp; omega))]
      ring

/-- Consequently, `arnoldiH (α • 1 + S) p₁ j` is tridiagonal (`Matrix.IsTridiagonal`) when `S`
is skew-symmetric and `β_k ≠ 0` (`1 ≤ k ≤ j`). -/
theorem isTridiagonal_arnoldiH_of_isSkewSymm (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    {p₁ : EuclideanSpace ℝ I} {j : ℕ} (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0) :
    (Matrix.arnoldiH (α • (1 : Matrix I I ℝ) + S) p₁ j).IsTridiagonal := by
  rw [arnoldiH_eq_diagonal_mul_extendedRitz_topSquare α hS hβ, Matrix.isTridiagonal_iff]
  intro s c hsc
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, topSquare_apply,
    extendedRitz_apply_of_off_tridiag _ _ (by simpa using hsc.symm)]
  ring

/-- Complete non-breakdown equivalence: for every `j : ℕ`, `K_j(α • 1 + S, p₁)` has full
dimension `j` if and only if `lanczosBeta S p₁ k ≠ 0` for all `1 ≤ k ≤ j`. -/
theorem finrank_krylovSubspace_eq_iff_lanczosBeta_ne_zero (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) (p₁ : EuclideanSpace ℝ I) (j : ℕ) :
    Module.finrank ℝ
        (Module.End.krylovSubspace (α • (1 : Matrix I I ℝ) + S).toEuclideanLin p₁ j) = j ↔
      ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S p₁ k ≠ 0 := by
  refine ⟨fun hdim ↦ ?_, finrank_krylovSubspace_eq_of_lanczosBeta_ne_zero α hS⟩
  cases j with
  | zero => intro k hk1 hk0; omega
  | succ m =>
    have harn := (Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero
      (A := α • (1 : Matrix I I ℝ) + S) (v := p₁) (j := m + 1) (by omega)).mp hdim
    intro k hk1 hkm
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [lanczosBeta_one]
        exact norm_ne_zero_iff.mpr harn.1
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have hβ_prev : ∀ t, 1 ≤ t → t ≤ r + 1 → lanczosBeta S p₁ t ≠ 0 :=
          fun t ht1 htr ↦ ih t (by omega) ht1 (by omega)
        rw [← arnoldiSubdiag_eq_lanczosBeta α hS hβ_prev (r := r) (j := r + 1) (by omega)]
        exact harn.2 r (by omega)

end ArnoldiEquivalence

/-! ### 6. Concrete Non-Vacuity Witness on `Fin 3` -/

section Witnesses

/-- Non-degenerate `3 × 3` skew-symmetric matrix `![![0, -1, 0], ![1, 0, -2], ![0, 2, 0]]`. -/
def finThreeLanczosSkewWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, -2], ![0, 2, 0]]

/-- Definitional expansion of `finThreeLanczosSkewWitness`. -/
theorem finThreeLanczosSkewWitness_def :
    finThreeLanczosSkewWitness = Matrix.of ![![0, -1, 0], ![1, 0, -2], ![0, 2, 0]] := rfl

/-- Entrywise evaluation formula for `finThreeLanczosSkewWitness`. -/
@[simp, grind =]
theorem finThreeLanczosSkewWitness_apply (i j : Fin 3) :
    finThreeLanczosSkewWitness i j = ![![0, -1, 0], ![1, 0, -2], ![0, 2, 0]] i j := rfl

theorem isSkewSymm_finThreeLanczosSkewWitness : IsSkewSymm finThreeLanczosSkewWitness := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Concrete `Fin 3` benchmark for shifted skew-symmetric Lanczos with `α = 1`, `p₁ = e₀`:
realizes `β_1 = 1, β_2 = 1, β_3 = 2`, happy breakdown `β_4 = 0`, 2-step `IsRectArnoldi`,
3-step invariant `IsArnoldiDecomp`, full 3D Krylov span, and exact Arnoldi subdiagonal
coincidence (`arnoldiSubdiag 0 = 1`, `arnoldiSubdiag 1 = 2`). -/
theorem finThreeLanczos_benchmark :
    let S := finThreeLanczosSkewWitness
    let A := (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + S
    let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    lanczosBeta S p₁ 1 = 1 ∧
      lanczosBeta S p₁ 2 = 1 ∧
      lanczosBeta S p₁ 3 = 2 ∧
      lanczosBeta S p₁ 4 = 0 ∧
      A.IsRectArnoldi (lanczosMatQ S p₁ 3) (extendedRitz 1 (lanczosBeta S p₁) 2) ∧
      A.IsArnoldiDecomp (lanczosMatQ S p₁ 3) (extendedRitz 1 (lanczosBeta S p₁) 3).topSquare
        0 (lanczosQ S p₁ 4) ∧
      Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin p₁ 3) = 3 ∧
      Matrix.arnoldiSubdiag A p₁ 0 = 1 ∧
      Matrix.arnoldiSubdiag A p₁ 1 = 2 := by
  intro S A p₁
  have hp1_norm : ‖p₁‖ = 1 := by simp [p₁]
  have hβ1 : lanczosBeta S p₁ 1 = 1 := by rw [lanczosBeta_one, hp1_norm]
  have hq1 : lanczosQ S p₁ 1 = EuclideanSpace.single 0 (-1) := by
    rw [lanczosQ_succ, hβ1, lanczosP_one]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [p₁, EuclideanSpace.single]
  have hp2 : lanczosP S p₁ 2 = EuclideanSpace.single 1 (-1) := by
    rw [lanczosP_add_two, lanczosQ_zero, smul_zero, sub_zero, hq1]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [S, finThreeLanczosSkewWitness, toEuclideanLin, toLpLin_apply,
      EuclideanSpace.single]
  have hp2_norm : ‖EuclideanSpace.single (1 : Fin 3) (-1 : ℝ)‖ = 1 := by simp
  have hβ2 : lanczosBeta S p₁ 2 = 1 := by rw [lanczosBeta_def, hp2]; exact hp2_norm
  have hq2 : lanczosQ S p₁ 2 = EuclideanSpace.single 1 1 := by
    rw [lanczosQ_succ, hβ2, hp2]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hp3 : lanczosP S p₁ 3 = EuclideanSpace.single 2 2 := by
    rw [lanczosP_add_two, hq1, hq2, hβ2, one_smul]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [S, finThreeLanczosSkewWitness, toEuclideanLin, toLpLin_apply,
      EuclideanSpace.single]
  have hp3_norm : ‖EuclideanSpace.single (2 : Fin 3) (2 : ℝ)‖ = 2 := by simp
  have hβ3 : lanczosBeta S p₁ 3 = 2 := by rw [lanczosBeta_def, hp3]; exact hp3_norm
  have hq3 : lanczosQ S p₁ 3 = EuclideanSpace.single 2 (-1) := by
    rw [lanczosQ_succ, hβ3, hp3]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  have hp4 : lanczosP S p₁ 4 = 0 := by
    rw [lanczosP_add_two, hq2, hq3, hβ3]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [S, finThreeLanczosSkewWitness, toEuclideanLin, toLpLin_apply,
      EuclideanSpace.single]
  have hβ4 : lanczosBeta S p₁ 4 = 0 := by rw [lanczosBeta_def, hp4, norm_zero]
  have hβ_nz : ∀ k, 1 ≤ k → k ≤ 3 → lanczosBeta S p₁ k ≠ 0 := by
    intro k hk1 hk3
    interval_cases k
    · rw [hβ1]; norm_num
    · rw [hβ2]; norm_num
    · rw [hβ3]; norm_num
  have hrect : A.IsRectArnoldi (lanczosMatQ S p₁ 3) (extendedRitz 1 (lanczosBeta S p₁) 2) :=
    isRectArnoldi_lanczosMatQ 1 isSkewSymm_finThreeLanczosSkewWitness hβ_nz
  have harn : A.IsArnoldiDecomp (lanczosMatQ S p₁ 3)
      (extendedRitz 1 (lanczosBeta S p₁) 3).topSquare 0 (lanczosQ S p₁ 4) := by
    have h := isArnoldiDecomp_lanczosMatQ (α := 1) isSkewSymm_finThreeLanczosSkewWitness
      (p₁ := p₁) hβ_nz
    rwa [hβ4, neg_zero] at h
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace A.toEuclideanLin p₁ 3) = 3 :=
    finrank_krylovSubspace_eq_of_lanczosBeta_ne_zero 1 isSkewSymm_finThreeLanczosSkewWitness hβ_nz
  have hsub0 : Matrix.arnoldiSubdiag A p₁ 0 = 1 := by
    rw [arnoldiSubdiag_eq_lanczosBeta 1 isSkewSymm_finThreeLanczosSkewWitness hβ_nz (by decide),
      hβ2]
  have hsub1 : Matrix.arnoldiSubdiag A p₁ 1 = 2 := by
    rw [arnoldiSubdiag_eq_lanczosBeta 1 isSkewSymm_finThreeLanczosSkewWitness hβ_nz (by decide),
      hβ3]
  exact ⟨hβ1, hβ2, hβ3, hβ4, hrect, harn, hdim, hsub0, hsub1⟩

end Witnesses

end Papers.arxiv_2304_04092
