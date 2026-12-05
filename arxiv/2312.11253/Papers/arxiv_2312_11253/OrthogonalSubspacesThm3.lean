module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.OrthogonalSubspaces
public import Papers.arxiv_2312_11253.OssHomogeneous

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Theorem 3: Orthogonal Subspaces System Equivalence, Uniqueness, and Feasibility

Formalizes Theorem 3 (Parts 1–4) and the rank-nullity dimension of `IsSdoNullspaceBasis` from
Section 5.1 (`sn-article.tex`, lines 795–837) of Mohammadisiahroudi, Augustino, Sampourmahani,
and Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for
Semidefinite Optimization*, under standard Lean axioms.

## Main declarations

- **Nullspace dimension**: `svec_linearIndependent_of_isSymm`,
  `card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis`,
  `card_eq_sub_of_isSdoNullspaceBasis`.
- **Theorem 3 (repaired Parts 1–4)**: `isSymmSdoNewtonStep_of_isOssSolution`,
  `isOssSolution_of_isSymmSdoNewtonStep`, `isOssSolution_iff_isSymmSdoNewtonStep`,
  `trace_mul_eq_zero_of_isOssStep`, `isInexactOssStep_feasible`,
  `ossSystemMatrix_injective_of_homog`, `existsUnique_ossSolution_of_homog`,
  `existsUnique_ossSolution_nt`, `existsUnique_ossSolution_hkm`,
  `existsUnique_ossSolution_dualHkm`, `existsUnique_ossSolution_aho`.
- **`Fin 2` counterexamples to literal Theorem 3 Parts 1–2**:
  `exists_ossSolution_not_isUnsymmSdoNewtonStep_fin_two`,
  `exists_ossSolution_not_unique_dependent_fin_two`,
  `exists_ossSolution_not_unique_aho_fin_two`.

## Source correspondence

`sn-article.tex`, Section 5.1 (lines 795–837):
- Lines 798–800: rank-nullity dimension `Fintype.card k = n * (n + 1) / 2 - Fintype.card m`.
- Line 830 (Theorem 3 Part 1): repaired equivalence of `(OSS)` to the
  symmetrized Monteiro–Zhang Newton system `\eqref{e:tranP}`
  (`isOssSolution_iff_isSymmSdoNewtonStep`), plus `Fin 2` counterexample against literal
  `\eqref{e:KP}` equivalence.
- Line 831 (Theorem 3 Part 2): repaired unique solvability under the standing assumption
  `LinearIndependent ℝ A` (`sn-article.tex`, lines 187, 396) for NT, HKM, Dual HKM, and AHO
  ($\gamma < 1/2$), plus a `Fin 2` counterexample for unconstrained AHO and a `Fin 2` sharpness
  example for the standing linear-independence assumption.
- Line 832 (Theorem 3 Part 3): orthogonal directions $\Delta X \bullet \Delta S = 0$
  (`trace_mul_eq_zero_of_isOssStep`).
- Lines 833–835 (Theorem 3 Part 4): feasibility preservation under inexact OSS steps
  (`isInexactOssStep_feasible`).

## Formalization Notes

1. **Theorem 3 Part 1 (`sn-article.tex`, line 830)**: literally claims `(OSS)` is equivalent to
   the unsymmetrized system `\eqref{e:KP}`, which has no symmetric `ΔX` in general. Actually `(OSS)`
   is equivalent to the symmetrized Monteiro–Zhang system `\eqref{e:tranP}` (`IsSymmSdoNewtonStep`)
   (`exists_ossSolution_not_isUnsymmSdoNewtonStep_fin_two`).
2. **Theorem 3 Part 2 (`sn-article.tex`, line 831)**: under the paper's standing linear-independence
   assumption (`sn-article.tex`, lines 187, 396), omits a restriction on the scaling matrix `P`: for
   AHO (`P = 1`), `(OSS)` can be singular even at strictly feasible interior points with linearly
   independent `A` (`exists_ossSolution_not_unique_aho_fin_two`). Separately,
   `exists_ossSolution_not_unique_dependent_fin_two` records sharpness of the standing
   linear-independence assumption.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

private lemma isSymm_sum_smul {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (y : m → ℝ) :
    (∑ i : m, y i • A i).IsSymm := by
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]

private lemma isSymm_neg_sum_smul' {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (y : m → ℝ) :
    (-∑ i : m, y i • A i).IsSymm :=
  (isSymm_sum_smul hA y).neg

/-! ### 1. Nullspace Basis Dimension (Rank–Nullity) -/

section NullspaceDimension

/-- Linear independence of symmetric constraint matrices `A i` transfers to linear independence of
their vectorized rows `(A i).svec`. -/
theorem svec_linearIndependent_of_isSymm {n : ℕ} {m : Type*} [Finite m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) :
    LinearIndependent ℝ (fun i : m ↦ (A i).svec) := by
  have := Fintype.ofFinite m
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have hsum : (∑ j : m, c j • A j).svec = (0 : Matrix (Fin n) (Fin n) ℝ).svec := by
    rw [svec_sum, svec_zero, ← hc]
    exact Finset.sum_congr rfl fun j _ ↦ svec_smul (c j) (A j)
  have hmat : ∑ j : m, c j • A j = 0 :=
    svec_injective_of_isSymm (isSymm_sum_smul hA c) isSymm_zero hsum
  exact Fintype.linearIndependent_iff.mp hAli c hmat i

/-- Rank–nullity dimension count for any nullspace basis `Q₂ : Matrix (UpperTriIdx n) k ℝ` under
`LinearIndependent ℝ A`: `Fintype.card m + Fintype.card k = Fintype.card (UpperTriIdx n)`. -/
theorem card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis {n : ℕ} {m k : Type*}
    [Fintype m] [Fintype k] {A : m → Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) :
    Fintype.card m + Fintype.card k = Fintype.card (UpperTriIdx n) := by
  classical
  let M : Matrix m (UpperTriIdx n) ℝ := sdoConstraintMatrix A
  have hMt_inj : Function.Injective Mᵀ.mulVec := by
    intro y₁ y₂ hy
    have hdiff : Mᵀ *ᵥ (y₁ - y₂) = 0 := by rw [mulVec_sub, hy, sub_self]
    rw [transpose_sdoConstraintMatrix_mulVec] at hdiff
    have hmat : ∑ i : m, (y₁ - y₂) i • A i = 0 :=
      svec_injective_of_isSymm (isSymm_sum_smul hA (y₁ - y₂)) isSymm_zero
        (hdiff.trans svec_zero.symm)
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hAli (y₁ - y₂) hmat i)
  have hMt_ker : LinearMap.ker Mᵀ.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.mpr hMt_inj
  have hMt_rank : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) = Fintype.card m := by
    have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hMt_ker, finrank_bot, add_zero, Module.finrank_pi] at h
    exact h
  have hM_rank : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card m := by
    have hrt : Mᵀ.rank = M.rank := Matrix.rank_transpose M
    simpa only [Matrix.rank, mulVecLin_apply, hMt_rank] using hrt.symm
  rcases isSdoNullspaceBasis_iff.mp hQ₂ with ⟨hMQ, hQinj, hQsurj⟩
  let e : (k → ℝ) ≃ₗ[ℝ] LinearMap.ker M.mulVecLin :=
    { toFun := fun lam ↦ ⟨Q₂ *ᵥ lam, by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hMQ, zero_mulVec]⟩
      map_add' := fun x y ↦ Subtype.ext (mulVec_add Q₂ x y)
      map_smul' := fun c x ↦ Subtype.ext (mulVec_smul Q₂ c x)
      invFun := fun v ↦ (hQsurj v.1 v.2).choose
      left_inv := fun lam ↦ hQinj (hQsurj (Q₂ *ᵥ lam) (by
        rw [mulVec_mulVec, hMQ, zero_mulVec])).choose_spec
      right_inv := fun v ↦ Subtype.ext (hQsurj v.1 v.2).choose_spec }
  have hM_ker : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card k := by
    rw [← e.finrank_eq, Module.finrank_pi]
  have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [hM_rank, hM_ker, Module.finrank_pi] at hrk
  exact hrk

/-- Dimension of the nullspace basis `k` in Theorem 3:
`Fintype.card k = n * (n + 1) / 2 - Fintype.card m`. -/
theorem card_eq_sub_of_isSdoNullspaceBasis {n : ℕ} {m k : Type*}
    [Fintype m] [Fintype k] {A : m → Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) :
    Fintype.card k = n * (n + 1) / 2 - Fintype.card m := by
  have h := card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis hA hAli hQ₂
  rw [card_upperTriIdx] at h
  omega

end NullspaceDimension

/-! ### 2. Theorem 3 Parts 1, 3, and 4: Equivalence to `(tranP)`, Orthogonality, Feasibility -/

section Theorem3EquivAndFeas

/-- **Theorem 3 Part 1 (forward, repaired to `\eqref{e:tranP}`)**: every exact solution `(lam, Δy)`
of `(OSS)` maps via `ΔX = svecInv (Q₂ *ᵥ lam)` and `ΔS = -∑ i, Δy i • A i` to a solution of the
symmetrized Monteiro–Zhang Newton system `IsSymmSdoNewtonStep`. -/
theorem isSymmSdoNewtonStep_of_isOssSolution {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ} {lam : k → ℝ} {Δy : m → ℝ}
    (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0)
    (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hoss : IsOssSolution A Q₂ P X S σ μ lam Δy) :
    IsSymmSdoNewtonStep A P X S σ μ (svecInv (Q₂ *ᵥ lam)) Δy (-∑ i : m, Δy i • A i) := by
  classical
  set ΔX : Matrix (Fin n) (Fin n) ℝ := svecInv (Q₂ *ᵥ lam)
  set ΔS : Matrix (Fin n) (Fin n) ℝ := -∑ i : m, Δy i • A i
  have hΔX_symm : ΔX.IsSymm := isSymm_svecInv _
  have hΔS_symm : ΔS.IsSymm := isSymm_neg_sum_smul' hA Δy
  have hAx : ∀ i : m, (A i * ΔX).trace = 0 := fun i ↦ by
    rw [← sdoConstraintMatrix_mulVec_svec i (hA i) hΔX_symm, svec_svecInv,
      mulVec_mulVec, hQ₂_null, zero_mulVec, Pi.zero_apply]
  have hcomp : zhangTransform P (X * ΔS + ΔX * S) =
      (σ * μ) • (1 : Matrix (Fin n) (Fin n) ℝ) - zhangTransform P (X * S) := by
    rw [← ossRhs_def]
    apply svec_injective_of_isSymm (isSymm_zhangTransform _ _) (isSymm_ossRhs P X S σ μ)
    rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm]
    rw [show ΔX.svec = Q₂ *ᵥ lam from svec_svecInv _]
    rw [show ΔS.svec = -((sdoConstraintMatrix A)ᵀ *ᵥ Δy) from by
      rw [transpose_sdoConstraintMatrix_mulVec, svec_neg]]
    rw [mulVec_neg, ← sub_eq_add_neg]
    exact isOssSolution_iff.mp hoss
  exact isSymmSdoNewtonStep_iff.mpr ⟨hΔX_symm, hAx, add_neg_cancel _, hcomp⟩

/-- **Theorem 3 Part 1 (backward, repaired to `\eqref{e:tranP}`)**: every solution `(ΔX, Δy, ΔS)`
of `IsSymmSdoNewtonStep` lifts to `(lam, Δy)` solving `IsOssSolution`. -/
theorem isOssSolution_of_isSymmSdoNewtonStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δy : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ}
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hstep : IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS) :
    ∃ lam : k → ℝ, ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i : m, Δy i • A i ∧
      IsOssSolution A Q₂ P X S σ μ lam Δy := by
  classical
  rcases isSymmSdoNewtonStep_iff.mp hstep with ⟨hΔX_symm, hAx, hΔS_eq, hcomp⟩
  have hΔS_neg : ΔS = -∑ i : m, Δy i • A i := eq_neg_of_add_eq_zero_right hΔS_eq
  have hΔS_symm : ΔS.IsSymm := hΔS_neg ▸ isSymm_neg_sum_smul' hA Δy
  have hnull : sdoConstraintMatrix A *ᵥ ΔX.svec = 0 := by
    ext i; rw [sdoConstraintMatrix_mulVec_svec i (hA i) hΔX_symm, hAx i, Pi.zero_apply]
  obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
  refine ⟨lam, ?_, hΔS_neg, ?_⟩
  · rw [hlam, svecInv_svec hΔX_symm]
  · rw [isOssSolution_iff, hlam, transpose_sdoConstraintMatrix_mulVec, sub_eq_add_neg,
      ← mulVec_neg, ← svec_neg, ← hΔS_neg,
      ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm, ossRhs_def, hcomp]

/-- **Theorem 3 Part 1 (repaired equivalence)**: `(OSS)` is equivalent to the symmetrized
Monteiro–Zhang Newton system `\eqref{e:tranP}` (`IsSymmSdoNewtonStep`), not `\eqref{e:KP}`. -/
theorem isOssSolution_iff_isSymmSdoNewtonStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    {ΔX : Matrix (Fin n) (Fin n) ℝ} {Δy : m → ℝ} {ΔS : Matrix (Fin n) (Fin n) ℝ}
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm) :
    (∃ lam : k → ℝ, ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i : m, Δy i • A i ∧
        IsOssSolution A Q₂ P X S σ μ lam Δy) ↔
      IsSymmSdoNewtonStep A P X S σ μ ΔX Δy ΔS := by
  refine ⟨?_, isOssSolution_of_isSymmSdoNewtonStep hQ₂ hA hX hS⟩
  rintro ⟨lam, rfl, rfl, hoss⟩
  exact isSymmSdoNewtonStep_of_isOssSolution (isSdoNullspaceBasis_iff.mp hQ₂).1 hA hX hS hoss

/-- **Theorem 3 Part 3**: for any `(lam, Δy)` and nullspace basis `Q₂`, the induced directions
`ΔX = svecInv (Q₂ *ᵥ lam)` and `ΔS = -∑ i, Δy i • A i` are orthogonal: `(ΔX * ΔS).trace = 0`. -/
theorem trace_mul_eq_zero_of_isOssStep {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0) (hA : ∀ i, (A i).IsSymm)
    (lam : k → ℝ) (Δy : m → ℝ) :
    (svecInv (Q₂ *ᵥ lam) * (-∑ i : m, Δy i • A i)).trace = 0 := by
  have hΔX : (svecInv (Q₂ *ᵥ lam)).IsSymm := isSymm_svecInv _
  have hAx : ∀ i : m, (A i * svecInv (Q₂ *ᵥ lam)).trace = 0 := fun i ↦ by
    rw [← sdoConstraintMatrix_mulVec_svec i (hA i) hΔX, svec_svecInv,
      mulVec_mulVec, hQ₂_null, zero_mulVec, Pi.zero_apply]
  rw [trace_mul_comm, Matrix.neg_mul, trace_neg, Matrix.sum_mul, trace_sum,
    Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.smul_mul, trace_smul, hAx i, smul_zero], neg_zero]

/-- **Theorem 3 Part 4**: any inexact `(OSS)` step `(lam, Δy, ΔX, ΔS)` preserves primal and dual
affine feasibility for every step length `α : ℝ`, and preserves strict primal–dual interiority
whenever the updated matrices remain positive definite. -/
theorem isInexactOssStep_feasible {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ β : ℝ}
    {lam : k → ℝ} {y Δy : m → ℝ} {ΔX ΔS rc : Matrix (Fin n) (Fin n) ℝ}
    (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0) (hA : ∀ i, (A i).IsSymm)
    (hp : IsSdoPrimalInterior A b X) (hd : IsSdoDualInterior A C y S)
    (hstep : IsInexactOssStep A Q₂ P X S σ μ β lam Δy ΔX ΔS rc) (α : ℝ) :
    (X + α • ΔX).IsSymm ∧ (S + α • ΔS).IsSymm ∧
      (∀ i : m, (A i * (X + α • ΔX)).trace = b i) ∧
      (∑ i : m, (y i + α * Δy i) • A i) + (S + α • ΔS) = C ∧
      ((X + α • ΔX).PosDef → (S + α • ΔS).PosDef →
        IsSdoPrimalInterior A b (X + α • ΔX) ∧
          IsSdoDualInterior A C (y + α • Δy) (S + α • ΔS)) := by
  rcases isSdoPrimalInterior_iff.mp hp with ⟨hX_pd, hAX⟩
  rcases isSdoDualInterior_iff.mp hd with ⟨hAS, hS_pd⟩
  rcases isInexactOssStep_iff.mp hstep with ⟨_, _, _, rfl, rfl⟩
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  have hΔX_symm : (svecInv (Q₂ *ᵥ lam)).IsSymm := isSymm_svecInv _
  have hΔS_symm : (-∑ i : m, Δy i • A i).IsSymm := isSymm_neg_sum_smul' hA Δy
  have hprim : ∀ i : m, (A i * (X + α • svecInv (Q₂ *ᵥ lam))).trace = b i := fun i ↦ by
    have hAx0 : (A i * svecInv (Q₂ *ᵥ lam)).trace = 0 := by
      rw [← sdoConstraintMatrix_mulVec_svec i (hA i) hΔX_symm, svec_svecInv,
        mulVec_mulVec, hQ₂_null, zero_mulVec, Pi.zero_apply]
    rw [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, hAX i, hAx0, smul_zero, add_zero]
  have hdual : (∑ i : m, (y i + α * Δy i) • A i) + (S + α • (-∑ i : m, Δy i • A i)) = C := by
    calc (∑ i : m, (y i + α * Δy i) • A i) + (S + α • (-∑ i : m, Δy i • A i))
      _ = ((∑ i : m, y i • A i) + S) +
            (α • (∑ i : m, Δy i • A i) - α • (∑ i : m, Δy i • A i)) := by
          simp only [add_smul, Finset.sum_add_distrib, smul_neg, mul_smul, ← Finset.smul_sum]
          abel
      _ = C := by rw [sub_self, add_zero, hAS, sdoDualSlack_def, add_sub_cancel]
  have hdual_slack : S + α • (-∑ i : m, Δy i • A i) = sdoDualSlack A C (y + α • Δy) := by
    rw [sdoDualSlack_def, ← hdual]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    abel
  refine ⟨hX_symm.add (hΔX_symm.smul α), hS_symm.add (hΔS_symm.smul α), hprim, hdual,
    fun hXp hSp ↦ ⟨isSdoPrimalInterior_iff.mpr ⟨hXp, hprim⟩,
      isSdoDualInterior_iff.mpr ⟨hdual_slack, hSp⟩⟩⟩

end Theorem3EquivAndFeas

/-! ### 3. Theorem 3 Part 2: Unique Solvability for NT, HKM, Dual HKM, and AHO ($\gamma < 1/2$) -/

section Theorem3Uniqueness

/-- General homogeneous-uniqueness-to-`(OSS)` injectivity transfer. -/
theorem ossSystemMatrix_injective_of_homog {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ}
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hX : X.IsSymm) (hS : S.IsSymm)
    (hhomog : ∀ (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δy : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ),
      IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS → ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0) :
    Function.Injective (ossSystemMatrix A Q₂ P X S).mulVec := by
  classical
  rcases isSdoNullspaceBasis_iff.mp hQ₂ with ⟨hQ₂_null, hQ₂_inj, _⟩
  intro x₁ x₂ hx
  let lam : k → ℝ := fun j ↦ x₁ (Sum.inl j) - x₂ (Sum.inl j)
  let Δy : m → ℝ := fun i ↦ x₁ (Sum.inr i) - x₂ (Sum.inr i)
  have hdiff : ossSystemMatrix A Q₂ P X S *ᵥ Sum.elim lam Δy = 0 := by
    have hsub : x₁ - x₂ = Sum.elim lam Δy := by ext (j | i) <;> rfl
    rw [← hsub, mulVec_sub, hx, sub_self]
  have hoss0 : ossMatrixE P S *ᵥ (Q₂ *ᵥ lam) -
      ossMatrixF P X *ᵥ ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) = 0 := by
    simpa only [ossSystemMatrix_def, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      neg_mulVec, mulVec_mulVec, sub_eq_add_neg] using hdiff
  set ΔX : Matrix (Fin n) (Fin n) ℝ := svecInv (Q₂ *ᵥ lam)
  set ΔS : Matrix (Fin n) (Fin n) ℝ := -∑ i : m, Δy i • A i
  have hΔX_symm : ΔX.IsSymm := isSymm_svecInv _
  have hΔS_symm : ΔS.IsSymm := isSymm_neg_sum_smul' hA Δy
  have hAx : ∀ i : m, (A i * ΔX).trace = 0 := fun i ↦ by
    rw [← sdoConstraintMatrix_mulVec_svec i (hA i) hΔX_symm, svec_svecInv,
      mulVec_mulVec, hQ₂_null, zero_mulVec, Pi.zero_apply]
  have hcomp : zhangTransform P (X * ΔS + ΔX * S) = 0 := by
    apply svec_injective_of_isSymm (isSymm_zhangTransform _ _) isSymm_zero
    rw [← ossMatrixE_mulVec_add_ossMatrixF_mulVec P hX hS hΔX_symm hΔS_symm, svec_zero]
    rw [show ΔX.svec = Q₂ *ᵥ lam from svec_svecInv _]
    rw [show ΔS.svec = -((sdoConstraintMatrix A)ᵀ *ᵥ Δy) from by
      rw [transpose_sdoConstraintMatrix_mulVec, svec_neg]]
    rw [mulVec_neg, ← sub_eq_add_neg, hoss0]
  obtain ⟨hΔX0, hy0, _⟩ :=
    hhomog ΔX Δy ΔS (isHomogSymmSdoNewtonStep_iff.mpr ⟨hΔX_symm, hAx, add_neg_cancel _, hcomp⟩)
  have hlam0 : lam = 0 := hQ₂_inj (by
    rw [← svec_svecInv (Q₂ *ᵥ lam), ← show ΔX = svecInv (Q₂ *ᵥ lam) from rfl, hΔX0, svec_zero,
      mulVec_zero])
  ext (j | i)
  · exact sub_eq_zero.mp (congrFun hlam0 j)
  · exact sub_eq_zero.mp (congrFun hy0 i)

/-- General unique solvability (`∃!`) of `(OSS)` whenever `LinearIndependent ℝ A`,
`IsSdoNullspaceBasis A Q₂`, and homogeneous steps vanish. -/
theorem existsUnique_ossSolution_of_homog {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {P X S : Matrix (Fin n) (Fin n) ℝ} {σ μ : ℝ}
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.IsSymm) (hS : S.IsSymm)
    (hhomog : ∀ (ΔX : Matrix (Fin n) (Fin n) ℝ) (Δy : m → ℝ) (ΔS : Matrix (Fin n) (Fin n) ℝ),
      IsHomogSymmSdoNewtonStep A P X S ΔX Δy ΔS → ΔX = 0 ∧ Δy = 0 ∧ ΔS = 0) :
    ∃! p : (k → ℝ) × (m → ℝ), IsOssSolution A Q₂ P X S σ μ p.1 p.2 := by
  classical
  let L : (k ⊕ m → ℝ) →ₗ[ℝ] (UpperTriIdx n → ℝ) := (ossSystemMatrix A Q₂ P X S).mulVecLin
  have hinj : Function.Injective L :=
    ossSystemMatrix_injective_of_homog hQ₂ hA hX hS hhomog
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hcard : Fintype.card (k ⊕ m) = Fintype.card (UpperTriIdx n) := by
    rw [Fintype.card_sum, add_comm]
    exact card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis hA hAli hQ₂
  have hrk : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (UpperTriIdx n → ℝ) := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, hcard] at h
    rw [Module.finrank_pi]
    exact h
  have hsurj : Function.Surjective L :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrk)
  obtain ⟨x, hx⟩ := hsurj (ossRhs P X S σ μ).svec
  refine ⟨(x ∘ Sum.inl, x ∘ Sum.inr), ?_, ?_⟩
  · dsimp only
    rw [isOssSolution_iff_ossSystemMatrix_mulVec, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨lam', Δy'⟩ hp'
    dsimp only at hp'
    rw [isOssSolution_iff_ossSystemMatrix_mulVec] at hp'
    have heq : x = Sum.elim lam' Δy' := hinj (hx.trans hp'.symm)
    exact Prod.ext (funext fun j ↦ by simp [heq]) (funext fun i ↦ by simp [heq])

/-- **Theorem 3 Part 2 (repaired, NT scaling)**: under `LinearIndependent ℝ A`, `X.PosDef`, and
`S.PosDef`, `(OSS)` with `P = sdpNtScalingG X S` admits a unique solution `(lam, Δy)`. -/
theorem existsUnique_ossSolution_nt {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (σ μ : ℝ)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) :
    ∃! p : (k → ℝ) × (m → ℝ),
      IsOssSolution A Q₂ (sdpNtScalingG X S) X S σ μ p.1 p.2 :=
  existsUnique_ossSolution_of_homog hQ₂ hA hAli
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian)
    fun _ _ _ h ↦ homogSymmSdoNewtonStep_eq_zero_nt hA hAli hX hS h

/-- **Theorem 3 Part 2 (repaired, HKM scaling)**: under `LinearIndependent ℝ A`, `X.PosDef`, and
`S.PosDef`, `(OSS)` with `P = hkmScalingMatrix S` admits a unique solution `(lam, Δy)`. -/
theorem existsUnique_ossSolution_hkm {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (σ μ : ℝ)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) :
    ∃! p : (k → ℝ) × (m → ℝ),
      IsOssSolution A Q₂ (hkmScalingMatrix S) X S σ μ p.1 p.2 :=
  existsUnique_ossSolution_of_homog hQ₂ hA hAli
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian)
    fun _ _ _ h ↦ homogSymmSdoNewtonStep_eq_zero_hkm hA hAli hX hS h

/-- **Theorem 3 Part 2 (repaired, Dual HKM scaling)**: under `LinearIndependent ℝ A`, `X.PosDef`,
and `S.PosDef`, `(OSS)` with `P = dualHkmScalingMatrix X` admits a unique solution `(lam, Δy)`. -/
theorem existsUnique_ossSolution_dualHkm {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (σ μ : ℝ)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) :
    ∃! p : (k → ℝ) × (m → ℝ),
      IsOssSolution A Q₂ (dualHkmScalingMatrix X) X S σ μ p.1 p.2 :=
  existsUnique_ossSolution_of_homog hQ₂ hA hAli
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian)
    fun _ _ _ h ↦ homogSymmSdoNewtonStep_eq_zero_dualHkm hA hAli hX hS h

/-- **Theorem 3 Part 2 (repaired, AHO scaling with `γ < 1 / 2`)**: under `LinearIndependent ℝ A`,
`X.PosDef`, `S.PosDef`, and `matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ` with `0 < μ`
and `γ < 1 / 2`, `(OSS)` with AHO scaling `P = 1` admits a unique solution `(lam, Δy)`. -/
theorem existsUnique_ossSolution_aho {n : ℕ} {m k : Type*} [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} (σ μ γ : ℝ)
    (hQ₂ : IsSdoNullspaceBasis A Q₂) (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
    (hX : X.PosDef) (hS : S.PosDef) (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ) :
    ∃! p : (k → ℝ) × (m → ℝ), IsOssSolution A Q₂ 1 X S σ μ p.1 p.2 :=
  existsUnique_ossSolution_of_homog hQ₂ hA hAli
    (isHermitian_iff_isSymm.mp hX.isHermitian) (isHermitian_iff_isSymm.mp hS.isHermitian)
    fun _ _ _ h ↦ homogSymmSdoNewtonStep_eq_zero_aho hA hAli hX hS hμ hγ hNF h

end Theorem3Uniqueness

/-! ### 4. Exact `Fin 2` Counterexamples to Literal Theorem 3 Parts 1 and 2 -/

section Theorem3ErrataWitnesses

/-- **Counterexample to literal Theorem 3 Part 1 (`sn-article.tex`, line 830)**:
there exists a `Fin 2` strictly feasible SDO instance `(A, b, C, X, y, S)` with
`LinearIndependent ℝ A` and `μ = (X * S).trace / 2 = 3 > 0` where, for every orthonormal nullspace
basis `Q₂` of `A`, `(OSS)` (`P = 1`, `σ = 1`) has a unique solution `(lam, Δy)` inducing a
symmetric step `(ΔX, Δy, ΔS)` that satisfies `IsSymmSdoNewtonStep` (`\eqref{e:tranP}`) yet fails
`IsUnsymmSdoNewtonStep` (`\eqref{e:KP}`), and `\eqref{e:KP}` admits no solution with symmetric
`ΔX'` whatsoever. -/
theorem exists_ossSolution_not_isUnsymmSdoNewtonStep_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C X S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 1 → ℝ) (μ : ℝ) (d : ℕ) (Q₂ : Matrix (UpperTriIdx 2) (Fin d) ℝ)
      (lam : Fin d → ℝ) (Δy : Fin 1 → ℝ) (ΔX ΔS : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧
      Q₂ᵀ * Q₂ = 1 ∧ IsSdoNullspaceBasis A Q₂ ∧
      0 < μ ∧ (X * S).trace = 2 * μ ∧
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
      IsOssSolution A Q₂ 1 X S 1 μ lam Δy ∧
      ΔX = svecInv (Q₂ *ᵥ lam) ∧ ΔS = -∑ i, Δy i • A i ∧
      IsSymmSdoNewtonStep A 1 X S 1 μ ΔX Δy ΔS ∧
      ¬ IsUnsymmSdoNewtonStep A X S (1 * μ) ΔX Δy ΔS ∧
      ∀ ΔX' Δy' ΔS', IsUnsymmSdoNewtonStep A X S (1 * μ) ΔX' Δy' ΔS' → ¬ ΔX'.IsSymm := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 3
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let ΔX : Matrix (Fin 2) (Fin 2) ℝ := !![(5 : ℝ) / 8, -3 / 4; -3 / 4, -5 / 8]
  let Δy : Fin 1 → ℝ := fun _ ↦ -1 / 2
  let ΔS : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hA : ∀ i, (A i).IsSymm := fun _ ↦ isSymm_one
  have hAli : LinearIndependent ℝ A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    have h0 := congrFun (congrFun hc 0) 0
    simpa [A] using h0
  have hX_pd : X.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hS_pd : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0; exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hq : star v ⬝ᵥ (S *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, S, Fin.isValue,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
      ring
    rw [hq]
    rcases hv01 with h0 | h1
    · positivity
    · positivity
  have hprim : IsSdoPrimalInterior A b X :=
    isSdoPrimalInterior_iff.mpr ⟨hX_pd, fun i ↦ by
      fin_cases i; simp [A, b, X, trace]; norm_num⟩
  have hdual : IsSdoDualInterior A S 0 S := isSdoDualInterior_iff.mpr ⟨by simp, hS_pd⟩
  have htr : (X * S).trace = 2 * 3 := by
    simp [X, S, trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hstep : IsSymmSdoNewtonStep A 1 X S 1 3 ΔX Δy ΔS := by
    refine isSymmSdoNewtonStep_iff.mpr ⟨?_, fun i ↦ ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i; simp [A, ΔX, trace]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Δy, ΔS] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [zhangTransform_def, X, S, ΔX, ΔS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨d, Q₂, hQ₂_orth, hQ₂⟩ := exists_orthonormal_isSdoNullspaceBasis A
  obtain ⟨lam, hΔX_eq, hΔS_eq, hoss⟩ := isOssSolution_of_isSymmSdoNewtonStep hQ₂ hA
    (isHermitian_iff_isSymm.mp hX_pd.isHermitian)
    (isHermitian_iff_isSymm.mp hS_pd.isHermitian) hstep
  have hnot_kp : ¬ IsUnsymmSdoNewtonStep A X S (1 * 3) ΔX Δy ΔS := fun hkp ↦ by
    have h01 := congrFun (congrFun (isUnsymmSdoNewtonStep_iff.mp hkp).2.2 0) 1
    simp [X, S, ΔX, ΔS, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨A, b, S, X, S, 0, 3, d, Q₂, lam, Δy, ΔX, ΔS, hA, hAli, hQ₂_orth, hQ₂, by norm_num, htr,
    hprim, hdual, hoss, hΔX_eq, hΔS_eq, hstep, hnot_kp, fun ΔX' Δy' ΔS' hkp' hsymm ↦ ?_⟩
  rcases isUnsymmSdoNewtonStep_iff.mp hkp' with ⟨hAx', hΔS', heq'⟩
  have hS'01 : ΔS' 0 1 = 0 := by simpa [A] using congrFun (congrFun hΔS' 0) 1
  have hS'10 : ΔS' 1 0 = 0 := by simpa [A] using congrFun (congrFun hΔS' 1) 0
  have hS'diag : ΔS' 0 0 = ΔS' 1 1 := by
    have h0 := congrFun (congrFun hΔS' 0) 0
    have h1 := congrFun (congrFun hΔS' 1) 1
    simp [A] at h0 h1; linarith
  have he00 := congrFun (congrFun heq' 0) 0
  have he11 := congrFun (congrFun heq' 1) 1
  have he01 := congrFun (congrFun heq' 0) 1
  have he10 := congrFun (congrFun heq' 1) 0
  have htr' := hAx' 0
  have hsym01 : ΔX' 1 0 = ΔX' 0 1 := congrFun (congrFun hsymm 0) 1
  simp only [A, Matrix.one_mul, trace, diag_apply, Fin.sum_univ_two, Fin.isValue] at htr'
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, X, S,
    diagonal_apply, of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, hS'01, hS'10] at he00 he11 he01 he10
  linarith

/-- **Sharpness of the standing linear-independence assumption (`sn-article.tex`, lines 187,
396)**: when `A₁, ..., Aₘ` are linearly dependent (even at the central path `X = S = 1`,
`P = 1`), `(OSS)` has infinitely many solutions for any nullspace basis `Q₂`. -/
theorem exists_ossSolution_not_unique_dependent_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (C X S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 2 → ℝ),
      (∀ i, (A i).IsSymm) ∧ ¬ LinearIndependent ℝ A ∧
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
      ∀ (k : Type) [Fintype k] (Q₂ : Matrix (UpperTriIdx 2) k ℝ),
        IsSdoNullspaceBasis A Q₂ →
        ∃ lam₁ Δy₁ lam₂ Δy₂, (lam₁, Δy₁) ≠ (lam₂, Δy₂) ∧
          IsOssSolution A Q₂ 1 X S 1 1 lam₁ Δy₁ ∧
          IsOssSolution A Q₂ 1 X S 1 1 lam₂ Δy₂ := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 2 → ℝ := fun _ ↦ 2
  have hA : ∀ i, (A i).IsSymm := fun _ ↦ isSymm_one
  have hnli : ¬ LinearIndependent ℝ A := fun hli ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, -1] (by
      simp [A, Fin.sum_univ_two]) 0
    norm_num at h0
  have hprim : IsSdoPrimalInterior A b 1 :=
    isSdoPrimalInterior_iff.mpr ⟨PosDef.one, fun i ↦ by fin_cases i <;> simp [A, b]⟩
  have hdual : IsSdoDualInterior A 1 0 1 := isSdoDualInterior_iff.mpr ⟨by simp, PosDef.one⟩
  have hzt : zhangTransform (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
    rw [zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
      ← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), smul_smul]
    norm_num
  refine ⟨A, b, 1, 1, 1, 0, hA, hnli, hprim, hdual, fun k _ Q₂ _ ↦ ?_⟩
  have h00 : IsOssSolution A Q₂ 1 1 1 1 1 0 0 := by
    rw [isOssSolution_iff, mulVec_zero, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero,
      ossRhs_def, Matrix.mul_one, hzt, one_mul, one_smul, sub_self, svec_zero]
  have h01 : IsOssSolution A Q₂ 1 1 1 1 1 0 ![1, -1] := by
    have ht0 : (sdoConstraintMatrix A)ᵀ *ᵥ (![1, -1] : Fin 2 → ℝ) = 0 := by
      rw [transpose_sdoConstraintMatrix_mulVec,
        show (∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i • A i) = 0 from by
          simp [A, Fin.sum_univ_two], svec_zero]
    rw [isOssSolution_iff, mulVec_zero, mulVec_zero, ht0, mulVec_zero, sub_zero,
      ossRhs_def, Matrix.mul_one, hzt, one_mul, one_smul, sub_self, svec_zero]
  refine ⟨0, 0, 0, ![1, -1], fun h ↦ ?_, h00, h01⟩
  have h0 := congrFun (congrArg Prod.snd h) 0
  norm_num at h0

/-- **Counterexample 2 to literal Theorem 3 Part 2 (`sn-article.tex`, line 831, AHO `P = 1`)**:
there exists a strictly feasible `Fin 2` SDO instance with `LinearIndependent ℝ A` (`m = 1, A₀ ≠ 0`)
and `X.PosDef`, `S.PosDef` where for every nullspace basis `Q₂` of `A`, the AHO (`P = 1`) `(OSS)`
matrix `ossSystemMatrix A Q₂ 1 X S` is singular with an explicit nonzero kernel vector. -/
theorem exists_ossSolution_not_unique_aho_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C X S : Matrix (Fin 2) (Fin 2) ℝ)
      (y : Fin 1 → ℝ),
      (∀ i, (A i).IsSymm) ∧ LinearIndependent ℝ A ∧
      IsSdoPrimalInterior A b X ∧ IsSdoDualInterior A C y S ∧
      ∀ (k : Type) [Fintype k] (Q₂ : Matrix (UpperTriIdx 2) k ℝ),
        IsSdoNullspaceBasis A Q₂ →
        ¬ Function.Injective (ossSystemMatrix A Q₂ 1 X S).mulVec ∧
        ∃ lam Δy, (lam, Δy) ≠ (0, 0) ∧
          ossSystemMatrix A Q₂ 1 X S *ᵥ Sum.elim lam Δy = 0 := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, 1; 1, 1]
  let b : Fin 1 → ℝ := fun _ ↦ 12
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 10]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 5]
  let ΔX : Matrix (Fin 2) (Fin 2) ℝ := !![-3, (5 : ℝ) / 2; 5 / 2, 1]
  let Δy : Fin 1 → ℝ := fun _ ↦ 1
  let ΔS : Matrix (Fin 2) (Fin 2) ℝ := -(A 0)
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    fin_cases i; ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hAli : LinearIndependent ℝ A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    fin_cases i
    have h0 := congrFun (congrFun hc 0) 1
    simpa [A] using h0
  have hX_pd : X.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hS_pd : S.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0; exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hq : star v ⬝ᵥ (S *ᵥ v) = (v 0 + 2 * v 1) ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, S, Fin.isValue, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
      ring
    rw [hq]
    rcases hv01 with h0 | h1
    · by_cases h1' : v 1 = 0
      · rw [h1', mul_zero, add_zero, zero_pow two_ne_zero, add_zero]; exact sq_pos_of_ne_zero h0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hprim : IsSdoPrimalInterior A b X :=
    isSdoPrimalInterior_iff.mpr ⟨hX_pd, fun i ↦ by
      fin_cases i; simp [A, b, X, trace, vecMul, dotProduct, Fin.sum_univ_two]; norm_num⟩
  have hdual : IsSdoDualInterior A S 0 S := isSdoDualInterior_iff.mpr ⟨by simp, hS_pd⟩
  have hΔX_symm : ΔX.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hAx : ∀ i : Fin 1, (A i * ΔX).trace = 0 := fun i ↦ by
    fin_cases i; simp [A, ΔX, trace, Fin.sum_univ_two]; norm_num
  have hcomp : zhangTransform 1 (X * ΔS + ΔX * S) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [zhangTransform_def, A, X, S, ΔX, ΔS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS_pd.isHermitian
  have hΔS_symm : ΔS.IsSymm := (hA 0).neg
  refine ⟨A, b, S, X, S, 0, hA, hAli, hprim, hdual, fun k _ Q₂ hQ₂ ↦ ?_⟩
  have hnull : sdoConstraintMatrix A *ᵥ ΔX.svec = 0 := by
    ext i; rw [sdoConstraintMatrix_mulVec_svec i (hA i) hΔX_symm, hAx i, Pi.zero_apply]
  obtain ⟨lam, hlam⟩ := (isSdoNullspaceBasis_iff.mp hQ₂).2.2 ΔX.svec hnull
  have hker : ossSystemMatrix A Q₂ 1 X S *ᵥ Sum.elim lam Δy = 0 := by
    rw [ossSystemMatrix_def, fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hlam,
      transpose_sdoConstraintMatrix_mulVec,
      show (∑ i : Fin 1, Δy i • A i) = -ΔS from by simp [Δy, ΔS],
      svec_neg, mulVec_neg, neg_neg,
      ossMatrixE_mulVec_add_ossMatrixF_mulVec 1 hX_symm hS_symm hΔX_symm hΔS_symm,
      hcomp, svec_zero]
  have hne : (lam, Δy) ≠ (0, 0) := fun h ↦ by
    have h0 := congrFun (congrArg Prod.snd h) 0
    simp [Δy] at h0
  refine ⟨fun hinj ↦ ?_, lam, Δy, hne, hker⟩
  have heq := hinj (hker.trans (mulVec_zero _).symm)
  have h0 := congrFun heq (Sum.inr 0)
  simp [Δy] at h0

end Theorem3ErrataWitnesses

end Papers.arxiv_2312_11253
