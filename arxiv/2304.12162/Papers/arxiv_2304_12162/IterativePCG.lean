module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12162.Defs
public import Papers.arxiv_2304_12162.BregmanOptimality
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Preconditioned Iterative Methods (`arxiv-2304.12162`, Section 3.3)

Formalization of Section 3.3 (`preconditioning.tex`, lines 667–724) of Andreas Bock and
Martin S. Andersen, *Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Preconditioned Conjugate Gradient iterate (`pcgIterate`)** via symmetric square-root
   whitening `R = CFC.sqrt P`, matching `Matrix.energyNorm` and `weightedNormSq` with the
   whitened CG iterate on `S_hat = R⁻¹ * S * R⁻¹`, plus affine Krylov containment and
   Petrov–Galerkin orthogonality.
2. **Theorem 3 (`preconditioning.tex:670-680`)**: PCG energy-norm error identities and bounds:
   residual-polynomial `sInf` (`pcg_energyNorm_eq_sInf_residualPolySet`), spectral supremum
   (`pcg_energyNorm_le_eval_spectrum`, `pcg_energyNorm_le_sInf_spectrum`), and Chebyshev
   condition-number rates in both `cond2 S_hat` and `cond2 (P⁻¹ * S)` via
   `cond2_whitened_le_cond2_inv_mul`.
3. **Theorem 4 (`thm:I+B_rankr`, `preconditioning.tex:683-686`)**: CG for `1 + Z > 0` terminates
   in at most `Z.rank + 1` iterations (`thm_I_add_Z_cg_terminates`).
4. **Corollary 4 (`cor:pcg_scaled`, `preconditioning.tex:691-711`)**: finite termination in
   `B.rank - r + 1` steps, clustered spectral bound (`eq:pcg:bound1`), universal repaired
   Chebyshev rate `1 + λ_{r+1}(G)` (`cor_pcg_scaled_chebyshev_universal`), conditional
   `eq:pcg:bound2` when `B.rank < Fintype.card n ∨ r = 0`, and a concrete `Fin 2`
   counterexample refuting literal `eq:pcg:bound2` when `1 ≤ r < B.rank = Fintype.card n`.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### 1. Preconditioned Conjugate Gradient Iterate and Whitening -/

section PCGDefinitions

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The `k`-th iterate of Preconditioned Conjugate Gradient (PCG) for `S x = b` with
positive definite preconditioner `P`, defined via symmetric square-root whitening
`R = CFC.sqrt P`: `x_k = R⁻¹ ((R⁻¹ S R⁻¹).cgIterate (R⁻¹ b) (R x₀) k)`. -/
def pcgIterate (P S : Matrix n n 𝕜) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    EuclideanSpace 𝕜 n :=
  let R := CFC.sqrt P
  R⁻¹.toEuclideanLin
    ((R⁻¹ * S * R⁻¹).cgIterate (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k)

theorem pcgIterate_def (P S : Matrix n n 𝕜) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    pcgIterate P S b x₀ k =
      (CFC.sqrt P)⁻¹.toEuclideanLin
        (((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).cgIterate
          ((CFC.sqrt P)⁻¹.toEuclideanLin b) ((CFC.sqrt P).toEuclideanLin x₀) k) := by
  rw [pcgIterate]

private lemma toEuclideanLin_mul_vec (A B : Matrix n n 𝕜) (v : EuclideanSpace 𝕜 n) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma isUnit_cfcSqrt_of_posDef {P : Matrix n n 𝕜} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P) :=
  hP.isStrictlyPositive.isUnit_cfcSqrt P

private lemma inv_cfcSqrt_mul_cfcSqrt {P : Matrix n n 𝕜} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * CFC.sqrt P = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hP))

private lemma cfcSqrt_mul_inv_cfcSqrt {P : Matrix n n 𝕜} (hP : P.PosDef) :
    CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hP))

private lemma inv_cfcSqrt_mul_self_eq_inv {P : Matrix n n 𝕜} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]

private lemma posDef_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef) :
    ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).PosDef := by
  have hunit : IsUnit (CFC.sqrt P)⁻¹ := isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt_of_posDef hP)
  have hherm : ((CFC.sqrt P)⁻¹)ᴴ = (CFC.sqrt P)⁻¹ := by
    rw [conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  simpa only [hherm] using hS.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)

private lemma inv_whitened_eq {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef) :
    ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹)⁻¹ = CFC.sqrt P * S⁻¹ * CFC.sqrt P := by
  let R := CFC.sqrt P
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp (isUnit_cfcSqrt_of_posDef hP)
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  refine Matrix.inv_eq_right_inv ?_
  calc (R⁻¹ * S * R⁻¹) * (R * S⁻¹ * R)
      = R⁻¹ * (S * ((R⁻¹ * R) * S⁻¹)) * R := by simp only [Matrix.mul_assoc]
    _ = R⁻¹ * (S * S⁻¹) * R := by rw [nonsing_inv_mul R hRdet, Matrix.one_mul]
    _ = 1 := by rw [mul_nonsing_inv S hSdet, Matrix.mul_one, nonsing_inv_mul R hRdet]

private lemma inv_mul_eq_conj_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef) :
    P⁻¹ * S = (CFC.sqrt P)⁻¹ * ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) * CFC.sqrt P := by
  calc P⁻¹ * S
      = ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) * S * ((CFC.sqrt P)⁻¹ * CFC.sqrt P) := by
        rw [inv_cfcSqrt_mul_self_eq_inv hP, inv_cfcSqrt_mul_cfcSqrt hP, Matrix.mul_one]
    _ = (CFC.sqrt P)⁻¹ * ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) * CFC.sqrt P := by
        simp only [Matrix.mul_assoc]

private lemma aeval_conj_matrix {A V : Matrix n n 𝕜} (hV : IsUnit V) (p : 𝕜[X]) :
    aeval (V⁻¹ * A * V) p = V⁻¹ * aeval A p * V := by
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  let φ : Matrix n n 𝕜 →ₐ[𝕜] Matrix n n 𝕜 :=
    { toFun := fun M ↦ V⁻¹ * M * V
      map_one' := by rw [Matrix.mul_one, nonsing_inv_mul V hVdet]
      map_mul' := fun M N ↦ by
        calc V⁻¹ * (M * N) * V
            = V⁻¹ * M * (V * V⁻¹) * N * V := by
              rw [mul_nonsing_inv V hVdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (V⁻¹ * M * V) * (V⁻¹ * N * V) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, nonsing_inv_mul V hVdet] }
  exact DFunLike.congr_fun
    (show aeval (V⁻¹ * A * V) = φ.comp (aeval A) by ext; simp [φ]) p

private lemma toEuclideanLin_inv_cfcSqrt_apply {P : Matrix n n 𝕜} (hP : P.PosDef)
    (v : EuclideanSpace 𝕜 n) :
    (CFC.sqrt P)⁻¹.toEuclideanLin ((CFC.sqrt P).toEuclideanLin v) = v ∧
      (CFC.sqrt P).toEuclideanLin ((CFC.sqrt P)⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_vec, ← toEuclideanLin_mul_vec, inv_cfcSqrt_mul_cfcSqrt hP,
    cfcSqrt_mul_inv_cfcSqrt hP]
  simp [toEuclideanLin, toLpLin_one]

private lemma aeval_pcg_toEuclideanLin {P S : Matrix n n 𝕜} (hP : P.PosDef) (q : 𝕜[X])
    (v : EuclideanSpace 𝕜 n) :
    (CFC.sqrt P).toEuclideanLin ((aeval (P⁻¹ * S).toEuclideanLin q) v) =
      (aeval ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).toEuclideanLin q)
        ((CFC.sqrt P).toEuclideanLin v) := by
  rw [Matrix.aeval_toEuclideanLin_eq, Matrix.aeval_toEuclideanLin_eq, inv_mul_eq_conj_whitened hP,
    aeval_conj_matrix (isUnit_cfcSqrt_of_posDef hP) q, toEuclideanLin_mul_vec,
    toEuclideanLin_mul_vec, (toEuclideanLin_inv_cfcSqrt_apply hP _).2]

@[simp]
theorem pcgIterate_zero {P : Matrix n n 𝕜} (hP : P.PosDef) (S : Matrix n n 𝕜)
    (b x₀ : EuclideanSpace 𝕜 n) :
    pcgIterate P S b x₀ 0 = x₀ := by
  rw [pcgIterate_def, Matrix.cgIterate_zero]
  exact (toEuclideanLin_inv_cfcSqrt_apply hP x₀).1

theorem weightedNormSq_eq_energyNorm_sq {S : Matrix n n 𝕜} (hS : S.PosSemidef)
    (v : EuclideanSpace 𝕜 n) :
    weightedNormSq S v = S.energyNorm v ^ 2 := by
  rw [weightedNormSq_def, Matrix.energyNorm_def, Real.sq_sqrt]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
  exact hS.re_dotProduct_nonneg v.ofLp

theorem energyNorm_eq_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (v : EuclideanSpace 𝕜 n) :
    S.energyNorm v =
      ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).energyNorm ((CFC.sqrt P).toEuclideanLin v) := by
  let R := CFC.sqrt P
  have hinner : ⟪R.toEuclideanLin v, (R⁻¹ * S * R⁻¹).toEuclideanLin (R.toEuclideanLin v)⟫_𝕜 =
      ⟪v, S.toEuclideanLin v⟫_𝕜 := by
    have h1 : (R⁻¹ * S * R⁻¹).toEuclideanLin (R.toEuclideanLin v) =
        R⁻¹.toEuclideanLin (S.toEuclideanLin v) := by
      rw [toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
        (toEuclideanLin_inv_cfcSqrt_apply hP v).1]
    have hRh : (R⁻¹)ᴴ = R⁻¹ := by
      rw [conjTranspose_nonsing_inv,
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
    rw [h1, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hRh,
      (toEuclideanLin_inv_cfcSqrt_apply hP v).1]
  rw [Matrix.energyNorm_def, Matrix.energyNorm_def, hinner]

theorem energyNorm_sub_pcgIterate_eq_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (hS : S.PosDef) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let R := CFC.sqrt P
    let S_hat := R⁻¹ * S * R⁻¹
    S.energyNorm (S⁻¹.toEuclideanLin b - pcgIterate P S b x₀ k) =
      S_hat.energyNorm
        (S_hat⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin b) -
          S_hat.cgIterate (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k) := by
  intro R S_hat
  rw [energyNorm_eq_whitened hP]
  have h1 : R.toEuclideanLin (pcgIterate P S b x₀ k) =
      S_hat.cgIterate (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k := by
    rw [pcgIterate_def]
    exact (toEuclideanLin_inv_cfcSqrt_apply hP _).2
  have h2 : R.toEuclideanLin (S⁻¹.toEuclideanLin b) =
      S_hat⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin b) := by
    rw [inv_whitened_eq hP hS, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP b).2]
  rw [map_sub, h1, h2]

private lemma whitened_initial_err_eq {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) :
    let R := CFC.sqrt P
    let S_hat := R⁻¹ * S * R⁻¹
    R.toEuclideanLin x₀ - S_hat⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin b) =
      -(R.toEuclideanLin (S⁻¹.toEuclideanLin b - x₀)) := by
  intro R S_hat
  rw [map_sub, inv_whitened_eq hP hS, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
    (toEuclideanLin_inv_cfcSqrt_apply hP b).2]
  abel

/-- The `k`-th PCG iterate satisfies `x_k - x₀ ∈ 𝒦_k(P⁻¹ S, P⁻¹ (b - S x₀))`. -/
theorem pcgIterate_sub_mem_krylovSubspace {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (hS : S.PosDef) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    pcgIterate P S b x₀ k - x₀ ∈
      Module.End.krylovSubspace (P⁻¹ * S).toEuclideanLin
        (P⁻¹.toEuclideanLin (b - S.toEuclideanLin x₀)) k := by
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  have hsub := Matrix.cgIterate_sub_mem_krylovSubspace hS_hat
    (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
  rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hsub ⊢
  rcases hsub with ⟨q, hq, hqx⟩
  refine ⟨q, hq, ?_⟩
  have hr0 : R.toEuclideanLin (P⁻¹.toEuclideanLin (b - S.toEuclideanLin x₀)) =
      R⁻¹.toEuclideanLin b - S_hat.toEuclideanLin (R.toEuclideanLin x₀) := by
    rw [← inv_cfcSqrt_mul_self_eq_inv hP, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP _).2, map_sub]
    congr 1
    rw [toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP x₀).1]
  have hL : R.toEuclideanLin ((aeval (P⁻¹ * S).toEuclideanLin q)
      (P⁻¹.toEuclideanLin (b - S.toEuclideanLin x₀))) =
      R.toEuclideanLin (pcgIterate P S b x₀ k - x₀) := by
    rw [aeval_pcg_toEuclideanLin hP, hr0, hqx, map_sub, pcgIterate_def,
      (toEuclideanLin_inv_cfcSqrt_apply hP _).2]
  have hres := congrArg R⁻¹.toEuclideanLin hL
  rwa [(toEuclideanLin_inv_cfcSqrt_apply hP _).1,
    (toEuclideanLin_inv_cfcSqrt_apply hP _).1] at hres

/-- Petrov–Galerkin orthogonality for PCG: `⟪b - S x_k, w⟫ = 0` for all
`w ∈ 𝒦_k(P⁻¹ S, P⁻¹ (b - S x₀))`. -/
theorem pcgIterate_orthog {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) {w : EuclideanSpace 𝕜 n}
    (hw : w ∈ Module.End.krylovSubspace (P⁻¹ * S).toEuclideanLin
      (P⁻¹.toEuclideanLin (b - S.toEuclideanLin x₀)) k) :
    ⟪b - S.toEuclideanLin (pcgIterate P S b x₀ k), w⟫_𝕜 = 0 := by
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hw
  rcases hw with ⟨q, hq, hqw⟩
  have hr0 : R.toEuclideanLin (P⁻¹.toEuclideanLin (b - S.toEuclideanLin x₀)) =
      R⁻¹.toEuclideanLin b - S_hat.toEuclideanLin (R.toEuclideanLin x₀) := by
    rw [← inv_cfcSqrt_mul_self_eq_inv hP, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP _).2, map_sub]
    congr 1
    rw [toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP x₀).1]
  have hRw_mem : R.toEuclideanLin w ∈
      Module.End.krylovSubspace S_hat.toEuclideanLin
        (R⁻¹.toEuclideanLin b - S_hat.toEuclideanLin (R.toEuclideanLin x₀)) k := by
    rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT]
    exact ⟨q, hq, by rw [← hqw, aeval_pcg_toEuclideanLin hP, hr0]⟩
  have horth := Matrix.cgIterate_orthog hS_hat (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
    hRw_mem
  have hxk : R.toEuclideanLin (pcgIterate P S b x₀ k) =
      S_hat.cgIterate (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k := by
    rw [pcgIterate_def]; exact (toEuclideanLin_inv_cfcSqrt_apply hP _).2
  have hres : R⁻¹.toEuclideanLin (b - S.toEuclideanLin (pcgIterate P S b x₀ k)) =
      R⁻¹.toEuclideanLin b - S_hat.toEuclideanLin
        (S_hat.cgIterate (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k) := by
    rw [map_sub]; congr 1
    rw [← hxk, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP _).1]
  have hRh : (R⁻¹)ᴴ = R⁻¹ := by
    rw [conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  rw [← horth, ← hres, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, hRh, (toEuclideanLin_inv_cfcSqrt_apply hP _).1]

end PCGDefinitions

/-! ### 2. Theorem 3: PCG Energy-Norm Polynomial, Spectral, and Chebyshev Bounds -/

section TheoremEight

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma l2_opNorm_aeval_le_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (p : 𝕜[X]) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i : n, ‖p.eval (hA.eigenvalues i : 𝕜)‖ ≤ M) :
    open scoped Matrix.Norms.L2Operator in ‖aeval A p‖ ≤ M := by
  open scoped Matrix.Norms.L2Operator in
  let U := hA.eigenvectorUnitary
  have hU_inv : (U : Matrix n n 𝕜)⁻¹ = ((star U : unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hspec : A = (U : Matrix n n 𝕜) * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (U : Matrix n n 𝕜)⁻¹ := by rw [hU_inv]; exact hA.spectral_theorem.trans rfl
  rw [Matrix.aeval_conj_diagonal Unitary.isUnit_coe _ hspec p, hU_inv,
    CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hM0).mpr hM

private lemma energyNorm_aeval_le_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (p : 𝕜[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : n, ‖p.eval (hA.isHermitian.eigenvalues i : 𝕜)‖ ≤ M)
    (v : EuclideanSpace 𝕜 n) :
    A.energyNorm ((aeval A.toEuclideanLin p) v) ≤ M * A.energyNorm v := by
  open scoped Matrix.Norms.L2Operator in
  have hcommA : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
    simpa only [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ ↑(NNReal.sqrt x.toNNReal)) (fun x : ℝ ↦ x) A
  have hcomm_p : ∀ q : 𝕜[X], CFC.sqrt A * aeval A q = aeval A q * CFC.sqrt A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial m c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, (hcommA.pow_right m).eq]
  have henorm : ∀ w : EuclideanSpace 𝕜 n, A.energyNorm w = ‖(CFC.sqrt A).toEuclideanLin w‖ := by
    intro w
    have h0 : 0 ≤ CFC.sqrt A := CFC.sqrt_nonneg A
    have hS_herm : (CFC.sqrt A).IsHermitian := by simpa using h0.1
    have hS_sq : CFC.sqrt A * CFC.sqrt A = A := by rw [← sq, CFC.sq_sqrt A]
    have hinner : ⟪(CFC.sqrt A).toEuclideanLin w, (CFC.sqrt A).toEuclideanLin w⟫_𝕜 =
        ⟪w, A.toEuclideanLin w⟫_𝕜 := by
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq,
        ← toEuclideanLin_mul_vec, hS_sq]
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre : ‖(CFC.sqrt A).toEuclideanLin w‖ ^ 2 = RCLike.re ⟪w, A.toEuclideanLin w⟫_𝕜 := by
      simpa using congr_arg RCLike.re hinner
    rw [Matrix.energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]
  rw [Matrix.aeval_toEuclideanLin_eq, henorm, henorm]
  have hmul : (CFC.sqrt A).toEuclideanLin ((aeval A p).toEuclideanLin v) =
      (aeval A p).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    rw [← toEuclideanLin_mul_vec, ← toEuclideanLin_mul_vec, hcomm_p p]
  rw [hmul]
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_aeval_le_of_isHermitian hA.isHermitian p hM0 hM)
      (norm_nonneg _))

private lemma spectrum_conj_eq {A V : Matrix n n 𝕜} (hV : IsUnit V) :
    spectrum 𝕜 (V⁻¹ * A * V) = spectrum 𝕜 A := by
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hVinvdet : IsUnit V⁻¹.det :=
    (isUnit_iff_isUnit_det V⁻¹).mp (isUnit_nonsing_inv_iff.mpr hV)
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one]
  have hconj : μ • (1 : Matrix n n 𝕜) - V⁻¹ * A * V =
      V⁻¹ * (μ • (1 : Matrix n n 𝕜) - A) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      nonsing_inv_mul V hVdet]
  rw [hconj, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_mul, det_mul, mul_assoc]
  exact ⟨fun h ↦ hVdet.mul_right_iff.mp (hVinvdet.mul_left_iff.mp h),
    fun h ↦ hVinvdet.mul (h.mul hVdet)⟩

private lemma spectrum_conj_right_inv {A V : Matrix n n 𝕜} (hV : IsUnit V) :
    spectrum 𝕜 (V * A * V⁻¹) = spectrum 𝕜 A := by
  have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  have hVinvdet : IsUnit V⁻¹.det :=
    (isUnit_iff_isUnit_det V⁻¹).mp (isUnit_nonsing_inv_iff.mpr hV)
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one]
  have hconj : μ • (1 : Matrix n n 𝕜) - V * A * V⁻¹ =
      V * (μ • (1 : Matrix n n 𝕜) - A) * V⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_nonsing_inv V hVdet]
  rw [hconj, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_mul, det_mul, mul_assoc]
  exact ⟨fun h ↦ hVinvdet.mul_right_iff.mp (hVdet.mul_left_iff.mp h),
    fun h ↦ hVdet.mul (h.mul hVinvdet)⟩

private lemma spectrum_isHermitian_eq_range_eigenvalues {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    spectrum 𝕜 A = Set.range (fun i : n ↦ (hA.eigenvalues i : 𝕜)) := by
  let U := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  have hU_inv : U⁻¹ = ((star hA.eigenvectorUnitary : unitaryGroup n 𝕜) : Matrix n n 𝕜) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hspec : A = U * diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) * U⁻¹ := by
    rw [hU_inv]; exact hA.spectral_theorem.trans rfl
  have hsp : spectrum 𝕜 A = spectrum 𝕜 (diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) := by
    conv_lhs => rw [hspec]
    exact spectrum_conj_right_inv Unitary.isUnit_coe
  rw [hsp]
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
    show μ • (1 : Matrix n n 𝕜) - diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) =
      diagonal (fun i ↦ μ - (hA.eigenvalues i : 𝕜)) by
      ext i j; by_cases hij : i = j <;> simp [hij],
    det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Set.mem_range, sub_eq_zero]
  exact exists_congr fun _ ↦ eq_comm

private lemma spectrum_inv_mul_eq_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef) :
    spectrum 𝕜 (P⁻¹ * S) = spectrum 𝕜 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) := by
  rw [inv_mul_eq_conj_whitened hP]
  exact spectrum_conj_eq (isUnit_cfcSqrt_of_posDef hP)

private lemma l2_opNorm_le_of_conj_posDef [Nonempty n] {A V : Matrix n n 𝕜} (hA : A.PosDef)
    (hV : IsUnit V) :
    open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ ‖V⁻¹ * A * V‖ := by
  open scoped Matrix.Norms.L2Operator in
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i₀ := e ⟨0, Fintype.card_pos⟩
  let v := hA.isHermitian.eigenvectorBasis i₀
  have hv_norm : ‖v‖ = 1 := hA.isHermitian.eigenvectorBasis.orthonormal.1 i₀
  have hv_eig : A.toEuclideanLin v = (‖A‖ : 𝕜) • v := by
    have h1 := hA.isHermitian.toEuclideanLin_eigenvectorBasis i₀
    rwa [show hA.isHermitian.eigenvalues i₀ = hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
        from by rw [← hA.isHermitian.eigenvalues_apply_equivOfCardEq],
      ← hA.posSemidef.l2_opNorm_eq_eigenvalues₀_zero] at h1
  let w := V⁻¹.toEuclideanLin v
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hv0 : v = 0 := by
      have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
      calc v = (V * V⁻¹).toEuclideanLin v := by
            rw [mul_nonsing_inv V hVdet]; simp [toEuclideanLin, toLpLin_one]
        _ = V.toEuclideanLin w := by rw [toEuclideanLin_mul_vec]
        _ = 0 := by rw [hw0, map_zero]
    simp [hv0] at hv_norm
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_eig : (V⁻¹ * A * V).toEuclideanLin w = (‖A‖ : 𝕜) • w := by
    have hVdet : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
    have hVw : V.toEuclideanLin w = v := by
      rw [← toEuclideanLin_mul_vec, mul_nonsing_inv V hVdet]; simp [toEuclideanLin, toLpLin_one]
    rw [toEuclideanLin_mul_vec, toEuclideanLin_mul_vec, hVw, hv_eig, map_smul]
  have hle : ‖A‖ * ‖w‖ ≤ ‖V⁻¹ * A * V‖ * ‖w‖ := by
    calc ‖A‖ * ‖w‖ = ‖(‖A‖ : 𝕜) • w‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg A)]
      _ = ‖(V⁻¹ * A * V).toEuclideanLin w‖ := by rw [hw_eig]
      _ ≤ ‖V⁻¹ * A * V‖ * ‖w‖ := (V⁻¹ * A * V).l2_opNorm_mulVec w
  exact le_of_mul_le_mul_right hle hw_pos

/-- **Whitened condition-number bound (`preconditioning.tex:670-680`)**: the `ℓ₂` condition number
of the symmetric whitened operator `R⁻¹ S R⁻¹` (`R = CFC.sqrt P`) is at most `cond2 (P⁻¹ S)`. -/
theorem cond2_whitened_le_cond2_inv_mul {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef) :
    let R := CFC.sqrt P
    cond2 (R⁻¹ * S * R⁻¹) ≤ cond2 (P⁻¹ * S) := by
  intro R
  by_cases hne : Nonempty n
  · open scoped Matrix.Norms.L2Operator in
    let S_hat := R⁻¹ * S * R⁻¹
    have hS_hat : S_hat.PosDef := posDef_whitened hP hS
    have hR : IsUnit R := isUnit_cfcSqrt_of_posDef hP
    have hnorm : ‖S_hat‖ ≤ ‖P⁻¹ * S‖ := by
      rw [inv_mul_eq_conj_whitened hP]
      exact l2_opNorm_le_of_conj_posDef hS_hat hR
    have hinv_conj : (P⁻¹ * S)⁻¹ = R⁻¹ * S_hat⁻¹ * R := by
      have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP.isUnit
      have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
      have hP_eq : P = R * R := (CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg).symm
      rw [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv P hPdet, inv_whitened_eq hP hS]
      calc S⁻¹ * P
          = (R⁻¹ * R) * S⁻¹ * (R * R) := by rw [nonsing_inv_mul R hRdet, Matrix.one_mul, hP_eq]
        _ = R⁻¹ * (R * S⁻¹ * R) * R := by simp only [Matrix.mul_assoc]
    have hnorm_inv : ‖S_hat⁻¹‖ ≤ ‖(P⁻¹ * S)⁻¹‖ := by
      rw [hinv_conj]
      exact l2_opNorm_le_of_conj_posDef hS_hat.inv hR
    rw [cond2_def, cond2_def, Matrix.l2CondNumber_def, Matrix.l2CondNumber_def]
    exact mul_le_mul hnorm hnorm_inv (norm_nonneg _) (norm_nonneg _)
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim (R⁻¹ * S * R⁻¹) 0, Subsingleton.elim (P⁻¹ * S) 0]

private lemma energyNorm_aeval_pcg_eq_whitened {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (p : 𝕜[X]) (v : EuclideanSpace 𝕜 n) :
    S.energyNorm ((aeval (P⁻¹ * S).toEuclideanLin p) v) =
      ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).energyNorm
        ((aeval ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹).toEuclideanLin p)
          ((CFC.sqrt P).toEuclideanLin v)) := by
  rw [energyNorm_eq_whitened hP, aeval_pcg_toEuclideanLin hP]

/-- **PCG residual-polynomial optimality (`preconditioning.tex:675`, `IsLeast` form)**: the `k`-th
PCG iterate achieves the minimal `S`-energy error over all residual polynomials `p ∈ 𝒫_k` with
`p(0) = 1`. -/
theorem isLeast_pcg_energyNorm_residualPolySet {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (hS : S.PosDef) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    IsLeast
      {r : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        r = S.energyNorm ((aeval (P⁻¹ * S).toEuclideanLin p) (x_star - x₀))}
      (S.energyNorm (x_star - pcgIterate P S b x₀ k)) := by
  intro x_star
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  have hleast := Matrix.isLeast_energyNorm_cgIterate_sub hS_hat
    (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
  have hx : R.toEuclideanLin (x_star - x₀) =
      -(R.toEuclideanLin x₀ - S_hat⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin b)) := by
    rw [map_sub, inv_whitened_eq hP hS, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
      (toEuclideanLin_inv_cfcSqrt_apply hP b).2]
    abel
  have h_eq_set :
      {r : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        r = S.energyNorm ((aeval (P⁻¹ * S).toEuclideanLin p) (x_star - x₀))} =
      (fun p : 𝕜[X] ↦ S_hat.energyNorm ((aeval S_hat.toEuclideanLin p)
        (R.toEuclideanLin x₀ - S_hat⁻¹.toEuclideanLin (R⁻¹.toEuclideanLin b)))) ''
        Polynomial.residualPolySet 𝕜 k := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor <;> rintro ⟨p, hp, hpr⟩ <;> refine ⟨p, hp, ?_⟩
    · rw [hpr, energyNorm_aeval_pcg_eq_whitened hP p (x_star - x₀), hx, map_neg,
        Matrix.energyNorm_neg]
    · rw [← hpr, energyNorm_aeval_pcg_eq_whitened hP p (x_star - x₀), hx, map_neg,
        Matrix.energyNorm_neg]
  rw [h_eq_set, energyNorm_sub_pcgIterate_eq_whitened hP hS]
  conv_rhs => rw [← neg_sub, Matrix.energyNorm_neg]
  exact hleast

/-- **PCG residual-polynomial infimum (`preconditioning.tex:675`)**: exact residual-polynomial
infimum formula for the `k`-th PCG energy-norm error. -/
theorem pcg_energyNorm_eq_sInf_residualPolySet {P S : Matrix n n 𝕜} (hP : P.PosDef)
    (hS : S.PosDef) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (x_star - pcgIterate P S b x₀ k) =
      sInf {r : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        r = S.energyNorm ((aeval (P⁻¹ * S).toEuclideanLin p) (x_star - x₀))} :=
  (isLeast_pcg_energyNorm_residualPolySet hP hS b x₀ k).csInf_eq.symm

omit [RCLike 𝕜] in
private lemma le_biSup_of_finite {s : Set 𝕜} (hs : s.Finite) (f : 𝕜 → ℝ)
    {z : 𝕜} (hz : z ∈ s) :
    f z ≤ ⨆ w ∈ s, f w := by
  classical
  have hsub : Set.range (fun w : 𝕜 ↦ ⨆ (_ : w ∈ s), f w) ⊆ insert 0 (f '' s) := by
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ s
    · simp only [ciSup_pos hw]; exact Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
    · simp [hw]
  have hbdd : BddAbove (Set.range (fun w : 𝕜 ↦ ⨆ (_ : w ∈ s), f w)) :=
    ((hs.image f).insert 0).bddAbove.mono hsub
  have hbdd_z : BddAbove (Set.range fun _ : z ∈ s ↦ f z) := (Set.finite_range _).bddAbove
  exact (le_ciSup hbdd_z hz).trans (le_ciSup hbdd z)

omit [RCLike 𝕜] in
private lemma biSup_nonneg_of_finite {s : Set 𝕜} (hs : s.Finite) (f : 𝕜 → ℝ)
    (hf : ∀ z ∈ s, 0 ≤ f z) :
    0 ≤ ⨆ w ∈ s, f w := by
  by_cases hs_ne : s.Nonempty
  · obtain ⟨z, hz⟩ := hs_ne
    exact (hf z hz).trans (le_biSup_of_finite hs f hz)
  · rw [Set.not_nonempty_iff_eq_empty.mp hs_ne]
    simp

/-- **PCG polynomial spectral bound (`preconditioning.tex:676`, polynomial-wise form)**: for every
residual polynomial `p ∈ 𝒫_k` with `p(0) = 1`,
`‖x - x_k‖_S ≤ (sup_{z ∈ λ(P⁻¹ S)} |p(z)|) ‖x - x_0‖_S`. -/
theorem pcg_energyNorm_le_eval_spectrum {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) {k : ℕ} {p : 𝕜[X]}
    (hp : p ∈ Polynomial.residualPolySet 𝕜 k) :
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      (⨆ z ∈ spectrum 𝕜 (P⁻¹ * S), ‖p.eval z‖) * S.energyNorm (x_star - x₀) := by
  intro x_star
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  have hspec_eq : spectrum 𝕜 (P⁻¹ * S) =
      Set.range (fun i : n ↦ (hS_hat.isHermitian.eigenvalues i : 𝕜)) := by
    rw [spectrum_inv_mul_eq_whitened hP,
      spectrum_isHermitian_eq_range_eigenvalues hS_hat.isHermitian]
  have hfin : (spectrum 𝕜 (P⁻¹ * S)).Finite := by rw [hspec_eq]; exact Set.finite_range _
  let M : ℝ := ⨆ z ∈ spectrum 𝕜 (P⁻¹ * S), ‖p.eval z‖
  have hM0 : 0 ≤ M := biSup_nonneg_of_finite hfin _ fun _ _ ↦ norm_nonneg _
  have hM : ∀ i : n, ‖p.eval (hS_hat.isHermitian.eigenvalues i : 𝕜)‖ ≤ M := fun i ↦
    le_biSup_of_finite hfin (fun z ↦ ‖p.eval z‖) (by rw [hspec_eq]; exact ⟨i, rfl⟩)
  have h1 := (isLeast_pcg_energyNorm_residualPolySet hP hS b x₀ k).2 ⟨p, hp, rfl⟩
  have h2 : S.energyNorm ((aeval (P⁻¹ * S).toEuclideanLin p) (x_star - x₀)) ≤
      M * S.energyNorm (x_star - x₀) := by
    rw [energyNorm_aeval_pcg_eq_whitened hP p (x_star - x₀),
      energyNorm_eq_whitened hP (x_star - x₀)]
    exact energyNorm_aeval_le_of_posSemidef hS_hat.posSemidef p hM0 hM _
  exact h1.trans h2

/-- **PCG spectral minimax bound (`preconditioning.tex:676`)**: spectral polynomial minimax upper
bound for the `k`-th PCG energy-norm error. -/
theorem pcg_energyNorm_le_sInf_spectrum {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      sInf {r : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        r = (⨆ z ∈ spectrum 𝕜 (P⁻¹ * S), ‖p.eval z‖) * S.energyNorm (x_star - x₀)} := by
  intro x_star
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet k, rfl⟩⟩ ?_
  rintro r ⟨p, hp, rfl⟩
  exact pcg_energyNorm_le_eval_spectrum hP hS b x₀ hp

/-- **PCG Chebyshev bound (`preconditioning.tex:677`, whitened `cond2` form)**: Chebyshev
convergence rate with `κ = cond2 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹)`. -/
theorem pcg_energyNorm_le_chebyshev_sqrt {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    let κ := cond2 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹)
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x_star - x₀) := by
  intro x_star κ
  by_cases hne : Nonempty n
  · let R := CFC.sqrt P
    let S_hat := R⁻¹ * S * R⁻¹
    have hS_hat : S_hat.PosDef := posDef_whitened hP hS
    have hcg := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hS_hat
      (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
    dsimp only at hcg
    rw [energyNorm_sub_pcgIterate_eq_whitened hP hS, ← neg_sub, Matrix.energyNorm_neg]
    rw [whitened_initial_err_eq hP hS b x₀, Matrix.energyNorm_neg,
      ← energyNorm_eq_whitened hP, ← cond2_def] at hcg
    exact hcg
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    have hx1 : x_star - pcgIterate P S b x₀ k = 0 := Subsingleton.elim _ 0
    have hx2 : x_star - x₀ = 0 := Subsingleton.elim _ 0
    rw [hx1, hx2, Matrix.energyNorm_zero_right, mul_zero]

private lemma chebyshev_factor_mono {κ₁ κ₂ : ℝ} (h1 : 1 ≤ κ₁) (h12 : κ₁ ≤ κ₂) (k : ℕ) :
    ((Real.sqrt κ₁ - 1) / (Real.sqrt κ₁ + 1)) ^ k ≤
      ((Real.sqrt κ₂ - 1) / (Real.sqrt κ₂ + 1)) ^ k := by
  have hnn1 : 0 ≤ κ₁ := by linarith
  have hs1 : 1 ≤ Real.sqrt κ₁ := by rwa [Real.le_sqrt zero_le_one hnn1, one_pow]
  have hs12 : Real.sqrt κ₁ ≤ Real.sqrt κ₂ := Real.sqrt_le_sqrt h12
  have hs2 : 1 ≤ Real.sqrt κ₂ := hs1.trans hs12
  have hbase_nn : 0 ≤ (Real.sqrt κ₁ - 1) / (Real.sqrt κ₁ + 1) :=
    div_nonneg (sub_nonneg.mpr hs1) (by linarith)
  have hbase_le : (Real.sqrt κ₁ - 1) / (Real.sqrt κ₁ + 1) ≤
      (Real.sqrt κ₂ - 1) / (Real.sqrt κ₂ + 1) := by
    have hp1 : 0 < Real.sqrt κ₁ + 1 := by linarith
    have hp2 : 0 < Real.sqrt κ₂ + 1 := by linarith
    rw [div_le_div_iff₀ hp1 hp2]
    nlinarith
  exact pow_le_pow_left₀ hbase_nn hbase_le k

/-- **PCG Chebyshev bound (`preconditioning.tex:677`)**: Chebyshev rate with `κ = cond2 (P⁻¹ S)`.
-/
theorem pcg_energyNorm_le_chebyshev_inv_mul {P S : Matrix n n 𝕜} (hP : P.PosDef) (hS : S.PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := S⁻¹.toEuclideanLin b
    let κ := cond2 (P⁻¹ * S)
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x_star - x₀) := by
  intro x_star κ
  by_cases hne : Nonempty n
  · let S_hat := (CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹
    have hS_hat : S_hat.PosDef := posDef_whitened hP hS
    have h1 : 1 ≤ cond2 S_hat := by
      rw [cond2_def]; exact Matrix.one_le_l2CondNumber hS_hat.isUnit
    have h12 : cond2 S_hat ≤ κ := cond2_whitened_le_cond2_inv_mul hP hS
    have hpow := chebyshev_factor_mono h1 h12 k
    refine (pcg_energyNorm_le_chebyshev_sqrt hP hS b x₀ k).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow zero_le_two) (S.energyNorm_nonneg _)
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    have hx1 : x_star - pcgIterate P S b x₀ k = 0 := Subsingleton.elim _ 0
    have hx2 : x_star - x₀ = 0 := Subsingleton.elim _ 0
    rw [hx1, hx2, Matrix.energyNorm_zero_right, mul_zero]

end TheoremEight

/-! ### 3. Theorem 4: Finite Termination for `I + Z` (`thm:I+B_rankr`) -/

section TheoremNine

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma aeval_apply_of_apply_eq_smul {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (T : Module.End 𝕜 V) (q : 𝕜[X]) {v : V} {c : 𝕜} (hv : T v = c • v) :
    (aeval T q) v = (q.eval c) • v := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, LinearMap.add_apply, hp, hr, eval_add, add_smul]
  | monomial m a =>
    have hpow : (T ^ m) v = (c ^ m) • v := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, ← pow_succ]
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow, smul_smul, eval_monomial, mul_comm a]

private lemma degree_prod_finset_le {ι : Type*} (s : Finset ι) (f : ι → 𝕜[X]) :
    (∏ i ∈ s, f i).degree ≤ ∑ i ∈ s, (f i).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degree_mul_le _ _).trans (add_le_add le_rfl ih)

/-- **Finite CG termination for `I + Z` (`thm:I+B_rankr`, `preconditioning.tex:683-686`,
`k`-monotone form)**: if `(1 + Z).PosDef` and `Z.rank + 1 ≤ k`, then
`(1 + Z).cgIterate b x₀ k = (1 + Z)⁻¹ b`. -/
theorem thm_I_add_Z_cg_terminates_of_le {Z : Matrix n n 𝕜} (hM : (1 + Z).PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) {k : ℕ} (hk : Z.rank + 1 ≤ k) :
    (1 + Z).cgIterate b x₀ k = (1 + Z)⁻¹.toEuclideanLin b := by
  have hZh : Z.IsHermitian := by
    have h1Z : (1 + Z)ᴴ = 1 + Z := hM.isHermitian.eq
    rw [conjTranspose_add, conjTranspose_one] at h1Z
    exact add_left_cancel h1Z
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let S_nz : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i ↦ hZh.eigenvalues₀ i ≠ 0
  have hS_nz_card : S_nz.card = Z.rank := by
    rw [hZh.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  let eigFinset : Finset 𝕜 :=
    insert (1 : 𝕜) (S_nz.image fun i ↦ ((1 + hZh.eigenvalues₀ i : ℝ) : 𝕜))
  have hcard : eigFinset.card ≤ Z.rank + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans hS_nz_card.le) 1)
  have hmem : ∀ i : n, ((1 + hZh.eigenvalues i : ℝ) : 𝕜) ∈ eigFinset := fun i ↦ by
    let j := e.symm i
    have hij : hZh.eigenvalues i = hZh.eigenvalues₀ j := by
      rw [← hZh.eigenvalues_apply_equivOfCardEq j, Equiv.apply_symm_apply]
    rw [hij]
    by_cases h0 : hZh.eigenvalues₀ j = 0
    · simp only [h0, add_zero, RCLike.ofReal_one]
      exact Finset.mem_insert_self (1 : 𝕜) _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩, rfl⟩)
  have hne0 : ∀ θ ∈ eigFinset, θ ≠ 0 := fun θ hθ ↦ by
    rcases Finset.mem_insert.mp hθ with rfl | himg
    · exact one_ne_zero
    · rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
      let v := hZh.eigenvectorBasis (e j)
      have hv_norm : ‖v‖ = 1 := hZh.eigenvectorBasis.orthonormal.1 (e j)
      have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv_norm
      have hv_eig : (1 + Z).toEuclideanLin v =
          ((1 + hZh.eigenvalues₀ j : ℝ) : 𝕜) • v := by
        have hvZ := hZh.toEuclideanLin_eigenvectorBasis (e j)
        rw [hZh.eigenvalues_apply_equivOfCardEq] at hvZ
        rw [map_add, LinearMap.add_apply, show (1 : Matrix n n 𝕜).toEuclideanLin v = v by
            simp [toEuclideanLin, toLpLin_one], hvZ, RCLike.ofReal_add, RCLike.ofReal_one,
          add_smul, one_smul]
      have hpos : 0 < 1 + hZh.eigenvalues₀ j := by
        have hre : 0 < RCLike.re ⟪v, (1 + Z).toEuclideanLin v⟫_𝕜 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, toLpLin_apply]
          exact hM.re_dotProduct_pos fun hv0 ↦ hv_ne (WithLp.ofLp_injective 2 hv0)
        rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at hre
        simpa using hre
      exact RCLike.ofReal_ne_zero.mpr hpos.ne'
  let p : 𝕜[X] := ∏ θ ∈ eigFinset, (1 - C θ⁻¹ * X)
  have hp_deg : p ∈ Polynomial.degreeLE 𝕜 k := by
    rw [Polynomial.mem_degreeLE]
    refine (degree_prod_finset_le eigFinset _).trans ?_
    have hterm : ∀ θ ∈ eigFinset, (1 - C θ⁻¹ * X).degree ≤ (1 : WithBot ℕ) := fun θ _ ↦
      (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by simp))
        ((degree_mul_le _ _).trans (by
          simpa only [zero_add] using add_le_add degree_C_le degree_X_le)))
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact WithBot.coe_le_coe.mpr (hcard.trans hk)
  have hp0 : p.eval 0 = 1 := by
    simp only [p, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
      Finset.prod_const_one]
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k :=
    Polynomial.mem_residualPolySet_iff.mpr ⟨hp_deg, hp0⟩
  have hp_ann : aeval (1 + Z).toEuclideanLin p = 0 := by
    refine hZh.eigenvectorBasis.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have hv_eig : (1 + Z).toEuclideanLin (hZh.eigenvectorBasis i) =
        ((1 + hZh.eigenvalues i : ℝ) : 𝕜) • hZh.eigenvectorBasis i := by
      rw [map_add, LinearMap.add_apply,
        show (1 : Matrix n n 𝕜).toEuclideanLin (hZh.eigenvectorBasis i) =
          hZh.eigenvectorBasis i by simp [toEuclideanLin, toLpLin_one],
        hZh.toEuclideanLin_eigenvectorBasis i,
        RCLike.ofReal_add, RCLike.ofReal_one, add_smul, one_smul]
    rw [aeval_apply_of_apply_eq_smul _ p hv_eig, LinearMap.zero_apply]
    have hp_eval : p.eval ((1 + hZh.eigenvalues i : ℝ) : 𝕜) = 0 := by
      dsimp only [p]
      rw [eval_prod]
      refine Finset.prod_eq_zero (hmem i) ?_
      rw [eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ (hne0 _ (hmem i)),
        sub_self]
    rw [hp_eval, zero_smul]
  have hle := (Matrix.isLeast_energyNorm_cgIterate_sub hM b x₀ k).2 ⟨p, hp_mem, rfl⟩
  dsimp only at hle
  rw [hp_ann, LinearMap.zero_apply, Matrix.energyNorm_zero_right] at hle
  exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hM).mp
    (le_antisymm hle (Matrix.energyNorm_nonneg _ _)))

/-- **Finite CG termination for `I + Z` (`thm:I+B_rankr`, `preconditioning.tex:683-686`)**: if
`1 + Z` is positive definite, then Conjugate Gradients converges in at most `Z.rank + 1`
iterations. -/
theorem thm_I_add_Z_cg_terminates {Z : Matrix n n 𝕜} (hM : (1 + Z).PosDef)
    (b x₀ : EuclideanSpace 𝕜 n) :
    (1 + Z).cgIterate b x₀ (Z.rank + 1) = (1 + Z)⁻¹.toEuclideanLin b :=
  thm_I_add_Z_cg_terminates_of_le hM b x₀ le_rfl

end TheoremNine

/-! ### 4. Corollary 4: PCG Convergence for `scaledPrecond` and `eq:pcg:bound2` Erratum -/

section CorollaryTen

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_add_of_isUnit_posSemidef {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) : (Q * Qᴴ + B).PosDef := by
  have hQQ : (Q * Qᴴ).PosDef := by
    rw [← star_eq_conjTranspose]
    simpa only [Matrix.mul_one] using hQ.posDef_star_right_conjugate_iff.mpr PosDef.one
  exact hQQ.add_posSemidef hB

private lemma posDef_scaledPrecond {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) : (scaledPrecond Q B r).PosDef := by
  rw [scaledPrecond_eq_precondFromFactor]
  exact precondFromFactor_posDef hQ (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r)

private lemma unitary_whitened_eq_precondCongruence {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let G := scaledMat Q B
    let R := CFC.sqrt P
    let C := CFC.sqrt (1 + G.truncatedSVD r)
    let U := R⁻¹ * Q * C
    IsUnit U ∧ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      R⁻¹ * S * R⁻¹ = U * precondCongruence Q (G.truncatedSVD r) S * Uᴴ := by
  intro S P G R C U
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  have hGr1 : (1 + G.truncatedSVD r).PosDef :=
    posDef_one_add_of_posSemidef (posSemidef_truncatedSVD (posSemidef_scaledMat Q hB) r)
  have hRunit : IsUnit R := isUnit_cfcSqrt_of_posDef hP
  have hCunit : IsUnit C := isUnit_cfcSqrt_of_posDef hGr1
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hRunit
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hCunit
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhdet : IsUnit Qᴴ.det :=
    (isUnit_iff_isUnit_det Qᴴ).mp (by rw [← star_eq_conjTranspose]; exact hQ.star)
  have hRh : (R⁻¹)ᴴ = R⁻¹ := by
    rw [conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq]
  have hCh : Cᴴ = C :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 + G.truncatedSVD r))).isHermitian.eq
  have hCC : C * C = 1 + G.truncatedSVD r :=
    CFC.sqrt_mul_sqrt_self _ hGr1.posSemidef.nonneg
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hUUh : U * Uᴴ = 1 := by
    calc U * Uᴴ = (R⁻¹ * Q * C) * (Cᴴ * Qᴴ * R⁻¹ᴴ) := by
          simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = R⁻¹ * (Q * (C * C) * Qᴴ) * R⁻¹ := by
          rw [hCh, hRh]; simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (R * R) * R⁻¹ := by rw [hCC, hRR, ← scaledPrecond_def]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul R hRdet, mul_nonsing_inv R hRdet, Matrix.mul_one]
  have hUhU : Uᴴ * U = 1 := _root_.mul_eq_one_comm.mp hUUh
  have hUunit : IsUnit U := (isUnit_iff_isUnit_det U).mpr (isUnit_det_of_left_inverse hUhU)
  refine ⟨hUunit, hUUh, hUhU, ?_⟩
  rw [precondCongruence_def]
  have hleft : U * (C⁻¹ * Q⁻¹) = R⁻¹ := by
    calc (R⁻¹ * Q * C) * (C⁻¹ * Q⁻¹)
        = R⁻¹ * (Q * ((C * C⁻¹) * Q⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (Q * Q⁻¹) := by rw [mul_nonsing_inv C hCdet, Matrix.one_mul]
      _ = R⁻¹ := by rw [mul_nonsing_inv Q hQdet, Matrix.mul_one]
  have hright : (Q⁻¹ᴴ * C⁻¹) * Uᴴ = R⁻¹ := by
    calc (Q⁻¹ᴴ * C⁻¹) * Uᴴ
        = (Q⁻¹ᴴ * C⁻¹) * (Cᴴ * Qᴴ * R⁻¹ᴴ) := by
          simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Q⁻¹ᴴ * ((C⁻¹ * C) * Qᴴ)) * R⁻¹ := by
          rw [hCh, hRh]; simp only [Matrix.mul_assoc]
      _ = (Q⁻¹ᴴ * Qᴴ) * R⁻¹ := by rw [nonsing_inv_mul C hCdet, Matrix.one_mul]
      _ = R⁻¹ := by rw [conjTranspose_nonsing_inv, nonsing_inv_mul Qᴴ hQhdet, Matrix.one_mul]
  calc R⁻¹ * S * R⁻¹
      = (U * (C⁻¹ * Q⁻¹)) * S * ((Q⁻¹ᴴ * C⁻¹) * Uᴴ) := by rw [hleft, hright]
    _ = U * (C⁻¹ * (Q⁻¹ * S * Q⁻¹ᴴ) * C⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]

private lemma rank_scaledMat_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) :
    (scaledMat Q B).rank = B.rank := by
  refine le_antisymm ?_ ?_
  · rw [scaledMat_def]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hB_eq : B = Q * scaledMat Q B * Qᴴ := by
      have h1 := add_eq_precondFromFactor_scaledMat (Q := Q) (B := B) hQ
      rw [precondFromFactor_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one] at h1
      exact add_left_cancel h1
    nth_rewrite 1 [hB_eq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma rank_sub_one_whitened {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let R := CFC.sqrt P
    (R⁻¹ * S * R⁻¹ - 1).rank = B.rank - r := by
  intro S P R
  let G := scaledMat Q B
  let M_c := precondCongruence Q (G.truncatedSVD r) S
  obtain ⟨hUunit, hUUh, _, hconj⟩ := unitary_whitened_eq_precondCongruence hQ hB r
  set U := R⁻¹ * Q * CFC.sqrt (1 + G.truncatedSVD r)
  have hUhunit : IsUnit Uᴴ := by rw [← star_eq_conjTranspose]; exact hUunit.star
  have hsub_conj : R⁻¹ * S * R⁻¹ - 1 = U * (M_c - 1) * Uᴴ := by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUh]
  have hrank_eq : (R⁻¹ * S * R⁻¹ - 1).rank = (M_c - 1).rank := by
    refine le_antisymm ?_ ?_
    · rw [hsub_conj]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · have hinv_conj : M_c - 1 = U⁻¹ * (R⁻¹ * S * R⁻¹ - 1) * (Uᴴ)⁻¹ := by
        have hUdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hUunit
        have hUhdet : IsUnit Uᴴ.det := (isUnit_iff_isUnit_det Uᴴ).mp hUhunit
        rw [hsub_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul U hUdet,
          Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv Uᴴ hUhdet, Matrix.mul_one]
      rw [hinv_conj]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [hrank_eq]
  have hMc := precondCongruence_scaledPrecond_posDef hQ hB r
  have hMc1 : (M_c - 1).IsHermitian := hMc.isHermitian.sub isHermitian_one
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hMc.isHermitian
  let b := hsym.eigenvectorBasis (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n))
  have hanti : Antitone (fun j ↦ hMc.isHermitian.eigenvalues₀ j - 1) := fun a b hab ↦
    sub_le_sub_right (hMc.isHermitian.eigenvalues₀_antitone hab) 1
  have hb : ∀ j, (M_c - 1).toEuclideanLin (b j) =
      ((hMc.isHermitian.eigenvalues₀ j - 1 : ℝ) : 𝕜) • b j := fun j ↦ by
    have hj : M_c.toEuclideanLin (b j) = (hMc.isHermitian.eigenvalues₀ j : 𝕜) • b j := by
      change M_c.toEuclideanLin (b j) =
        (hsym.eigenvalues (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) j : 𝕜) • b j
      exact hsym.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)) j
    rw [map_sub, LinearMap.sub_apply, hj, show (1 : Matrix n n 𝕜).toEuclideanLin (b j) = b j by
        simp [toEuclideanLin, toLpLin_one], RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul,
      one_smul]
  have heig_sub : ∀ j, hMc1.eigenvalues₀ j = hMc.isHermitian.eigenvalues₀ j - 1 := fun j ↦
    congrFun ((isSymmetric_toEuclideanLin_iff.mpr hMc1).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace b hanti hb) j
  rw [hMc1.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  have hBrank_le : B.rank ≤ Fintype.card n := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  have hGrank : G.rank = B.rank := rank_scaledMat_eq hQ
  have hfilt :
      Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ hMc1.eigenvalues₀ j ≠ 0) =
      Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ (j : ℕ) < B.rank - r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, heig_sub, sub_ne_zero]
    rw [precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r j]
    split_ifs with hj
    · refine ⟨fun _ ↦ hj, fun _ ↦ ?_⟩
      let idx : Fin (Fintype.card n) := ⟨r + j, by omega⟩
      have hpos : 0 < hG.isHermitian.eigenvalues₀ idx := by
        refine lt_of_le_of_ne (hG.eigenvalues₀_nonneg idx) fun h0 ↦ ?_
        have hle : G.rank ≤ (idx : ℕ) :=
          (hG.rank_le_iff_eigenvalues₀_eq_zero (idx : ℕ)).mpr fun l hl ↦
            le_antisymm ((hG.isHermitian.eigenvalues₀_antitone hl).trans h0.symm.le)
              (hG.eigenvalues₀_nonneg l)
        dsimp [idx] at hle; omega
      linarith
    · simp [hj]
  rw [hfilt, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- **Scaled PCG finite termination (`cor:pcg_scaled`, `preconditioning.tex:704`, `k`-monotone
form)**: PCG with `scaledPrecond Q B r` on `S = Q * Qᴴ + B` converges to the exact solution in
at most `B.rank - r + 1` steps. -/
theorem cor_pcg_scaled_termination_of_le {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) (b x₀ : EuclideanSpace 𝕜 n) {k : ℕ}
    (hk : B.rank - r + 1 ≤ k) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    pcgIterate P S b x₀ k = S⁻¹.toEuclideanLin b := by
  intro S P
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  let Z := S_hat - 1
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  have hM : (1 + Z).PosDef := by simpa only [Z, add_sub_cancel] using hS_hat
  have hrank : Z.rank + 1 ≤ k := by rw [rank_sub_one_whitened hQ hB r]; exact hk
  have hcg := thm_I_add_Z_cg_terminates_of_le hM
    (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) hrank
  simp only [Z, add_sub_cancel] at hcg
  rw [pcgIterate_def, hcg, inv_whitened_eq hP hS, toEuclideanLin_mul_vec, toEuclideanLin_mul_vec,
    (toEuclideanLin_inv_cfcSqrt_apply hP _).2, (toEuclideanLin_inv_cfcSqrt_apply hP _).1]

/-- **Scaled PCG finite termination (`cor:pcg_scaled`, `preconditioning.tex:704`)**: exact PCG
termination at iteration `B.rank - r + 1`. -/
theorem cor_pcg_scaled_termination {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (r : ℕ) (b x₀ : EuclideanSpace 𝕜 n) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    pcgIterate P S b x₀ (B.rank - r + 1) = S⁻¹.toEuclideanLin b :=
  cor_pcg_scaled_termination_of_le hQ hB r b x₀ le_rfl

/-- **Scaled PCG one-step termination (`cor:pcg_scaled`, `B.rank ≤ r` case)**: when
`B.rank ≤ r`, PCG with `scaledPrecond Q B r` terminates in `1` step. -/
theorem cor_pcg_scaled_termination_of_rank_le {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : B.rank ≤ r) (b x₀ : EuclideanSpace 𝕜 n) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    pcgIterate P S b x₀ 1 = S⁻¹.toEuclideanLin b :=
  cor_pcg_scaled_termination_of_le hQ hB r b x₀ (by omega)

/-- Characterization of the distinct eigenvalues `S_eig` of
`(scaledPrecond Q B r)⁻¹ * (Q * Qᴴ + B)`: `(S_eig : Set 𝕜) = spectrum 𝕜 (P⁻¹ * S)`,
`S_eig.card ≤ B.rank - r + 1`, and `S_eig ⊆ {1} ∪ {1 + eigenvalues₀ G i | r ≤ i < B.rank}`
(with equality whenever `B.rank < Fintype.card n ∨ (0 < r ∧ 0 < Fintype.card n)`). -/
theorem spectrum_scaledPrecond_inv_mul_eq {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let hG := posSemidef_scaledMat Q hB
    let tailFinset : Finset 𝕜 :=
      insert 1 ((Finset.univ.filter
        (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank)).image
          (fun i ↦ ((1 + hG.isHermitian.eigenvalues₀ i : ℝ) : 𝕜)))
    ∃ S_eig : Finset 𝕜,
      (S_eig : Set 𝕜) = spectrum 𝕜 (P⁻¹ * S) ∧
        S_eig.card ≤ B.rank - r + 1 ∧
        S_eig ⊆ tailFinset ∧
        ((B.rank < Fintype.card n ∨ (0 < r ∧ 0 < Fintype.card n)) → S_eig = tailFinset) := by
  intro S P hG tailFinset
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  let M_c := precondCongruence Q ((scaledMat Q B).truncatedSVD r) S
  have hMc := precondCongruence_scaledPrecond_posDef hQ hB r
  obtain ⟨hUunit, hUUh, _, hconj⟩ := unitary_whitened_eq_precondCongruence hQ hB r
  set U := (CFC.sqrt P)⁻¹ * Q * CFC.sqrt (1 + (scaledMat Q B).truncatedSVD r)
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUUh
  have hspec_eq : spectrum 𝕜 (P⁻¹ * S) =
      Set.range (fun k : Fin (Fintype.card n) ↦ (hMc.isHermitian.eigenvalues₀ k : 𝕜)) := by
    rw [spectrum_inv_mul_eq_whitened hP, hconj, ← hUinv, spectrum_conj_right_inv hUunit,
      spectrum_isHermitian_eq_range_eigenvalues hMc.isHermitian]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by rw [← hMc.isHermitian.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e k, by rw [hMc.isHermitian.eigenvalues_apply_equivOfCardEq]⟩
  let S_eig : Finset 𝕜 := Finset.univ.image fun k : Fin (Fintype.card n) ↦
    (hMc.isHermitian.eigenvalues₀ k : 𝕜)
  have hS_eig_coe : (S_eig : Set 𝕜) = spectrum 𝕜 (P⁻¹ * S) := by
    rw [hspec_eq]; ext z; simp [S_eig]
  have hBrank_le : B.rank ≤ Fintype.card n := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hsub : S_eig ⊆ tailFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    rw [precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r k]
    split_ifs with hk
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨r + k, by omega⟩, ?_, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [RCLike.ofReal_one]; exact Finset.mem_insert_self (1 : 𝕜) _
  have htail_card : tailFinset.card ≤ B.rank - r + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine Finset.card_image_le.trans ?_
    rw [← Fintype.card_coe]
    have hinj : Function.Injective (fun i : {i : Fin (Fintype.card n) //
          i ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦
            r ≤ (j : ℕ) ∧ (j : ℕ) < B.rank)} ↦
        (⟨(i.1 : ℕ) - r, by
          have hi := (Finset.mem_filter.mp i.2).2; omega⟩ : Fin (B.rank - r))) := by
      intro a b hab
      have ha := (Finset.mem_filter.mp a.2).2
      have hb := (Finset.mem_filter.mp b.2).2
      have hval := congrArg Fin.val hab
      dsimp only at hval
      exact Subtype.ext (Fin.ext (by omega))
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin _)
  refine ⟨S_eig, hS_eig_coe, (Finset.card_le_card hsub).trans htail_card, hsub, fun hcond ↦ ?_⟩
  refine Finset.Subset.antisymm hsub fun z hz ↦ ?_
  rcases Finset.mem_insert.mp hz with rfl | himg
  · have hlt : B.rank - r < Fintype.card n := by rcases hcond with h | ⟨h1, h2⟩ <;> omega
    refine Finset.mem_image.mpr ⟨⟨B.rank - r, hlt⟩, Finset.mem_univ _, ?_⟩
    rw [precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r ⟨B.rank - r, hlt⟩]
    simp
  · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let k : Fin (Fintype.card n) := ⟨(i : ℕ) - r, by omega⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
    rw [precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r k]
    have hk : (k : ℕ) < B.rank - r := by dsimp [k]; omega
    split_ifs
    have hidx : (⟨r + (k : ℕ), by omega⟩ : Fin (Fintype.card n)) = i :=
      Fin.ext (by dsimp [k]; omega)
    rw [hidx]

/-- **Scaled PCG clustered spectral bound (`cor:pcg_scaled`, `eq:pcg:bound1`,
`preconditioning.tex:699`)**: minimax bound over the `≤ B.rank - r + 1` distinct eigenvalues
`S_eig` of `(scaledPrecond Q B r)⁻¹ * S`. -/
theorem cor_pcg_scaled_bound1 {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (r : ℕ) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let x_star := S⁻¹.toEuclideanLin b
    ∃ S_eig : Finset 𝕜,
      (S_eig : Set 𝕜) = spectrum 𝕜 (P⁻¹ * S) ∧
        S_eig.card ≤ B.rank - r + 1 ∧
        S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
          sInf {r_val : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
            r_val = (⨆ z ∈ S_eig, ‖p.eval z‖) * S.energyNorm (x_star - x₀)} := by
  intro S P x_star
  obtain ⟨S_eig, hS_eig, hcard, -, -⟩ := spectrum_scaledPrecond_inv_mul_eq hQ hB r
  refine ⟨S_eig, hS_eig, hcard, ?_⟩
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet k, rfl⟩⟩ ?_
  rintro r_val ⟨p, hp, rfl⟩
  refine (pcg_energyNorm_le_eval_spectrum hP hS b x₀ hp).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (S.energyNorm_nonneg _)
  have hnonneg : 0 ≤ ⨆ w ∈ S_eig, ‖p.eval w‖ :=
    biSup_nonneg_of_finite S_eig.finite_toSet _ fun _ _ ↦ norm_nonneg _
  refine ciSup_le fun z ↦ ?_
  by_cases hz : z ∈ spectrum 𝕜 (P⁻¹ * S)
  · simp only [ciSup_pos hz]
    exact le_biSup_of_finite S_eig.finite_toSet (fun w ↦ ‖p.eval w‖) (hS_eig ▸ hz)
  · rw [ciSup_neg hz, Real.sSup_empty]; exact hnonneg

/-- **Scaled PCG tail-eigenvalue minimax bound (`cor:pcg_scaled`, `eq:pcg:bound1`,
`preconditioning.tex:699, 713-714`)**: explicit tail-eigenvalue minimax bound over
`{1} ∪ {1 + eigenvalues₀ G i | r ≤ i < B.rank}`. -/
theorem cor_pcg_scaled_bound1_tail {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (r : ℕ) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let hG := posSemidef_scaledMat Q hB
    let tailFinset : Finset 𝕜 :=
      insert 1 ((Finset.univ.filter
        (fun i : Fin (Fintype.card n) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) < B.rank)).image
          (fun i ↦ ((1 + hG.isHermitian.eigenvalues₀ i : ℝ) : 𝕜)))
    let x_star := S⁻¹.toEuclideanLin b
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      sInf {r_val : ℝ | ∃ p ∈ Polynomial.residualPolySet 𝕜 k,
        r_val = (⨆ z ∈ tailFinset, ‖p.eval z‖) * S.energyNorm (x_star - x₀)} := by
  intro S P hG tailFinset x_star
  obtain ⟨S_eig, hS_eig, _, hsub, -⟩ := spectrum_scaledPrecond_inv_mul_eq hQ hB r
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
  refine le_csInf ⟨_, ⟨1, Polynomial.one_mem_residualPolySet k, rfl⟩⟩ ?_
  rintro r_val ⟨p, hp, rfl⟩
  refine (pcg_energyNorm_le_eval_spectrum hP hS b x₀ hp).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (S.energyNorm_nonneg _)
  rw [← hS_eig]
  have hsup_le : ∀ z ∈ (S_eig : Set 𝕜), ‖p.eval z‖ ≤ ⨆ w ∈ tailFinset, ‖p.eval w‖ :=
    fun z hz ↦ le_biSup_of_finite (tailFinset.finite_toSet) (fun w ↦ ‖p.eval w‖) (hsub hz)
  have hnonneg : 0 ≤ ⨆ w ∈ tailFinset, ‖p.eval w‖ :=
    biSup_nonneg_of_finite (tailFinset.finite_toSet) _ fun _ _ ↦ norm_nonneg _
  refine ciSup_le fun z ↦ ?_
  by_cases hz : z ∈ (S_eig : Set 𝕜)
  · simp only [ciSup_pos hz]; exact hsup_le z hz
  · rw [ciSup_neg hz, Real.sSup_empty]; exact hnonneg

private lemma eigenvalues_whitened_scaledPrecond_mem_Icc {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) (i : n) :
    let hS_hat := posDef_whitened (posDef_scaledPrecond hQ hB r)
      (posDef_add_of_isUnit_posSemidef hQ hB)
    let hG := posSemidef_scaledMat Q hB
    hS_hat.isHermitian.eigenvalues i ∈
      Set.Icc 1 (1 + if h : r < Fintype.card n then
        hG.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) := by
  intro hS_hat hG
  let S := Q * Qᴴ + B
  let P := scaledPrecond Q B r
  let S_hat := (CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹
  let M_c := precondCongruence Q ((scaledMat Q B).truncatedSVD r) S
  have hMc := precondCongruence_scaledPrecond_posDef hQ hB r
  obtain ⟨hUunit, hUUh, _, hconj⟩ := unitary_whitened_eq_precondCongruence hQ hB r
  set U := (CFC.sqrt P)⁻¹ * Q * CFC.sqrt (1 + (scaledMat Q B).truncatedSVD r)
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUUh
  have hspec_eq : spectrum 𝕜 S_hat = spectrum 𝕜 M_c := by
    change spectrum 𝕜 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) = spectrum 𝕜 M_c
    rw [hconj, ← hUinv]
    exact spectrum_conj_right_inv hUunit
  have hmem : (hS_hat.isHermitian.eigenvalues i : 𝕜) ∈ spectrum 𝕜 M_c := by
    rw [← hspec_eq, spectrum_isHermitian_eq_range_eigenvalues hS_hat.isHermitian]
    exact ⟨i, rfl⟩
  rw [spectrum_isHermitian_eq_range_eigenvalues hMc.isHermitian] at hmem
  rcases hmem with ⟨j, hj⟩
  dsimp only at hj
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hj0 : hS_hat.isHermitian.eigenvalues i = hMc.isHermitian.eigenvalues₀ (e.symm j) := by
    apply (RCLike.ofReal_inj (K := 𝕜)).mp
    rw [← hj, ← hMc.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j),
      Equiv.apply_symm_apply]
  rw [hj0, precondCongruence_scaledPrecond_eigenvalues₀ hQ hB r (e.symm j)]
  have hBrank_le : B.rank ≤ Fintype.card n := by
    rw [hB.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  by_cases hlt : (e.symm j : ℕ) < B.rank - r
  · have hr : r < Fintype.card n := by omega
    simp only [hlt, ↓reduceDIte, hr]
    have hle_idx : (⟨r, hr⟩ : Fin (Fintype.card n)) ≤ ⟨r + (e.symm j : ℕ), by omega⟩ :=
      Fin.mk_le_mk.mpr (Nat.le_add_right r _)
    exact ⟨by linarith [hG.eigenvalues₀_nonneg ⟨r + (e.symm j : ℕ), by omega⟩],
      add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone hle_idx)⟩
  · simp only [hlt, ↓reduceDIte]
    split_ifs with hr
    · exact ⟨le_rfl, le_add_of_nonneg_right (hG.eigenvalues₀_nonneg _)⟩
    · exact ⟨le_rfl, by simp⟩

/-- **Scaled PCG universal Chebyshev rate (`cor:pcg_scaled`, `preconditioning.tex:708`)**:
for every `Q, B, r`, PCG with `scaledPrecond Q B r` converges at the Chebyshev rate with
`κ = 1 + λ_{r+1}(G)` (where `λ_{r+1}(G) = 0` if `r ≥ n`). -/
theorem cor_pcg_scaled_chebyshev_universal {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (r : ℕ) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let hG := posSemidef_scaledMat Q hB
    let x_star := S⁻¹.toEuclideanLin b
    let κ := 1 + if h : r < Fintype.card n then hG.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x_star - x₀) := by
  intro S P hG x_star κ
  let R := CFC.sqrt P
  let S_hat := R⁻¹ * S * R⁻¹
  have hP : P.PosDef := posDef_scaledPrecond hQ hB r
  have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
  have hS_hat : S_hat.PosDef := posDef_whitened hP hS
  have hκ_ge : 1 ≤ κ := by
    dsimp only [κ]
    split_ifs with hr
    · exact le_add_of_nonneg_right (hG.eigenvalues₀_nonneg _)
    · simp
  have heig : ∀ i : n, hS_hat.isHermitian.eigenvalues i ∈ Set.Icc 1 κ :=
    eigenvalues_whitened_scaledPrecond_mem_Icc hQ hB r
  have hcg := Matrix.energyNorm_cgIterate_sub_le_chebyshev hS_hat zero_lt_one hκ_ge heig
    (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
  dsimp only at hcg
  rw [div_one] at hcg
  rw [energyNorm_sub_pcgIterate_eq_whitened hP hS, ← neg_sub, Matrix.energyNorm_neg]
  rw [whitened_initial_err_eq hP hS b x₀, Matrix.energyNorm_neg,
    ← energyNorm_eq_whitened hP] at hcg
  exact hcg

/-- **Conditional scaled PCG Chebyshev bound (`cor:pcg_scaled`, `eq:pcg:bound2`,
`preconditioning.tex:700`)**: when `B.rank < Fintype.card n ∨ r = 0` (and `r < Fintype.card n`),
literal `eq:pcg:bound2` holds with `κ = (1 + λ_{r+1}(G)) / (1 + λ_n(G))`. -/
theorem cor_pcg_scaled_bound2_of_rank_lt_or_zero [Nonempty n] {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r < Fintype.card n)
    (hcond : B.rank < Fintype.card n ∨ r = 0) (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let hG := posSemidef_scaledMat Q hB
    let x_star := S⁻¹.toEuclideanLin b
    let κ := (1 + hG.isHermitian.eigenvalues₀ ⟨r, hr⟩) /
      (1 + hG.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x_star - x₀) := by
  intro S P hG x_star κ
  have hGrank : (scaledMat Q B).rank = B.rank := rank_scaledMat_eq hQ
  rcases hcond with hlt | rfl
  · have hlast : hG.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 :=
      hG.eigenvalues₀_eq_zero_of_rank_le (hGrank ▸ Nat.le_sub_one_of_lt hlt) _ le_rfl
    have hκ : κ = 1 + if h : r < Fintype.card n then
        hG.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0 := by
      simp [κ, hlast, hr]
    rw [hκ]
    exact cor_pcg_scaled_chebyshev_universal hQ hB r b x₀ k
  · let R := CFC.sqrt P
    let S_hat := R⁻¹ * S * R⁻¹
    have hP : P.PosDef := posDef_scaledPrecond hQ hB 0
    have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
    have hS_hat : S_hat.PosDef := posDef_whitened hP hS
    let lastIdx : Fin (Fintype.card n) :=
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    let μ := 1 + hG.isHermitian.eigenvalues₀ lastIdx
    let L := 1 + hG.isHermitian.eigenvalues₀ ⟨0, hr⟩
    have hμ_pos : 0 < μ := by linarith [hG.eigenvalues₀_nonneg lastIdx]
    have hμL : μ ≤ L :=
      add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone (Fin.zero_le lastIdx))
    let M_c := precondCongruence Q ((scaledMat Q B).truncatedSVD 0) S
    have hMc := precondCongruence_scaledPrecond_posDef hQ hB 0
    obtain ⟨hUunit, hUUh, _, hconj⟩ := unitary_whitened_eq_precondCongruence hQ hB 0
    set U := (CFC.sqrt P)⁻¹ * Q * CFC.sqrt (1 + (scaledMat Q B).truncatedSVD 0)
    have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUUh
    have hspec_eq : spectrum 𝕜 S_hat = spectrum 𝕜 M_c := by
      change spectrum 𝕜 ((CFC.sqrt P)⁻¹ * S * (CFC.sqrt P)⁻¹) = spectrum 𝕜 M_c
      rw [hconj, ← hUinv]
      exact spectrum_conj_right_inv hUunit
    have heig : ∀ i : n, hS_hat.isHermitian.eigenvalues i ∈ Set.Icc μ L := fun i ↦ by
      have hmem : (hS_hat.isHermitian.eigenvalues i : 𝕜) ∈ spectrum 𝕜 M_c := by
        rw [← hspec_eq, spectrum_isHermitian_eq_range_eigenvalues hS_hat.isHermitian]
        exact ⟨i, rfl⟩
      rw [spectrum_isHermitian_eq_range_eigenvalues hMc.isHermitian] at hmem
      rcases hmem with ⟨j, hj⟩
      dsimp only at hj
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      have hj0 : hS_hat.isHermitian.eigenvalues i = hMc.isHermitian.eigenvalues₀ (e.symm j) := by
        apply (RCLike.ofReal_inj (K := 𝕜)).mp
        rw [← hj, ← hMc.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j),
          Equiv.apply_symm_apply]
      have hlast_le : e.symm j ≤ lastIdx :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e.symm j).isLt)
      rw [hj0, precondCongruence_scaledPrecond_eigenvalues₀ hQ hB 0 (e.symm j)]
      split_ifs with hlt
      · have h0 : (⟨0 + (e.symm j : ℕ), by omega⟩ : Fin (Fintype.card n)) = e.symm j :=
          Fin.ext (by simp)
        rw [h0]
        exact ⟨add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone hlast_le),
          add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))⟩
      · have hG0 : hG.isHermitian.eigenvalues₀ (e.symm j) = 0 :=
          hG.eigenvalues₀_eq_zero_of_rank_le (hGrank.le) (e.symm j) (by omega)
        rw [← add_zero (1 : ℝ), ← hG0]
        exact ⟨add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone hlast_le),
          add_le_add le_rfl (hG.isHermitian.eigenvalues₀_antitone (Fin.zero_le _))⟩
    have hcg := Matrix.energyNorm_cgIterate_sub_le_chebyshev hS_hat hμ_pos hμL heig
      (R⁻¹.toEuclideanLin b) (R.toEuclideanLin x₀) k
    dsimp only at hcg
    rw [energyNorm_sub_pcgIterate_eq_whitened hP hS, ← neg_sub, Matrix.energyNorm_neg]
    rw [whitened_initial_err_eq hP hS b x₀, Matrix.energyNorm_neg,
      ← energyNorm_eq_whitened hP] at hcg
    exact hcg

/-- **Rank-deficient scaled PCG Chebyshev bound (`cor:pcg_scaled`, `preconditioning.tex:708`)**:
when `B.rank < Fintype.card n` (and `r < Fintype.card n`), `eq:pcg:bound2` simplifies to
`κ = 1 + λ_{r+1}(G)`. -/
theorem cor_pcg_scaled_bound2_of_rank_lt [Nonempty n] {Q B : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) {r : ℕ} (hr : r < Fintype.card n) (hlt : B.rank < Fintype.card n)
    (b x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let S := Q * Qᴴ + B
    let P := scaledPrecond Q B r
    let hG := posSemidef_scaledMat Q hB
    let x_star := S⁻¹.toEuclideanLin b
    let κ := 1 + hG.isHermitian.eigenvalues₀ ⟨r, hr⟩
    S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * S.energyNorm (x_star - x₀) := by
  intro S P hG x_star κ
  have hlast : hG.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 :=
    hG.eigenvalues₀_eq_zero_of_rank_le
      ((rank_scaledMat_eq hQ).symm ▸ Nat.le_sub_one_of_lt hlt) _ le_rfl
  have h2 := cor_pcg_scaled_bound2_of_rank_lt_or_zero hQ hB hr (Or.inl hlt) b x₀ k
  simpa [κ, hlast] using h2

/-- **Erratum disproof for literal `eq:pcg:bound2` (`preconditioning.tex:700`)**: when
`1 ≤ r < B.rank = Fintype.card n`, literal `eq:pcg:bound2` fails on a concrete `2 × 2` real
system (`Q = 1`, `B = diagonal ![2, 1]`, `r = 1`, `k = 1`, `b = (1, 1)`, `x₀ = 0`): the
literal formula gives `κ_lit = (1 + λ₁(G)) / (1 + λ₁(G)) = 1` and right-hand side `0`, whereas
`1`-step PCG has strictly positive `S`-energy error. -/
theorem not_cor_pcg_scaled_bound2_fullRank_fin_two :
    ∃ (Q B : Matrix (Fin 2) (Fin 2) ℝ) (r k : ℕ) (b x₀ : EuclideanSpace ℝ (Fin 2))
      (hB : B.PosSemidef) (hr_lt : r < B.rank) (hfull : B.rank = Fintype.card (Fin 2)),
      IsUnit Q ∧ 1 ≤ r ∧ k < B.rank - r + 1 ∧
        let S := Q * Qᴴ + B
        let P := scaledPrecond Q B r
        let hG := posSemidef_scaledMat Q hB
        let x_star := S⁻¹.toEuclideanLin b
        let hr_card : r < Fintype.card (Fin 2) := hr_lt.trans_le hfull.le
        let κ_lit := (1 + hG.isHermitian.eigenvalues₀ ⟨r, hr_card⟩) /
          (1 + hG.isHermitian.eigenvalues₀
            ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
        ¬ (S.energyNorm (x_star - pcgIterate P S b x₀ k) ≤
            2 * ((Real.sqrt κ_lit - 1) / (Real.sqrt κ_lit + 1)) ^ k *
              S.energyNorm (x_star - x₀)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hQ : IsUnit Q := isUnit_one
  have hB : B.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_pd : B.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hBrank : B.rank = 2 := by
    have hBunit : IsUnit B := hB_pd.isUnit
    have hker : LinearMap.ker B.toEuclideanLin = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro u v huv
      apply WithLp.ofLp_injective 2
      exact mulVec_injective_iff_isUnit.mpr hBunit
        (by simpa [toEuclideanLin, toLpLin_apply] using huv)
    have hlin := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
    rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hlin
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hlin]
  have hfull : B.rank = Fintype.card (Fin 2) := by rw [hBrank, Fintype.card_fin]
  have hr_lt : (1 : ℕ) < B.rank := by rw [hBrank]; decide
  refine ⟨Q, B, 1, 1, b, 0, hB, hr_lt, hfull, hQ, le_rfl, by rw [hBrank]; decide, ?_⟩
  intro S P hG x_star hr_card κ_lit hle
  have hG_eq : scaledMat Q B = B := by simp [scaledMat_def, Q]
  have hG_eig : hG.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 := by
    have heigB : hB.isHermitian.eigenvalues₀ = ![(2 : ℝ), 1] := by
      have hanti : Antitone ![(2 : ℝ), 1] := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all
      have hb : ∀ i : Fin 2, B.toEuclideanLin (EuclideanSpace.basisFun (Fin 2) ℝ i) =
          (![(2 : ℝ), 1] i) • EuclideanSpace.basisFun (Fin 2) ℝ i := fun i ↦ by
        apply WithLp.ofLp_injective 2; ext j
        fin_cases i <;> fin_cases j <;> simp [B, toEuclideanLin, toLpLin_apply]
      exact (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvalues_eq_of_eigenbasis
        finrank_euclideanSpace (EuclideanSpace.basisFun (Fin 2) ℝ) hanti hb
    have heig_congr : hG.isHermitian.eigenvalues₀ ⟨1, by simp⟩ =
        hB.isHermitian.eigenvalues₀ ⟨1, by simp⟩ := by
      congr 1
    rw [heig_congr, heigB]; rfl
  have hrhs0 :
      2 * ((Real.sqrt ((1 + hG.isHermitian.eigenvalues₀ ⟨1, hr_lt.trans_le hfull.le⟩) /
          (1 + hG.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1,
            Nat.sub_lt Fintype.card_pos one_pos⟩)) - 1) /
        (Real.sqrt ((1 + hG.isHermitian.eigenvalues₀ ⟨1, hr_lt.trans_le hfull.le⟩) /
          (1 + hG.isHermitian.eigenvalues₀ ⟨Fintype.card (Fin 2) - 1,
            Nat.sub_lt Fintype.card_pos one_pos⟩)) + 1)) ^ 1 *
        S.energyNorm (x_star - 0) = 0 := by
    have hidx : (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :
        Fin (Fintype.card (Fin 2))) = ⟨1, by simp⟩ := Fin.ext (by simp)
    have hden : 1 + hG.isHermitian.eigenvalues₀ ⟨1, by simp⟩ ≠ 0 := by
      rw [hG_eig]; norm_num
    rw [hidx, div_self hden, Real.sqrt_one, sub_self, zero_div, pow_one, mul_zero, zero_mul]
  rw [hrhs0] at hle
  have hS : S.PosDef := posDef_add_of_isUnit_posSemidef hQ hB
  have hP : P.PosDef := posDef_scaledPrecond hQ hB 1
  have hzero : x_star - pcgIterate P S b 0 1 = 0 :=
    (Matrix.energyNorm_eq_zero_iff hS).mp (le_antisymm hle (Matrix.energyNorm_nonneg _ _))
  have hsol : pcgIterate P S b 0 1 = x_star := (sub_eq_zero.mp hzero).symm
  have hmem := pcgIterate_sub_mem_krylovSubspace hP hS b 0 1
  rw [map_zero, sub_zero, sub_zero, hsol, Module.End.krylovSubspace_one,
    Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨c, hc⟩
  have hsingB : ∀ i : Fin 2, B.toEuclideanLin.singularValues i = ![(2 : ℝ), 1] i := fun i ↦ by
    have hsq : ∀ j : Fin 2, (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) =
        ((![(2 : ℝ), 1] j) ^ 2) • EuclideanSpace.basisFun (Fin 2) ℝ j := fun j ↦ by
      rw [LinearMap.comp_apply, show LinearMap.adjoint B.toEuclideanLin = B.toEuclideanLin from
        by rw [← toEuclideanLin_conjTranspose_eq_adjoint, hB.isHermitian.eq]]
      apply WithLp.ofLp_injective 2; ext k
      fin_cases j <;> fin_cases k <;>
        simp [B, toEuclideanLin, toLpLin_apply]; norm_num
    have hanti2 : Antitone (fun j : Fin 2 ↦ (![(2 : ℝ), 1] j) ^ 2) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all
    have hsing_sq := B.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (EuclideanSpace.basisFun (Fin 2) ℝ) hanti2 hsq i
    exact (sq_eq_sq₀ (B.toEuclideanLin.singularValues_nonneg i)
      (by fin_cases i <;> norm_num)).mp hsing_sq
  have hBsvd : B.truncatedSVD 1 = diagonal ![(2 : ℝ), 0] := by
    have hlo : ∀ i : ℕ, i < 1 → (3 / 2 : ℝ) ≤ B.toEuclideanLin.singularValues i := fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have h0 := hsingB 0
      change B.toEuclideanLin.singularValues (0 : ℕ) = 2 at h0
      linarith
    have hhi : B.toEuclideanLin.singularValues 1 < (3 / 2 : ℝ) := by
      have h1 := hsingB 1
      change B.toEuclideanLin.singularValues (1 : ℕ) = 1 at h1
      linarith
    rw [← Matrix.truncSvdTol_eq_truncatedSVD B hlo hhi]
    exact Matrix.truncSvdTol_diag_two_one_fin_two_mid
  have hP_eq : P = diagonal ![(3 : ℝ), 1] := by
    simp only [P, scaledPrecond_def, Q, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      hG_eq, hBsvd]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hS_eq : S = diagonal ![(3 : ℝ), 2] := by
    simp only [S, Q, conjTranspose_one, Matrix.mul_one, B]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hPinv : P⁻¹ = diagonal ![(1 / 3 : ℝ), 1] := by
    rw [hP_eq]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hSinv : S⁻¹ = diagonal ![(1 / 3 : ℝ), 1 / 2] := by
    rw [hS_eq]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
  simp only [x_star, hPinv, hSinv, PiLp.smul_apply, smul_eq_mul, toEuclideanLin, toLpLin_apply,
    mulVec_diagonal, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

end CorollaryTen

end Papers.arxiv_2304_12162

end
