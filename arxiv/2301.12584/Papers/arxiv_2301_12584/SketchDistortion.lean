module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bharadwaj, Osman Asif Malik, Riley
   Murray, Laura Grigori, Aydin Buluc, James Demmel, "Fast Exact Leverage Score Sampling from
   Khatri-Rao Products with Applications to Tensor Decomposition", arXiv:2301.12584,
   https://arxiv.org/abs/2301.12584. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Papers.arxiv_2301_12584.Preliminaries

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Efficient Computation of Sketch Distortion for Khatri-Rao Products

This module formalizes Section 4.2 and Appendix A.9 of Bharadwaj,
Malik, Murray, Grigori, Buluc, and Demmel (`arXiv:2301.12584`) under standard Lean axioms:

1. **Condition number and sketch distortion (`condNumber`, `sketchDistortion`)**: spectral
   condition number `κ(M) = ‖M‖₂ / σ_min⁺(M)` via `Matrix.rankCondNumber` and subspace sketch
   distortion `D(S, Q) = κ(S * Q) - 1`, together with the subspace-embedding upper bound
   `D(S, Q) ≤ √((1 + ε) / (1 - ε)) - 1`.
2. **SVD and Khatri-Rao Gram identities (`sketchDistortion_eq_of_svd`,
   `krpFin_sketchDistortion_eq_of_svd`, `krpFin_gram_eq_of_svd`)**: avoidance of full Khatri-Rao
   materialization via `S * Q = S * A * V * Σ⁻¹` and `Aᵀ * A = ⊛_k (U_kᵀ * U_k) = V * Σ² * Vᵀ`.
3. **Arithmetic complexity (`distortionComputeOps`, `distortionComputeOps_le`,
   `distortionComputeOps_isBigO`)**: computing `κ(S * Q)` (given `S * A`) requires
   `O(J R^2 + R^3 + ∑_j I_j R^2)` arithmetic operations.
4. **Non-degenerate rank-2 witness (`sketchDistortion_rank_two_witness`)**: concrete `4 × 2`
   Khatri-Rao product with singular values `10, 5` and sketch distortion `2 / 3`.

## Main declarations

- `Papers.arxiv_2301_12584.condNumber`, `condNumber_eq_rankCondNumber`, `condNumber_def`,
  `sketchDistortion`, `sketchDistortion_def`, `sketchDistortion_eq_condNumber_sub_one`,
  `sketchDistortion_le_of_isSubspaceEmbedding`.
- `Papers.arxiv_2301_12584.sketchDistortion_eq_of_svd`, `krpFin_sketchDistortion_eq_of_svd`,
  `krpFin_gram_eq_of_svd`.
- `Papers.arxiv_2301_12584.distortionComputeOps`, `distortionComputeOps_le`,
  `distortionComputeOps_isBigO`.
- `Papers.arxiv_2301_12584.sketchDistortion_rank_two_witness`.

## Source correspondence

- `neurips_2023.tex`, Section 4.2 (`\eqref{eq:distortion_defn}`) & Appendix A.9
  (`\label{appendix:distortion}`, `\eqref{eq:kappa_derivation}`, Eq. (2025)):
  `condNumber`, `sketchDistortion`, `sketchDistortion_eq_of_svd`,
  `krpFin_sketchDistortion_eq_of_svd`, `krpFin_gram_eq_of_svd`, `distortionComputeOps_isBigO`.

## Formalization Notes

None.
-/

public section

open scoped Filter Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_12584

/-! ### 1. Condition number, sketch distortion, and SVD identities -/

/-- Spectral condition number `κ(M) = ‖M‖₂ / σ_min⁺(M)`, defined via `Matrix.rankCondNumber`. -/
noncomputable def condNumber {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (M : Matrix s r ℝ) : ℝ :=
  M.rankCondNumber

/-- Bridge identifying `condNumber` with `Matrix.rankCondNumber`. -/
theorem condNumber_eq_rankCondNumber {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    (M : Matrix s r ℝ) : condNumber M = M.rankCondNumber := by rfl

/-- Definitional expansion of `condNumber`. -/
theorem condNumber_def {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r] (M : Matrix s r ℝ) :
    condNumber M = ‖M‖ / M.minPosSingularValue :=
  M.rankCondNumber_def

/-- Evaluation formula for `condNumber`. -/
@[simp, grind =]
theorem condNumber_apply {s r : Type*} [Fintype s] [Fintype r] [DecidableEq r] (M : Matrix s r ℝ) :
    condNumber M = ‖M‖ / M.minPosSingularValue :=
  M.rankCondNumber_def

/-- Spectral distortion `D(S, Q) = κ(S * Q) - 1` of sketch `S` on orthonormal basis `Q`. -/
noncomputable def sketchDistortion {s m r : Type*} [Fintype s] [Fintype m] [Fintype r]
    [DecidableEq r] (S : Matrix s m ℝ) (Q : Matrix m r ℝ) : ℝ := S.sketchDistortion Q

/-- Definitional expansion of `sketchDistortion`. -/
theorem sketchDistortion_def {s m r : Type*} [Fintype s] [Fintype m] [Fintype r] [DecidableEq r]
    (S : Matrix s m ℝ) (Q : Matrix m r ℝ) :
    sketchDistortion S Q = ‖S * Q‖ / (S * Q).minPosSingularValue - 1 := S.sketchDistortion_def Q

/-- Relation `D(S, Q) = κ(S * Q) - 1`. -/
theorem sketchDistortion_eq_condNumber_sub_one {s m r : Type*} [Fintype s] [Fintype m] [Fintype r]
    [DecidableEq r] (S : Matrix s m ℝ) (Q : Matrix m r ℝ) :
    sketchDistortion S Q = condNumber (S * Q) - 1 := by rw [sketchDistortion_def, condNumber_def]

/-- Subspace-embedding upper bound `sketchDistortion S Q ≤ √((1 + ε)/(1 - ε)) - 1`. -/
theorem sketchDistortion_le_of_isSubspaceEmbedding {s m r : Type*}
    [Fintype s] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Nonempty r]
    {S : Matrix s m ℝ} {Q : Matrix m r ℝ} {ε : ℝ} (hQ : Qᵀ * Q = 1)
    (hS : S.IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) ε) :
    sketchDistortion S Q ≤ Real.sqrt ((1 + ε) / (1 - ε)) - 1 := by
  have hQconj : Qᴴ * Q = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  exact (Matrix.sketchDistortion_le_of_isSubspaceEmbedding hQconj hS).2.2

/-- **SVD distortion computation identity**: if `A = Q * Sigma * Vᵀ` with `IsUnit Sigma` and
`Vᵀ * V = 1`, then `S * Q = S * A * V * Sigma⁻¹`,
`condNumber (S * Q) = condNumber (S * A * V * Sigma⁻¹)`, and
`sketchDistortion S Q = sketchDistortion S (A * V * Sigma⁻¹)`. -/
theorem sketchDistortion_eq_of_svd {s m n r : Type*}
    [Fintype s] [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (S : Matrix s m ℝ) {A : Matrix m n ℝ} {Q : Matrix m r ℝ} {Sigma : Matrix r r ℝ}
    {V : Matrix n r ℝ} (hSigma : IsUnit Sigma) (hV : Vᵀ * V = 1) (hSVD : A = Q * Sigma * Vᵀ) :
    S * Q = S * A * V * Sigma⁻¹ ∧
      condNumber (S * Q) = condNumber (S * A * V * Sigma⁻¹) ∧
      sketchDistortion S Q = sketchDistortion S (A * V * Sigma⁻¹) := by
  have hVconj : Vᴴ * V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hSVDconj : A = Q * Sigma * Vᴴ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  obtain ⟨hSQ, hdist⟩ := S.sketchDistortion_eq_of_svd_factorization hSigma hVconj hSVDconj
  refine ⟨hSQ, ?_, hdist⟩
  simp only [condNumber_def, Matrix.mul_assoc] at hSQ ⊢
  rw [hSQ]

/-- Specialization of `sketchDistortion_eq_of_svd` to a Khatri-Rao product `A = krpFin U`. -/
theorem krpFin_sketchDistortion_eq_of_svd {s N R r : ℕ} {I : Fin N → ℕ}
    (S : Matrix (Fin s) (∀ k : Fin N, Fin (I k)) ℝ)
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ)
    {Q : Matrix (∀ k : Fin N, Fin (I k)) (Fin r) ℝ}
    {Sigma : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin R) (Fin r) ℝ}
    (hSigma : IsUnit Sigma) (hV : Vᵀ * V = 1) (hSVD : krpFin U = Q * Sigma * Vᵀ) :
    S * Q = S * krpFin U * V * Sigma⁻¹ ∧
      condNumber (S * Q) = condNumber (S * krpFin U * V * Sigma⁻¹) ∧
      sketchDistortion S Q = sketchDistortion S (krpFin U * V * Sigma⁻¹) :=
  sketchDistortion_eq_of_svd S hSigma hV hSVD

/-- Gram eigendecomposition identity `(hadamardFin fun k ↦ (U k)ᵀ * U k) = V * (Sigma * Sigma) * Vᵀ`
when `krpFin U = Q * Sigma * Vᵀ`, `Qᵀ * Q = 1`, and `Sigma.IsSymm`. -/
theorem krpFin_gram_eq_of_svd {N R r : ℕ} {I : Fin N → ℕ}
    (U : ∀ k : Fin N, Matrix (Fin (I k)) (Fin R) ℝ)
    {Q : Matrix (∀ k : Fin N, Fin (I k)) (Fin r) ℝ}
    {Sigma : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin R) (Fin r) ℝ}
    (hQ : Qᵀ * Q = 1) (hSigma : Sigma.IsSymm) (hSVD : krpFin U = Q * Sigma * Vᵀ) :
    (hadamardFin fun k ↦ (U k)ᵀ * U k) = V * (Sigma * Sigma) * Vᵀ := by
  rw [← transpose_krpFin_mul_self, hSVD]
  calc (Q * Sigma * Vᵀ)ᵀ * (Q * Sigma * Vᵀ)
      = V * Sigmaᵀ * (Qᵀ * Q) * Sigma * Vᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = V * (Sigma * Sigma) * Vᵀ := by
          rw [hQ, Matrix.mul_one, hSigma.eq]; simp only [Matrix.mul_assoc]

/-! ### 2. Arithmetic operation count for unmaterialized distortion evaluation -/

/-- Arithmetic operation count to evaluate `κ(S * Q) = κ(S * A * V * Σ⁻¹)` given `S * A ∈ ℝ^{J × R}`
and factor matrices `U_j ∈ ℝ^{I_j × R}`:
1. Forming factor Gram matrices `U_jᵀ * U_j` and Hadamard product `Aᵀ * A`:
   `∑ j, 2 * I_j * R^2 + N * R^2` operations;
2. Eigendecomposition of `Aᵀ * A ∈ ℝ^{R × R}` and scaling `V * Σ⁻¹`: `2 * R^3` operations;
3. Multiplying `(S * A) * (V * Σ⁻¹)` and thin SVD of the `J × R` product: `4 * J * R^2 + R^3`
   operations. -/
def distortionComputeOps {N : ℕ} (I : Fin N → ℕ) (J R : ℕ) : ℕ :=
  (∑ j : Fin N, 2 * I j * R ^ 2) + N * R ^ 2 + 3 * R ^ 3 + 4 * J * R ^ 2

/-- Definitional expansion of `distortionComputeOps`. -/
theorem distortionComputeOps_def {N : ℕ} (I : Fin N → ℕ) (J R : ℕ) :
    distortionComputeOps I J R =
      (∑ j : Fin N, 2 * I j * R ^ 2) + N * R ^ 2 + 3 * R ^ 3 + 4 * J * R ^ 2 := by rfl

/-- Non-asymptotic upper bound `distortionComputeOps I J R ≤ 4 * (J * R^2 + R^3 + ∑ j, I j * R^2)`
whenever every factor matrix has positive row count `0 < I j`. -/
theorem distortionComputeOps_le {N : ℕ} {I : Fin N → ℕ} (hI : ∀ j : Fin N, 0 < I j) (J R : ℕ) :
    distortionComputeOps I J R ≤
      4 * (J * R ^ 2 + R ^ 3 + ∑ j : Fin N, I j * R ^ 2) := by
  have hN : N * R ^ 2 ≤ ∑ j : Fin N, I j * R ^ 2 := by
    calc N * R ^ 2 = ∑ _j : Fin N, 1 * R ^ 2 := by simp
      _ ≤ ∑ j : Fin N, I j * R ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hI j)
  have hsum2 : (∑ j : Fin N, 2 * I j * R ^ 2) = 2 * ∑ j : Fin N, I j * R ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [distortionComputeOps_def, hsum2, Nat.mul_assoc 4 J (R ^ 2)]
  omega

/-- Asymptotic complexity bound for Appendix A.9 Eq. (2025):
`distortionComputeOps I J R = O(J * R^2 + R^3 + ∑ j, I j * R^2)` over all positive row counts. -/
theorem distortionComputeOps_isBigO {N : ℕ} :
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦ (distortionComputeOps p.1 p.2.1 p.2.2 : ℝ))
      =O[𝓟 {p : (Fin N → ℕ) × ℕ × ℕ | ∀ j : Fin N, 0 < p.1 j}]
    (fun p : (Fin N → ℕ) × ℕ × ℕ ↦
      (p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3 +
        ∑ j : Fin N, (p.1 j : ℝ) * (p.2.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_principal]
  refine ⟨4, fun p hp ↦ ?_⟩
  have hle : (distortionComputeOps p.1 p.2.1 p.2.2 : ℝ) ≤
      4 * ((p.2.1 : ℝ) * (p.2.2 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 3 +
        ∑ j : Fin N, (p.1 j : ℝ) * (p.2.2 : ℝ) ^ 2) := by
    exact_mod_cast distortionComputeOps_le hp p.2.1 p.2.2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

/-! ### 3. Concrete rank-2 SVD and distortion witness -/

private lemma forall_pi_fin_two_dist (P : (∀ _k : Fin 2, Fin 2) → Prop)
    (h00 : P ![0, 0]) (h01 : P ![0, 1]) (h10 : P ![1, 0]) (h11 : P ![1, 1]) :
    ∀ i : ∀ _k : Fin 2, Fin 2, P i := by
  intro i
  have huniv : (Finset.univ : Finset (∀ _k : Fin 2, Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  have hmem : i ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset _) :=
    huniv ▸ Finset.mem_univ i
  rcases Finset.mem_insert.mp hmem with rfl | hmem
  · exact h00
  · rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact h01
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact h10
      · rw [Finset.mem_singleton.mp hmem]; exact h11

private lemma sum_pi_fin_two_dist (f : (∀ _k : Fin 2, Fin 2) → ℝ) :
    (∑ i : ∀ _k : Fin 2, Fin 2, f i) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have huniv : (Finset.univ : Finset (∀ _k : Fin 2, Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [huniv]; simp [add_assoc]

private lemma witnessOrth2_mem_unitary_dist :
    (let s : ℝ := (Real.sqrt 2)⁻¹
    Matrix.of ![![s, s], ![s, -s]]) ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  dsimp only
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs] <;> norm_num

/-- Non-degenerate rank-2 SVD and sketch distortion witness: for `A = krpFin U` with reduced SVD
`A = Q * Σ * Vᵀ` and two-row sampling sketch `S`, `S * Q` has singular values `5` and `3`, spectral
condition number `κ(S * Q) = 5 / 3`, and sketch distortion
`D(S, Q) = D(S, A * V * Σ⁻¹) = 2 / 3`. -/
theorem sketchDistortion_rank_two_witness :
    let U : ∀ _k : Fin 2, Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 2], ![2, -1]], Matrix.of ![![1, 4], ![2, -2]]]
    let A := krpFin U
    let Q : Matrix (∀ _k : Fin 2, Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i 0 = 0 then (if i 1 = 0 then if j = 0 then 4 / 5 else 1 / 5
          else if j = 0 then -2 / 5 else 2 / 5)
        else (if i 1 = 0 then if j = 0 then -2 / 5 else 2 / 5
          else if j = 0 then 1 / 5 else 4 / 5)
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 5]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let S : Matrix (Fin 2) (∀ _k : Fin 2, Fin 2) ℝ :=
      Matrix.of fun j i ↦
        if (j = 0 ∧ i 0 = 0 ∧ i 1 = 0) ∨ (j = 1 ∧ i 0 = 1 ∧ i 1 = 1) then 5 else 0
    S * Q = S * A * V * Sigma⁻¹ ∧
      ‖S * Q‖ = 5 ∧
      (S * Q).minPosSingularValue = 3 ∧
      condNumber (S * Q) = 5 / 3 ∧
      sketchDistortion S Q = 2 / 3 ∧
      sketchDistortion S (A * V * Sigma⁻¹) = 2 / 3 := by
  intro U A Q Sigma V S
  have hQ00 : Q ![0, 0] = ![4 / 5, 1 / 5] := by ext j; fin_cases j <;> simp [Q]
  have hQ01 : Q ![0, 1] = ![-2 / 5, 2 / 5] := by ext j; fin_cases j <;> simp [Q]
  have hQ10 : Q ![1, 0] = ![-2 / 5, 2 / 5] := by ext j; fin_cases j <;> simp [Q]
  have hQ11 : Q ![1, 1] = ![1 / 5, 4 / 5] := by ext j; fin_cases j <;> simp [Q]
  have hSVD : A = Q * Sigma * Vᵀ := by
    ext i j; revert i
    refine forall_pi_fin_two_dist _ ?_ ?_ ?_ ?_ <;>
      (fin_cases j <;>
        simp [A, krpFin_apply, U, Sigma, V, hQ00, hQ01, hQ10, hQ11, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.prod_univ_two] <;> norm_num)
  have hSigma_unit : IsUnit Sigma := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit (Matrix.diagonal (![10, 5] : Fin 2 → ℝ)).det
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hV_orth : Vᵀ * V = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hSQ, _, hdist⟩ := krpFin_sketchDistortion_eq_of_svd S U hSigma_unit hV_orth hSVD
  have hSQ_mat : S * Q = Matrix.of ![![4, 1], ![1, 4]] := by
    ext a b; rw [Matrix.mul_apply, sum_pi_fin_two_dist]; simp only [hQ00, hQ01, hQ10, hQ11]
    fin_cases a <;> fin_cases b <;> simp [S] <;> norm_num
  let s : ℝ := (Real.sqrt 2)⁻¹
  let Uu : Matrix.unitaryGroup (Fin 2) ℝ :=
    ⟨Matrix.of ![![s, s], ![s, -s]], witnessOrth2_mem_unitary_dist⟩
  have hSQ_svd :
      S * Q = (Uu : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal (![5, 3] : Fin 2 → ℝ) *
        (Uu : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hs1 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    change S * Q =
      Matrix.of ![![s, s], ![s, -s]] * Matrix.diagonal (![5, 3] : Fin 2 → ℝ) *
        Matrix.of ![![s, s], ![s, -s]]
    dsimp only [s]; rw [hSQ_mat]; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;> ring_nf <;>
      rw [hs1] <;> norm_num
  have hdiag_nn : ∀ i : Fin 2, 0 ≤ (![5, 3] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> norm_num
  have hdiag_anti : Antitone (![5, 3] : Fin 2 → ℝ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
  have hsing (i : Fin 2) : (S * Q).toEuclideanLin.singularValues i = (![5, 3] : Fin 2 → ℝ) i :=
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (S * Q) ![5, 3] hdiag_nn hdiag_anti Uu Uu hSQ_svd i
  have hnorm : ‖S * Q‖ = 5 := by
    rw [Matrix.l2_opNorm_eq_singularValues_zero, ← Fin.val_zero (n := 2), hsing 0]; norm_num
  have hinj : Function.Injective (S * Q).toEuclideanLin := by
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, finrank_euclideanSpace,
      Fintype.card_fin]
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, (j : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    rw [hsing j]; fin_cases j <;> norm_num
  have hmin : (S * Q).minPosSingularValue = 3 := by
    rw [Matrix.minPosSingularValue_eq_minSingularValue_of_injective hinj,
      Matrix.minSingularValue_def, Fintype.card_fin,
      show (2 - 1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, hsing 1]
    norm_num
  have hcond : condNumber (S * Q) = 5 / 3 := by rw [condNumber_def, hnorm, hmin]
  have hd : sketchDistortion S Q = 2 / 3 := by
    rw [sketchDistortion_eq_condNumber_sub_one, hcond]; norm_num
  exact ⟨hSQ, hnorm, hmin, hcond, hd, hdist.symm.trans hd⟩

end Papers.arxiv_2301_12584
