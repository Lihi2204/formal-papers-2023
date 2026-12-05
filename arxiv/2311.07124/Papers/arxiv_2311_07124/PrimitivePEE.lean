module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, Changxi Li, "Design of
   zero-determinant strategies and its application to networked repeated games",
   arXiv:2311.07124, https://arxiv.org/abs/2311.07124v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_07124/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Perron–Frobenius Spectral Limits and Adjugate Theory of Primitive PEEs

This module formalizes under standard Lean axioms the spectral, asymptotic, rank, and adjugate
properties of column-stochastic profile evolutionary equations (PEEs) $x(t + 1) = L x(t)$ on a
nonempty finite profile space $\mathrm{Fin}\,\kappa$, together with general corank-one Laplacian
and row-replacement determinant identities reusable beyond the primitive regime:

1. **PEE Markov dynamics and transpose duality**: `peeTrajectory`, probability preservation along
   $x(t) = L^t x_0$, and transpose invariance of `Matrix.IsPrimitive` and complex spectra.
2. **Perron–Frobenius spectrum and rank-one power limit**: $\rho(L) = 1$, $|\mu| \le 1$, unique
   unit-modulus eigenvalue $\mu = 1$, unique strictly positive stationary distribution
   `primitiveStationaryVec`, and $\lim_{t \to \infty} L^t = P = u v^T > 0$.
3. **Shifted transition matrix $M = L - I_\kappa$ and rank-one limit kernel**: `peeLaplacian`,
   $\mathbf{1}^T M = 0$, and general proofs under $L^t \to \mu \mathbf{1}^T$ (`IsProbDist μ`, no
   primitivity required) that $L \mu = \mu$, $\ker M = \mathrm{span}_{\mathbb{R}}\{\mu\}$, and
   $\mathrm{rank}(L - I_\kappa) = \kappa - 1$.
4. **General corank-one adjugate and row-replacement determinants**: Laplace row-update formula
   $\det(M.\mathrm{updateRow}\,j\,w) = w \cdot \mathrm{Col}_j(M^*)$, nonsingularity of
   $M.\mathrm{updateRow}\,j\,u$, $\mathrm{Col}_j(M^*) \ne 0$, $\mathrm{rank}(M^*) = 1$,
   $\mathrm{Col}_j(M^*) = \mu_j u$ ($\mu_j \ne 0$), and $\det(M.\mathrm{updateRow}\,j\,w) =
   \mu_j (w \cdot u)$ under $\mathbf{1}^T M = 0$ and $\mathrm{rank}(M) = \kappa - 1$.
5. **Ergodic trajectory convergence and concrete witnesses**: $\lim_{t \to \infty} L^t x_0 =
   u / \|u\|_1$, equivalence with $L^t \to \mu \mathbf{1}^T$, and `Fin 2` witnesses.

## Main declarations

* `Papers.arxiv_2311_07124.peeTrajectory`: discrete-time profile trajectory $t \mapsto L^t x_0$.
* `Papers.arxiv_2311_07124.perronRoot_eq_one_of_colStochastic`,
  `Papers.arxiv_2311_07124.existsUnique_mem_spectrum_norm_eq_one_of_isPrimitive_colStochastic`,
  `Papers.arxiv_2311_07124.perron_frobenius_spectrum_of_isPrimitive_colStochastic`.
* `Papers.arxiv_2311_07124.existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic`,
  `Papers.arxiv_2311_07124.primitiveStationaryVec`,
  `Papers.arxiv_2311_07124.tendsto_pow_primitiveStationaryVec`,
  `Papers.arxiv_2311_07124.exists_pos_rankOne_pow_limit_of_isPrimitive_colStochastic`.
* `Papers.arxiv_2311_07124.peeLaplacian`,
  `Papers.arxiv_2311_07124.peeLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2311_07124.rank_peeLaplacian_of_tendsto_pow`,
  `Papers.arxiv_2311_07124.rank_peeLaplacian_of_isPrimitive`.
* `Papers.arxiv_2311_07124.rank_adjugate_peeLaplacian`,
  `Papers.arxiv_2311_07124.col_adjugate_peeLaplacian_ne_zero`,
  `Papers.arxiv_2311_07124.exists_ne_zero_col_adjugate_eq_smul`,
  `Papers.arxiv_2311_07124.det_updateRow_peeLaplacian`,
  `Papers.arxiv_2311_07124.det_updateRow_peeLaplacian_eq_zero_iff`.
* `Papers.arxiv_2311_07124.tendsto_pow_mulVec_inv_norm_L1_smul`,
  `Papers.arxiv_2311_07124.tendsto_pow_mulVec_inv_sum_smul`,
  `Papers.arxiv_2311_07124.forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.07124v1`), Section 2.3 and
Appendix items 1–3:
* Equation `(\ref{2.2.7})`: `peeTrajectory`, `peeTrajectory_zero`, `peeTrajectory_succ`,
  `peeTrajectory_eq_pow_mulVec`, `isProbDist_peeTrajectory`.
* Proposition `\label{p2.3.1}`(i): `perronRoot_eq_one_of_colStochastic`,
  `one_mem_spectrum_of_colStochastic`, `norm_le_one_of_mem_spectrum_of_colStochastic`,
  `norm_lt_one_of_mem_spectrum_of_isPrimitive_colStochastic`,
  `existsUnique_mem_spectrum_norm_eq_one_of_isPrimitive_colStochastic`,
  `perron_frobenius_spectrum_of_isPrimitive_colStochastic`.
* Proposition `\label{p2.3.1}`(ii), Equations `\label{2.3.1}` & `\label{2.3.3}`, and Remark
  `\label{r2.3.2}`(iii)(b): `existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic`,
  `stationaryDist_pos_of_isPrimitive_colStochastic`, `primitiveStationaryVec`,
  `isProbDist_primitiveStationaryVec`, `primitiveStationaryVec_pos`,
  `mulVec_primitiveStationaryVec`, `eq_primitiveStationaryVec_of_isProbDist`,
  `tendsto_pow_primitiveStationaryVec`, `exists_pos_rankOne_pow_limit_of_isPrimitive_colStochastic`.
* Remark `\label{r2.3.2}`(iii)(a) & Equation `\label{2.3.2}`: `peeLaplacian`,
  `one_vecMul_peeLaplacian_eq_zero`, `mulVec_eq_of_tendsto_pow_vecMulVec_one`,
  `peeLaplacian_mulVec_eq_zero_iff`, `ker_mulVecLin_peeLaplacian_eq_span`,
  `rank_peeLaplacian_of_tendsto_pow`, `rank_peeLaplacian_of_isPrimitive`.
* Proposition `\label{p2.3.3}`, Equation `\label{2.3.4}`, and Appendix item 1:
  `det_updateRow_eq_dotProduct_adjugate_col`, `rank_adjugate_peeLaplacian`,
  `col_adjugate_peeLaplacian_ne_zero`, `rank_adjugate_peeLaplacian_of_isPrimitive`,
  `col_adjugate_peeLaplacian_ne_zero_of_isPrimitive`,
  `adjugate_peeLaplacian_rank_one_and_col_ne_zero_of_isPrimitive`.
* Proposition `\label{p2.3.4}`, Equation `\label{2.3.5}`, and Appendix item 2:
  `inv_sum_smul_eq_primitiveStationaryVec`, `inv_norm_L1_smul_eq_primitiveStationaryVec`,
  `tendsto_pow_mulVec_primitiveStationaryVec`, `tendsto_pow_mulVec_inv_sum_smul`,
  `tendsto_pow_mulVec_inv_norm_L1_smul`, `forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow`.
* Proposition `\label{p2.3.5}`, Equations `\label{2.3.6}` & `\label{2.3.7}`, and Appendix item 3:
  `exists_ne_zero_col_adjugate_eq_smul`, `det_updateRow_peeLaplacian`,
  `det_updateRow_peeLaplacian_eq_zero_iff`, `col_adjugate_peeLaplacian_mem_span_of_isPrimitive`,
  `exists_col_adjugate_peeLaplacian_eq_smul_of_isPrimitive`,
  `exists_ne_zero_col_adjugate_peeLaplacian_eq_smul_of_isPrimitive`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2311_07124

/-! ### 1. PEE Markov dynamics and transpose duality -/

section DynamicsAndTranspose

/-- Discrete-time trajectory $x(t) = L^t x_0$ of the profile evolutionary equation
$x(t + 1) = L x(t)$ from initial profile vector $x_0 : \mathrm{Fin}\,\kappa \to \mathbb{R}$. -/
noncomputable def peeTrajectory {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) (x₀ : Fin κ → ℝ)
    (t : ℕ) : Fin κ → ℝ := (L ^ t) *ᵥ x₀
/-- Unfolding formula for `peeTrajectory`. -/
theorem peeTrajectory_def {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) (x₀ : Fin κ → ℝ) (t : ℕ) :
    peeTrajectory L x₀ t = (L ^ t) *ᵥ x₀ := rfl
/-- At time $t = 0$, `peeTrajectory L x₀ 0` equals the initial vector $x_0$. -/
@[simp, grind =] theorem peeTrajectory_zero {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ)
    (x₀ : Fin κ → ℝ) : peeTrajectory L x₀ 0 = x₀ := by simp [peeTrajectory]
/-- One-step recursion $x(t + 1) = L x(t)$ for `peeTrajectory`. -/
@[simp, grind =] theorem peeTrajectory_succ {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ)
    (x₀ : Fin κ → ℝ) (t : ℕ) : peeTrajectory L x₀ (t + 1) = L *ᵥ peeTrajectory L x₀ t := by
  rw [peeTrajectory_def, peeTrajectory_def, pow_succ', Matrix.mulVec_mulVec]
/-- Closed-form matrix-power representation $x(t) = L^t x_0$. -/
theorem peeTrajectory_eq_pow_mulVec {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) (x₀ : Fin κ → ℝ)
    (t : ℕ) : peeTrajectory L x₀ t = (L ^ t) *ᵥ x₀ := rfl

/-- Right-multiplying a column-stochastic matrix by a probability distribution yields a probability
distribution. -/
theorem isProbDist_mulVec_of_mem_colStochastic {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ}
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) {x : Fin κ → ℝ}
    (hx : ProbabilityTheory.IsProbDist x) : ProbabilityTheory.IsProbDist (L *ᵥ x) :=
  ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hL hx.nonneg,
    by rw [Matrix.sum_mulVec_of_mem_colStochastic hL, hx.sum_eq_one]⟩
/-- Every iterate $x(t) = L^t x_0$ of a column-stochastic matrix starting from a probability
distribution remains a probability distribution. -/
theorem isProbDist_peeTrajectory {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ}
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) {x₀ : Fin κ → ℝ}
    (hx₀ : ProbabilityTheory.IsProbDist x₀) (t : ℕ) :
    ProbabilityTheory.IsProbDist (peeTrajectory L x₀ t) :=
  isProbDist_mulVec_of_mem_colStochastic (Submonoid.pow_mem _ hL t) hx₀

private lemma vecMul_transpose_eq_mulVec {κ : ℕ} (A : Matrix (Fin κ) (Fin κ) ℝ) (x : Fin κ → ℝ) :
    x ᵥ* Aᵀ = A *ᵥ x := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
private lemma isPrimitive_transpose {κ : ℕ} {A : Matrix (Fin κ) (Fin κ) ℝ}
    (hA : A.IsPrimitive) : Aᵀ.IsPrimitive := by
  obtain ⟨hnn, k, hk, hpos⟩ := hA
  refine ⟨fun i j ↦ hnn j i, k, hk, fun i j ↦ ?_⟩
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]; exact hpos j i
/-- Primitivity of a real square matrix on $\mathrm{Fin}\,\kappa$ is invariant under matrix
transposition. -/
@[simp, grind =] theorem isPrimitive_transpose_iff {κ : ℕ} {A : Matrix (Fin κ) (Fin κ) ℝ} :
    Aᵀ.IsPrimitive ↔ A.IsPrimitive :=
  ⟨fun h ↦ A.transpose_transpose ▸ isPrimitive_transpose h, isPrimitive_transpose⟩

private lemma spectrum_transpose_eq {κ : ℕ} {K : Type*} [Field K] (B : Matrix (Fin κ) (Fin κ) K) :
    spectrum K Bᵀ = spectrum K B := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  have hT : (μ • (1 : Matrix (Fin κ) (Fin κ) K) - Bᵀ) =
      (μ • (1 : Matrix (Fin κ) (Fin κ) K) - B)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  rw [hT, Matrix.det_transpose]
private lemma map_ofReal_transpose {κ : ℕ} (A : Matrix (Fin κ) (Fin κ) ℝ) :
    (Aᵀ.map (↑) : Matrix (Fin κ) (Fin κ) ℂ) = (A.map (↑) : Matrix (Fin κ) (Fin κ) ℂ)ᵀ := rfl

end DynamicsAndTranspose

/-! ### 2. Perron–Frobenius spectral radius and rank-one power limit -/

section PerronFrobenius

variable {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}

/-- Every column-stochastic matrix on a nonempty $\mathrm{Fin}\,\kappa$ has Perron root $1$. -/
theorem perronRoot_eq_one_of_colStochastic (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) :
    Matrix.perronRoot L = 1 := by
  have hLT : Lᵀ ∈ Matrix.rowStochastic ℝ (Fin κ) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL
  have hrad : spectralRadius ℂ (L.map Complex.ofReal) =
      spectralRadius ℂ (Lᵀ.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    simp only [map_ofReal_transpose, spectrum_transpose_eq]
  rw [Matrix.perronRoot_def, hrad, ← Matrix.perronRoot_def]
  exact Matrix.perronRoot_eq_one_of_mem_rowStochastic hLT

/-- For any column-stochastic matrix $L$ on a nonempty $\mathrm{Fin}\,\kappa$, $1 \in \mathbb{C}$
lies in the complex spectrum of $L$. -/
theorem one_mem_spectrum_of_colStochastic (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) :
    (1 : ℂ) ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ) := by
  rw [← spectrum_transpose_eq, ← map_ofReal_transpose,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨1, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  have hLT : Lᵀ *ᵥ (1 : Fin κ → ℝ) = 1 := Matrix.one_vecMul_of_mem_rowStochastic
    (Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL)
  ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hLT i)

omit [NeZero κ] in
/-- Every complex eigenvalue $\mu$ of a column-stochastic matrix $L$ satisfies $\|\mu\| \le 1$. -/
theorem norm_le_one_of_mem_spectrum_of_colStochastic (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ)) : ‖μ‖ ≤ 1 := by
  rw [← spectrum_transpose_eq, ← map_ofReal_transpose,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨z, hz, hLTz⟩ := hμ
  have hLT : Lᵀ ∈ Matrix.rowStochastic ℝ (Fin κ) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL
  exact Matrix.norm_le_of_mulVec_le_smul (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hLT)
    (v := 1) (fun _ ↦ zero_lt_one)
    (by rw [one_smul, Matrix.one_vecMul_of_mem_rowStochastic hLT]) hz hLTz

omit [NeZero κ] in
/-- Any stationary probability distribution of a primitive matrix has strictly positive
coordinates. -/
theorem stationaryDist_pos_of_isPrimitive_colStochastic (hprim : L.IsPrimitive) {u : Fin κ → ℝ}
    (hu : ProbabilityTheory.IsProbDist u) (hLu : L *ᵥ u = u) (i : Fin κ) : 0 < u i :=
  hprim.isIrreducible.pos_of_mulVec_eq_smul hu.nonneg
    (fun h0 ↦ ProbabilityTheory.not_isProbDist_zero (h0 ▸ hu)) (by rw [one_smul, hLu]) i

/-- Every primitive column-stochastic matrix $L$ on a nonempty $\mathrm{Fin}\,\kappa$ admits a
unique stationary probability distribution $u$ satisfying $L u = u$. -/
theorem existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    ∃! u : Fin κ → ℝ, ProbabilityTheory.IsProbDist u ∧ L *ᵥ u = u := by
  have hLT : Lᵀ ∈ Matrix.rowStochastic ℝ (Fin κ) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπLT⟩, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hLT
      (isPrimitive_transpose hprim).isIrreducible
  rw [vecMul_transpose_eq_mulVec] at hπLT
  refine ⟨π, ⟨⟨fun i ↦ (hπ_pos i).le, hπ_sum⟩, hπLT⟩, fun u' ⟨hu', hLu'⟩ ↦
    huniq u' ⟨stationaryDist_pos_of_isPrimitive_colStochastic hprim hu' hLu', hu'.2, ?_⟩⟩
  rwa [vecMul_transpose_eq_mulVec]

/-- The unique stationary probability distribution of a primitive column-stochastic matrix $L$. -/
noncomputable def primitiveStationaryVec (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) : Fin κ → ℝ :=
  (existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic hL hprim).exists.choose
/-- Unfolding formula for `primitiveStationaryVec`. -/
theorem primitiveStationaryVec_def (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    primitiveStationaryVec L hL hprim =
      (existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic hL hprim).exists.choose := rfl
/-- `primitiveStationaryVec L hL hprim` is a probability distribution. -/
theorem isProbDist_primitiveStationaryVec (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    ProbabilityTheory.IsProbDist (primitiveStationaryVec L hL hprim) :=
  (existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic hL hprim).exists.choose_spec.1
/-- `primitiveStationaryVec L hL hprim` is right-invariant under $L$. -/
@[simp, grind =] theorem mulVec_primitiveStationaryVec (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    L *ᵥ primitiveStationaryVec L hL hprim = primitiveStationaryVec L hL hprim :=
  (existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic hL hprim).exists.choose_spec.2
/-- Every coordinate of `primitiveStationaryVec L hL hprim` is strictly positive. -/
theorem primitiveStationaryVec_pos (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) (i : Fin κ) :
    0 < primitiveStationaryVec L hL hprim i :=
  stationaryDist_pos_of_isPrimitive_colStochastic hprim
    (isProbDist_primitiveStationaryVec L hL hprim) (mulVec_primitiveStationaryVec L hL hprim) i
/-- Every coordinate of `primitiveStationaryVec L hL hprim` is nonnegative. -/
theorem primitiveStationaryVec_nonneg (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) (i : Fin κ) :
    0 ≤ primitiveStationaryVec L hL hprim i :=
  (isProbDist_primitiveStationaryVec L hL hprim).nonneg i
/-- The coordinates of `primitiveStationaryVec L hL hprim` sum to $1$. -/
@[simp, grind =] theorem sum_primitiveStationaryVec (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    ∑ i : Fin κ, primitiveStationaryVec L hL hprim i = 1 :=
  (isProbDist_primitiveStationaryVec L hL hprim).sum_eq_one
/-- `primitiveStationaryVec L hL hprim` is nonzero. -/
theorem primitiveStationaryVec_ne_zero (L : Matrix (Fin κ) (Fin κ) ℝ)
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    primitiveStationaryVec L hL hprim ≠ 0 :=
  fun h0 ↦ (primitiveStationaryVec_pos L hL hprim 0).ne' (congrFun h0 0)
/-- Any probability distribution fixed by $L$ equals `primitiveStationaryVec L hL hprim`. -/
theorem eq_primitiveStationaryVec_of_isProbDist (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {u : Fin κ → ℝ} (hu : ProbabilityTheory.IsProbDist u)
    (hLu : L *ᵥ u = u) : u = primitiveStationaryVec L hL hprim :=
  (existsUnique_pos_stationaryDist_of_isPrimitive_colStochastic hL hprim).unique ⟨hu, hLu⟩
    ⟨isProbDist_primitiveStationaryVec L hL hprim, mulVec_primitiveStationaryVec L hL hprim⟩

/-- Every complex eigenvalue $\mu \ne 1$ of a primitive column-stochastic matrix $L$ on a nonempty
$\mathrm{Fin}\,\kappa$ has modulus strictly less than $1$. -/
theorem norm_lt_one_of_mem_spectrum_of_isPrimitive_colStochastic
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ)) (hμ1 : μ ≠ 1) : ‖μ‖ < 1 :=
  hprim.norm_lt_of_mem_spectrum (primitiveStationaryVec_pos L hL hprim)
    (by rw [one_smul, mulVec_primitiveStationaryVec]) hμ (by simpa using hμ1)

/-- For a primitive column-stochastic matrix $L$ on a nonempty $\mathrm{Fin}\,\kappa$, $\mu = 1$ is
the unique complex eigenvalue of modulus $1$. -/
theorem existsUnique_mem_spectrum_norm_eq_one_of_isPrimitive_colStochastic
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    ∃! μ : ℂ, μ ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ) ∧ ‖μ‖ = 1 := by
  refine ⟨1, ⟨one_mem_spectrum_of_colStochastic hL, norm_one⟩, fun μ ⟨hμ, hnorm⟩ ↦ ?_⟩
  by_contra hne
  exact (norm_lt_one_of_mem_spectrum_of_isPrimitive_colStochastic hL hprim hμ hne).ne hnorm

/-- Bundled Perron–Frobenius spectral theorem for a primitive column-stochastic matrix $L$:
$\mathrm{perronRoot}\,L = 1$, every complex eigenvalue satisfies $\|\mu\| \le 1$, and $\mu = 1$ is
the unique complex eigenvalue on the unit circle. -/
theorem perron_frobenius_spectrum_of_isPrimitive_colStochastic
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    Matrix.perronRoot L = 1 ∧
      (∀ μ ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ), ‖μ‖ ≤ 1) ∧
      ∃! μ : ℂ, μ ∈ spectrum ℂ (L.map (↑) : Matrix (Fin κ) (Fin κ) ℂ) ∧ ‖μ‖ = 1 :=
  ⟨perronRoot_eq_one_of_colStochastic hL,
    fun _ hμ ↦ norm_le_one_of_mem_spectrum_of_colStochastic hL hμ,
    existsUnique_mem_spectrum_norm_eq_one_of_isPrimitive_colStochastic hL hprim⟩

/-- Powers $L^t$ of a primitive column-stochastic matrix $L$ converge as $t \to \infty$ to the
rank-one matrix `Matrix.vecMulVec (primitiveStationaryVec L hL hprim) 1`. -/
theorem tendsto_pow_primitiveStationaryVec (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) :
    Tendsto (fun t : ℕ ↦ L ^ t) atTop
      (𝓝 (Matrix.vecMulVec (primitiveStationaryVec L hL hprim) 1)) := by
  have hLT : Lᵀ ∈ Matrix.rowStochastic ℝ (Fin κ) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL
  obtain ⟨hirrT, hperT⟩ :=
    Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp (isPrimitive_transpose hprim)
  have hfix : primitiveStationaryVec L hL hprim ᵥ* Lᵀ = primitiveStationaryVec L hL hprim := by
    rw [vecMul_transpose_eq_mulVec, mulVec_primitiveStationaryVec]
  have hlimT := Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one hLT hirrT
    hperT (primitiveStationaryVec_pos L hL hprim) (sum_primitiveStationaryVec L hL hprim) hfix
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [← Matrix.transpose_pow, Matrix.transpose_apply, Matrix.vecMulVec_apply, one_mul,
    Pi.one_apply, mul_one] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlimT j)) i

/-- Bundled Perron–Frobenius power-limit theorem for a primitive column-stochastic matrix $L$:
there exist a strictly positive limit matrix $P = u v^T$ and strictly positive right and left
$1$-eigenvectors $u, v > 0$ such that $\lim_{t \to \infty} L^t = P$. -/
theorem exists_pos_rankOne_pow_limit_of_isPrimitive_colStochastic
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    ∃ P : Matrix (Fin κ) (Fin κ) ℝ, ∃ u v : Fin κ → ℝ,
      (∀ i j, 0 < P i j) ∧ P = Matrix.vecMulVec u v ∧ L *ᵥ u = u ∧ (∀ i, 0 < u i) ∧
        Lᵀ *ᵥ v = v ∧ (∀ i, 0 < v i) ∧ Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 P) := by
  let u := primitiveStationaryVec L hL hprim
  have hLT : Lᵀ ∈ Matrix.rowStochastic ℝ (Fin κ) :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hL
  refine ⟨Matrix.vecMulVec u 1, u, 1, ?_, rfl, mulVec_primitiveStationaryVec L hL hprim,
    primitiveStationaryVec_pos L hL hprim, Matrix.one_vecMul_of_mem_rowStochastic hLT,
    fun _ ↦ zero_lt_one, tendsto_pow_primitiveStationaryVec hL hprim⟩
  intro i j; simp [Matrix.vecMulVec_apply, u, primitiveStationaryVec_pos L hL hprim i]

end PerronFrobenius

/-! ### 3. Shifted transition matrix `peeLaplacian` and general rank-one limit kernel theory -/

section PeeLaplacianAndRank

/-- Shifted transition matrix $M = L - I_\kappa$ associated with a profile transition matrix $L$. -/
noncomputable def peeLaplacian {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) :
    Matrix (Fin κ) (Fin κ) ℝ := L - 1
/-- Unfolding formula for `peeLaplacian`. -/
theorem peeLaplacian_def {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) : peeLaplacian L = L - 1 := rfl
/-- Entrywise evaluation of `peeLaplacian L`. -/
@[simp, grind =] theorem peeLaplacian_apply {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ)
    (i j : Fin κ) : peeLaplacian L i j = L i j - (1 : Matrix (Fin κ) (Fin κ) ℝ) i j := rfl
/-- Column-vector action of `peeLaplacian L`: $(L - I_\kappa) x = L x - x$. -/
theorem peeLaplacian_mulVec {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) (x : Fin κ → ℝ) :
    peeLaplacian L *ᵥ x = L *ᵥ x - x := by
  rw [peeLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec]
/-- Right-kernel characterization $(L - I_\kappa) x = 0 \iff L x = x$. -/
theorem peeLaplacian_mulVec_eq_zero_iff_mulVec_eq {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ)
    (x : Fin κ → ℝ) : peeLaplacian L *ᵥ x = 0 ↔ L *ᵥ x = x := by
  rw [peeLaplacian_mulVec, sub_eq_zero]
/-- Row-vector action of `peeLaplacian L`: $x^T (L - I_\kappa) = x^T L - x^T$. -/
theorem vecMul_peeLaplacian {κ : ℕ} (L : Matrix (Fin κ) (Fin κ) ℝ) (x : Fin κ → ℝ) :
    x ᵥ* peeLaplacian L = x ᵥ* L - x := by
  rw [peeLaplacian_def, Matrix.vecMul_sub, Matrix.vecMul_one]
/-- For every column-stochastic matrix $L$, $\mathbf{1}^T (L - I_\kappa) = 0$. -/
theorem one_vecMul_peeLaplacian_eq_zero {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ}
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) : (1 : Fin κ → ℝ) ᵥ* peeLaplacian L = 0 := by
  rw [vecMul_peeLaplacian, Matrix.one_vecMul_of_mem_colStochastic hL, sub_self]
/-- For every column-stochastic matrix $L$, the rows of `peeLaplacian L` sum to zero. -/
theorem sum_row_peeLaplacian_eq_zero {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ}
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) : ∑ i : Fin κ, peeLaplacian L i = 0 := by
  ext j
  have hj := congrFun (one_vecMul_peeLaplacian_eq_zero hL) j
  simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply] at hj
  change (∑ i : Fin κ, fun k ↦ peeLaplacian L i k) j = 0; rwa [Finset.sum_apply]

/-- If $L^t \to \mu \mathbf{1}^T$ on a nonempty $\mathrm{Fin}\,\kappa$, then $L \mu = \mu$ (without
requiring primitivity or stochasticity). -/
theorem mulVec_eq_of_tendsto_pow_vecMulVec_one {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}
    {μ : Fin κ → ℝ} (hlim : Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) :
    L *ᵥ μ = μ := by
  have hshift : Tendsto (fun t : ℕ ↦ L * L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1)) := by
    simpa only [Function.comp_def, ← pow_succ'] using hlim.comp (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun t : ℕ ↦ L * L ^ t) atTop (𝓝 (L * Matrix.vecMulVec μ 1)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto _).comp hlim
  have heq : L * Matrix.vecMulVec μ 1 = Matrix.vecMulVec μ 1 := tendsto_nhds_unique hmul hshift
  ext i
  simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] using
    congrFun (congrFun heq i) 0

private lemma pow_mulVec_eq_of_mulVec_eq {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ} {x : Fin κ → ℝ}
    (hx : L *ᵥ x = x) : ∀ t : ℕ, (L ^ t) *ᵥ x = x
  | 0 => by simp
  | t + 1 => by rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_eq_of_mulVec_eq hx t, hx]

/-- If $L^t \to \mu \mathbf{1}^T$ on a nonempty $\mathrm{Fin}\,\kappa$, then $(L - I_\kappa) x = 0$
if and only if $x \in \mathrm{span}_{\mathbb{R}}\{\mu\}$. -/
theorem peeLaplacian_mulVec_eq_zero_iff {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}
    {μ : Fin κ → ℝ} (hlim : Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1)))
    (x : Fin κ → ℝ) : peeLaplacian L *ᵥ x = 0 ↔ x ∈ Submodule.span ℝ {μ} := by
  rw [peeLaplacian_mulVec_eq_zero_iff_mulVec_eq, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨∑ j : Fin κ, x j, ?_⟩, ?_⟩
  · have hconst : Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x) atTop (𝓝 x) := by
      simpa only [pow_mulVec_eq_of_mulVec_eq hx] using tendsto_const_nhds
    have hlimx : Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x) atTop (𝓝 (Matrix.vecMulVec μ 1 *ᵥ x)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hlim
    have heq : Matrix.vecMulVec μ 1 *ᵥ x = x := tendsto_nhds_unique hlimx hconst
    have hsum : (∑ j : Fin κ, x j) • μ = Matrix.vecMulVec μ 1 *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm]
    exact hsum.trans heq
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, mulVec_eq_of_tendsto_pow_vecMulVec_one hlim]

/-- Linear-map kernel reformulation: when $L^t \to \mu \mathbf{1}^T$,
$\ker (L - I_\kappa) = \mathrm{span}_{\mathbb{R}}\{\mu\}$. -/
theorem ker_mulVecLin_peeLaplacian_eq_span {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}
    {μ : Fin κ → ℝ} (hlim : Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) :
    LinearMap.ker (peeLaplacian L).mulVecLin = Submodule.span ℝ {μ} := by
  ext x; exact peeLaplacian_mulVec_eq_zero_iff hlim x

/-- **General rank-one power-limit rank theorem**: for *any* matrix $L$ on a nonempty
$\mathrm{Fin}\,\kappa$ whose powers converge to $\mu \mathbf{1}^T$ for some probability
distribution $\mu$ (no primitivity or stochasticity needed), $\mathrm{rank}(L - I_\kappa) =
\kappa - 1$. -/
theorem rank_peeLaplacian_of_tendsto_pow {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}
    (h : ∃ μ : Fin κ → ℝ, ProbabilityTheory.IsProbDist μ ∧
      Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1))) :
    (peeLaplacian L).rank = κ - 1 := by
  obtain ⟨μ, hμ, hlim⟩ := h
  have hμ0 : μ ≠ 0 := fun h0 ↦ ProbabilityTheory.not_isProbDist_zero (h0 ▸ hμ)
  have hker : Module.finrank ℝ (LinearMap.ker (peeLaplacian L).mulVecLin) = 1 := by
    rw [ker_mulVecLin_peeLaplacian_eq_span hlim, finrank_span_singleton hμ0]
  have hrn := LinearMap.finrank_range_add_finrank_ker (peeLaplacian L).mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change Module.finrank ℝ (LinearMap.range (peeLaplacian L).mulVecLin) = κ - 1; omega

/-- For any primitive column-stochastic matrix $L$ on a nonempty $\mathrm{Fin}\,\kappa$,
$\mathrm{rank}(L - I_\kappa) = \kappa - 1$. -/
theorem rank_peeLaplacian_of_isPrimitive {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    (peeLaplacian L).rank = κ - 1 :=
  rank_peeLaplacian_of_tendsto_pow ⟨primitiveStationaryVec L hL hprim,
    isProbDist_primitiveStationaryVec L hL hprim, tendsto_pow_primitiveStationaryVec hL hprim⟩

end PeeLaplacianAndRank

/-! ### 4. General corank-one adjugate and row-replacement determinant theory -/

section AdjugateAndRowReplacement

/-- **Laplace row-replacement identity**: for any square matrix $A$, row index $j$, and row vector
$w$, $\det(A.\mathrm{updateRow}\,j\,w)$ equals the dot product of $w$ with column $j$ of
$A.\mathrm{adjugate}$. -/
theorem det_updateRow_eq_dotProduct_adjugate_col {κ : ℕ} (A : Matrix (Fin κ) (Fin κ) ℝ)
    (j : Fin κ) (w : Fin κ → ℝ) :
    (A.updateRow j w).det = w ⬝ᵥ fun i ↦ A.adjugate i j := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp [Matrix.mulVec, dotProduct, mul_comm]

section GeneralMatrix

variable {κ : ℕ} [NeZero κ] {M : Matrix (Fin κ) (Fin κ) ℝ}

private lemma finrank_ker_eq_one_of_rank_eq_pred (hrank : M.rank = κ - 1) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 1 := by
  have hpos : 1 ≤ κ := NeZero.pos κ
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hr : Module.finrank ℝ (LinearMap.range M.mulVecLin) = κ - 1 := hrank; omega

private lemma ker_eq_span_of_rank_eq_pred (hrank : M.rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0)
    (hMu : M *ᵥ u = 0) : LinearMap.ker M.mulVecLin = Submodule.span ℝ {u} := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hMu
  · rw [finrank_span_singleton hu0, finrank_ker_eq_one_of_rank_eq_pred hrank]

/-- For any matrix $M$ on a nonempty $\mathrm{Fin}\,\kappa$ of rank $\kappa - 1$ and any nonzero
$u \in \ker M$, $M x = 0 \iff \exists c,\, x = c u$. -/
theorem mulVec_eq_zero_iff_exists_eq_smul (hrank : M.rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0)
    (hMu : M *ᵥ u = 0) (x : Fin κ → ℝ) : M *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • u := by
  have hker := ker_eq_span_of_rank_eq_pred hrank hu0 hMu
  have hmem : x ∈ LinearMap.ker M.mulVecLin ↔ x ∈ Submodule.span ℝ {u} := by rw [hker]
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton] at hmem
  exact hmem.trans ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

private lemma exists_ne_zero_mulVec_eq_zero_of_rank_eq_pred (hrank : M.rank = κ - 1) :
    ∃ u : Fin κ → ℝ, u ≠ 0 ∧ M *ᵥ u = 0 := by
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hbot ↦ by
    have hf := finrank_ker_eq_one_of_rank_eq_pred hrank
    rw [hbot, finrank_bot] at hf; exact zero_ne_one hf
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨u, hu0, hu_mem⟩

private lemma det_eq_zero_of_rank_eq_pred (hrank : M.rank = κ - 1) : M.det = 0 := by
  have hpos : 1 ≤ κ := NeZero.pos κ
  by_contra hdet
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin, hrank] at hfull; omega

private lemma mulVec_adjugate_col_eq_zero (hrank : M.rank = κ - 1) (j : Fin κ) :
    M *ᵥ (fun i ↦ M.adjugate i j) = 0 := by
  have hmul : M * M.adjugate = 0 := by
    rw [Matrix.mul_adjugate, det_eq_zero_of_rank_eq_pred hrank, zero_smul]
  ext k; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul k) j

omit [NeZero κ] in
private lemma det_ne_zero_of_ker_trivial {B : Matrix (Fin κ) (Fin κ) ℝ}
    (hker : ∀ x : Fin κ → ℝ, B *ᵥ x = 0 → x = 0) : B.det ≠ 0 := by
  intro hdet
  have hnu : ¬ IsUnit B := fun hu ↦ ((Matrix.isUnit_iff_isUnit_det B).mp hu).ne_zero hdet
  have hspec : (0 : ℝ) ∈ spectrum ℝ B := by
    rw [spectrum.mem_iff, map_zero, zero_sub]
    exact fun hu ↦ hnu (neg_neg B ▸ hu.neg)
  obtain ⟨x, hx0, hBx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hspec
  rw [zero_smul] at hBx; exact hx0 (hker x hBx)

/-- If $\mathbf{1}^T M = 0$ and $\mathrm{rank}(M) = \kappa - 1$, replacing any row $j$ of $M$ by
any nonzero right-kernel vector $u$ ($M u = 0$, $u \ne 0$) yields a nonsingular matrix. -/
theorem det_updateRow_ne_zero_of_one_vecMul_eq_zero (hones : (1 : Fin κ → ℝ) ᵥ* M = 0)
    (hrank : M.rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0) (hMu : M *ᵥ u = 0) (j : Fin κ) :
    (M.updateRow j u).det ≠ 0 := by
  refine det_ne_zero_of_ker_trivial fun x hx ↦ ?_
  have h_other : ∀ i : Fin κ, i ≠ j → (M *ᵥ x) i = 0 := fun i hij ↦ by
    simpa [Matrix.mulVec, Matrix.updateRow_ne hij] using congrFun hx i
  have hsum_zero : ∑ i : Fin κ, (M *ᵥ x) i = 0 := by
    have hd : (1 : Fin κ → ℝ) ⬝ᵥ (M *ᵥ x) = 0 := by
      rw [Matrix.dotProduct_mulVec, hones]; simp [dotProduct]
    simpa [dotProduct] using hd
  have h_at_j : (M *ᵥ x) j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (M *ᵥ x) i) (Finset.mem_univ j),
      Finset.sum_eq_zero fun i hi ↦ h_other i (Finset.ne_of_mem_erase hi), add_zero] at hsum_zero
    exact hsum_zero
  have hMx : M *ᵥ x = 0 := funext fun i ↦ if hij : i = j then hij ▸ h_at_j else h_other i hij
  obtain ⟨c, rfl⟩ := (mulVec_eq_zero_iff_exists_eq_smul hrank hu0 hMu x).mp hMx
  have hj := congrFun hx j
  simp only [Matrix.mulVec, Matrix.updateRow_self, dotProduct_smul, smul_eq_mul,
    Pi.zero_apply, mul_eq_zero] at hj
  have huu : u ⬝ᵥ u ≠ 0 := fun h0 ↦ hu0 <| funext fun k ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ mul_self_nonneg (u l)).mp h0 k (Finset.mem_univ k)
  rw [hj.resolve_right huu, zero_smul]

/-- **General nonvanishing adjugate columns**: for any $M$ on a nonempty $\mathrm{Fin}\,\kappa$
with $\mathbf{1}^T M = 0$ and $\mathrm{rank}(M) = \kappa - 1$, every column of $M.\mathrm{adjugate}$
is nonzero. -/
theorem col_adjugate_ne_zero_of_one_vecMul_eq_zero (hones : (1 : Fin κ → ℝ) ᵥ* M = 0)
    (hrank : M.rank = κ - 1) (j : Fin κ) : (fun i ↦ M.adjugate i j) ≠ 0 := by
  obtain ⟨u, hu0, hMu⟩ := exists_ne_zero_mulVec_eq_zero_of_rank_eq_pred hrank
  intro hcol0
  have hdet0 : (M.updateRow j u).det = 0 := by
    rw [det_updateRow_eq_dotProduct_adjugate_col, hcol0, dotProduct_zero]
  exact det_updateRow_ne_zero_of_one_vecMul_eq_zero hones hrank hu0 hMu j hdet0

/-- **General adjugate column proportionality**: if $\mathbf{1}^T M = 0$, $\mathrm{rank}(M) =
\kappa - 1$, and $u \ne 0$ satisfies $M u = 0$, then column $j$ of $M.\mathrm{adjugate}$ equals
$\mu_j u$ with $\mu_j \ne 0$. -/
theorem exists_ne_zero_col_adjugate_eq_smul_of_one_vecMul_eq_zero
    (hones : (1 : Fin κ → ℝ) ᵥ* M = 0) (hrank : M.rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0)
    (hMu : M *ᵥ u = 0) (j : Fin κ) :
    ∃ μ_j : ℝ, μ_j ≠ 0 ∧ (fun i ↦ M.adjugate i j) = μ_j • u := by
  obtain ⟨μ_j, hμ⟩ := (mulVec_eq_zero_iff_exists_eq_smul hrank hu0 hMu
    (fun i ↦ M.adjugate i j)).mp (mulVec_adjugate_col_eq_zero hrank j)
  refine ⟨μ_j, fun h0 ↦ ?_, hμ⟩
  apply col_adjugate_ne_zero_of_one_vecMul_eq_zero hones hrank j
  rw [hμ, h0, zero_smul]

/-- **General adjugate rank-one theorem**: for any $M$ on a nonempty $\mathrm{Fin}\,\kappa$ with
$\mathbf{1}^T M = 0$ and $\mathrm{rank}(M) = \kappa - 1$, $\mathrm{rank}(M.\mathrm{adjugate}) =
1$. -/
theorem rank_adjugate_eq_one_of_one_vecMul_eq_zero (hones : (1 : Fin κ → ℝ) ᵥ* M = 0)
    (hrank : M.rank = κ - 1) : M.adjugate.rank = 1 := by
  obtain ⟨u, hu0, hMu⟩ := exists_ne_zero_mulVec_eq_zero_of_rank_eq_pred hrank
  have hspan : Submodule.span ℝ (Set.range M.adjugate.col) = Submodule.span ℝ {u} := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨μ_j, -, hμ⟩ :=
        exists_ne_zero_col_adjugate_eq_smul_of_one_vecMul_eq_zero hones hrank hu0 hMu j
      exact Submodule.mem_span_singleton.mpr ⟨μ_j, hμ.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      obtain ⟨μ₀, hμ₀, hcol₀⟩ :=
        exists_ne_zero_col_adjugate_eq_smul_of_one_vecMul_eq_zero hones hrank hu0 hMu 0
      have hmem : M.adjugate.col 0 ∈ Submodule.span ℝ (Set.range M.adjugate.col) :=
        Submodule.subset_span ⟨0, rfl⟩
      have hu_eq : u = μ₀⁻¹ • M.adjugate.col 0 := by
        change u = μ₀⁻¹ • fun i ↦ M.adjugate i 0
        rw [hcol₀, smul_smul, inv_mul_cancel₀ hμ₀, one_smul]
      rw [hu_eq]; exact Submodule.smul_mem _ μ₀⁻¹ hmem
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_singleton hu0]

end GeneralMatrix

/-- If column $j$ of `peeLaplacian L`'s adjugate equals $\mu_j u$, then replacing row $j$ of
`peeLaplacian L` by any vector $w$ has determinant $\mu_j (w \cdot u)$. -/
theorem det_updateRow_peeLaplacian {κ : ℕ} {L : Matrix (Fin κ) (Fin κ) ℝ} {u : Fin κ → ℝ}
    {j : Fin κ} {μ_j : ℝ} (hcol : (fun i ↦ (peeLaplacian L).adjugate i j) = μ_j • u)
    (w : Fin κ → ℝ) : ((peeLaplacian L).updateRow j w).det = μ_j * (w ⬝ᵥ u) := by
  rw [det_updateRow_eq_dotProduct_adjugate_col, hcol, dotProduct_smul, smul_eq_mul]

section PeeAdjugate

variable {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}

/-- For any column-stochastic $L$ on a nonempty $\mathrm{Fin}\,\kappa$ with
$\mathrm{rank}(L - I_\kappa) = \kappa - 1$, $\mathrm{rank}((L - I_\kappa)^*) = 1$. -/
theorem rank_adjugate_peeLaplacian (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hrank : (peeLaplacian L).rank = κ - 1) : (peeLaplacian L).adjugate.rank = 1 :=
  rank_adjugate_eq_one_of_one_vecMul_eq_zero (one_vecMul_peeLaplacian_eq_zero hL) hrank
/-- For any column-stochastic $L$ on a nonempty $\mathrm{Fin}\,\kappa$ with
$\mathrm{rank}(L - I_\kappa) = \kappa - 1$, every column of $(L - I_\kappa)^*$ is nonzero. -/
theorem col_adjugate_peeLaplacian_ne_zero (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hrank : (peeLaplacian L).rank = κ - 1) (j : Fin κ) :
    (fun i ↦ (peeLaplacian L).adjugate i j) ≠ 0 :=
  col_adjugate_ne_zero_of_one_vecMul_eq_zero (one_vecMul_peeLaplacian_eq_zero hL) hrank j
/-- For any column-stochastic $L$ on a nonempty $\mathrm{Fin}\,\kappa$ with
$\mathrm{rank}(L - I_\kappa) = \kappa - 1$ and any nonzero $u$ satisfying $(L - I_\kappa) u = 0$,
every column $j$ of $(L - I_\kappa)^*$ equals $\mu_j u$ with $\mu_j \ne 0$. -/
theorem exists_ne_zero_col_adjugate_eq_smul (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hrank : (peeLaplacian L).rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0)
    (hMu : peeLaplacian L *ᵥ u = 0) (j : Fin κ) :
    ∃ μ_j : ℝ, μ_j ≠ 0 ∧ (fun i ↦ (peeLaplacian L).adjugate i j) = μ_j • u :=
  exists_ne_zero_col_adjugate_eq_smul_of_one_vecMul_eq_zero (one_vecMul_peeLaplacian_eq_zero hL)
    hrank hu0 hMu j

/-- **Zero-determinant row-replacement criterion**: for column-stochastic $L$ with
$\mathrm{rank}(L - I_\kappa) = \kappa - 1$ and nonzero stationary vector $u$ ($L u = u$),
$\det((L - I_\kappa).\mathrm{updateRow}\,j\,w) = 0 \iff w \cdot u = 0$. -/
theorem det_updateRow_peeLaplacian_eq_zero_iff (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hrank : (peeLaplacian L).rank = κ - 1) {u : Fin κ → ℝ} (hu0 : u ≠ 0) (hLu : L *ᵥ u = u)
    (j : Fin κ) (w : Fin κ → ℝ) :
    ((peeLaplacian L).updateRow j w).det = 0 ↔ w ⬝ᵥ u = 0 := by
  have hMu : peeLaplacian L *ᵥ u = 0 := (peeLaplacian_mulVec_eq_zero_iff_mulVec_eq L u).mpr hLu
  obtain ⟨μ_j, hμ_ne, hcol⟩ := exists_ne_zero_col_adjugate_eq_smul hL hrank hu0 hMu j
  rw [det_updateRow_peeLaplacian hcol w, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hμ_ne, Or.inr⟩

/-- For primitive column-stochastic $L$ on a nonempty $\mathrm{Fin}\,\kappa$,
$\mathrm{rank}((L - I_\kappa)^*) = 1$. -/
theorem rank_adjugate_peeLaplacian_of_isPrimitive (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) : (peeLaplacian L).adjugate.rank = 1 :=
  rank_adjugate_peeLaplacian hL (rank_peeLaplacian_of_isPrimitive hL hprim)
/-- For primitive column-stochastic $L$ on a nonempty $\mathrm{Fin}\,\kappa$, every column of
$(L - I_\kappa)^*$ is nonzero. -/
theorem col_adjugate_peeLaplacian_ne_zero_of_isPrimitive (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) (j : Fin κ) : (fun i ↦ (peeLaplacian L).adjugate i j) ≠ 0 :=
  col_adjugate_peeLaplacian_ne_zero hL (rank_peeLaplacian_of_isPrimitive hL hprim) j
/-- Bundled adjugate theorem for primitive column-stochastic $L$: $\mathrm{rank}((L - I_\kappa)^*)
= 1$ and $\mathrm{Col}_j((L - I_\kappa)^*) \ne 0$ for all $j$. -/
theorem adjugate_peeLaplacian_rank_one_and_col_ne_zero_of_isPrimitive
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) :
    (peeLaplacian L).adjugate.rank = 1 ∧
      ∀ j : Fin κ, (fun i ↦ (peeLaplacian L).adjugate i j) ≠ 0 :=
  ⟨rank_adjugate_peeLaplacian_of_isPrimitive hL hprim,
    col_adjugate_peeLaplacian_ne_zero_of_isPrimitive hL hprim⟩

/-- Every column of $(L - I_\kappa)^*$ for primitive column-stochastic $L$ lies in
$\mathrm{span}_{\mathbb{R}}\{u\}$ for any nonzero right $1$-eigenvector $u$ of $L$. -/
theorem col_adjugate_peeLaplacian_mem_span_of_isPrimitive (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {u : Fin κ → ℝ} (hu0 : u ≠ 0) (hLu : L *ᵥ u = u) (j : Fin κ) :
    (fun i ↦ (peeLaplacian L).adjugate i j) ∈ Submodule.span ℝ {u} := by
  have hMu : peeLaplacian L *ᵥ u = 0 := (peeLaplacian_mulVec_eq_zero_iff_mulVec_eq L u).mpr hLu
  obtain ⟨μ_j, -, hcol⟩ := exists_ne_zero_col_adjugate_eq_smul hL
    (rank_peeLaplacian_of_isPrimitive hL hprim) hu0 hMu j
  exact Submodule.mem_span_singleton.mpr ⟨μ_j, hcol.symm⟩
/-- Every column of $(L - I_\kappa)^*$ for primitive column-stochastic $L$ is a scalar multiple of
any nonzero right $1$-eigenvector $u$ of $L$. -/
theorem exists_col_adjugate_peeLaplacian_eq_smul_of_isPrimitive
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) {u : Fin κ → ℝ}
    (hu0 : u ≠ 0) (hLu : L *ᵥ u = u) (j : Fin κ) :
    ∃ μ_j : ℝ, (fun i ↦ (peeLaplacian L).adjugate i j) = μ_j • u := by
  obtain ⟨μ_j, hcol⟩ := Submodule.mem_span_singleton.mp
    (col_adjugate_peeLaplacian_mem_span_of_isPrimitive hL hprim hu0 hLu j)
  exact ⟨μ_j, hcol.symm⟩
/-- For primitive column-stochastic $L$ and any nonzero right $1$-eigenvector $u$ of $L$, each
column $j$ of $(L - I_\kappa)^*$ equals $\mu_j u$ with $\mu_j \ne 0$. -/
theorem exists_ne_zero_col_adjugate_peeLaplacian_eq_smul_of_isPrimitive
    (hL : L ∈ Matrix.colStochastic ℝ (Fin κ)) (hprim : L.IsPrimitive) {u : Fin κ → ℝ}
    (hu0 : u ≠ 0) (hLu : L *ᵥ u = u) (j : Fin κ) :
    ∃ μ_j : ℝ, μ_j ≠ 0 ∧ (fun i ↦ (peeLaplacian L).adjugate i j) = μ_j • u :=
  exists_ne_zero_col_adjugate_eq_smul hL (rank_peeLaplacian_of_isPrimitive hL hprim) hu0
    ((peeLaplacian_mulVec_eq_zero_iff_mulVec_eq L u).mpr hLu) j

end PeeAdjugate

end AdjugateAndRowReplacement

/-! ### 5. Ergodic PEE trajectory convergence (`u / ‖u‖₁`) -/

section ErgodicConvergence

/-- **Equivalence between uniform PEE trajectory convergence and rank-one power convergence**:
$L^t x_0 \to \mu$ for every initial probability distribution $x_0$ iff $L^t \to \mu
\mathbf{1}^T$. -/
theorem forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow {κ : ℕ}
    {L : Matrix (Fin κ) (Fin κ) ℝ} {μ : Fin κ → ℝ} :
    (∀ x₀ : Fin κ → ℝ, ProbabilityTheory.IsProbDist x₀ →
      Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 μ)) ↔
      Tendsto (fun t : ℕ ↦ L ^ t) atTop (𝓝 (Matrix.vecMulVec μ 1)) := by
  refine ⟨fun hall ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_,
    fun hlim x₀ hx₀ ↦ ?_⟩
  · have hj := tendsto_pi_nhds.mp
      (hall (Pi.single j 1) (ProbabilityTheory.isProbDist_pi_single j)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.vecMulVec_apply] using hj
  · have hlimx : Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 (Matrix.vecMulVec μ 1 *ᵥ x₀)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hlim
    have htarget : Matrix.vecMulVec μ 1 *ᵥ x₀ = μ := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum,
        hx₀.sum_eq_one]
    rwa [htarget] at hlimx

variable {κ : ℕ} [NeZero κ] {L : Matrix (Fin κ) (Fin κ) ℝ}

/-- Any strictly positive right $1$-eigenvector $u$ of primitive column-stochastic $L$ normalizes
via $(\sum_i u_i)^{-1} u$ to `primitiveStationaryVec L hL hprim`. -/
theorem inv_sum_smul_eq_primitiveStationaryVec (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {u : Fin κ → ℝ} (hu : ∀ i, 0 < u i) (hLu : L *ᵥ u = u) :
    (∑ i : Fin κ, u i)⁻¹ • u = primitiveStationaryVec L hL hprim := by
  have hsum_pos : 0 < ∑ i : Fin κ, u i := Finset.sum_pos (fun i _ ↦ hu i) Finset.univ_nonempty
  have hprob : ProbabilityTheory.IsProbDist ((∑ i : Fin κ, u i)⁻¹ • u) := by
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hu i).le, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hsum_pos.ne'
  refine eq_primitiveStationaryVec_of_isProbDist hL hprim hprob ?_; rw [Matrix.mulVec_smul, hLu]
/-- Any strictly positive right $1$-eigenvector $u$ of primitive column-stochastic $L$ normalizes
in the $\ell_1$ norm $\|u\|_1^{-1} u$ to `primitiveStationaryVec L hL hprim`. -/
theorem inv_norm_L1_smul_eq_primitiveStationaryVec (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {u : Fin κ → ℝ} (hu : ∀ i, 0 < u i) (hLu : L *ᵥ u = u) :
    (‖WithLp.toLp 1 u‖)⁻¹ • u = primitiveStationaryVec L hL hprim := by
  have hnorm : ‖WithLp.toLp 1 u‖ = ∑ i : Fin κ, u i := by
    rw [PiLp.norm_eq_of_L1]; exact Finset.sum_congr rfl fun i _ ↦ Real.norm_of_nonneg (hu i).le
  rw [hnorm, inv_sum_smul_eq_primitiveStationaryVec hL hprim hu hLu]
/-- Starting from any initial probability distribution $x_0$, $L^t x_0$ converges to
`primitiveStationaryVec L hL hprim`. -/
theorem tendsto_pow_mulVec_primitiveStationaryVec (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {x₀ : Fin κ → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀) :
    Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 (primitiveStationaryVec L hL hprim)) :=
  forall_isProbDist_tendsto_pow_mulVec_iff_tendsto_pow.mpr
    (tendsto_pow_primitiveStationaryVec hL hprim) x₀ hx₀
/-- Starting from any initial probability distribution $x_0$, $L^t x_0 \to (\sum_i u_i)^{-1} u$ for
every strictly positive right $1$-eigenvector $u$ of $L$. -/
theorem tendsto_pow_mulVec_inv_sum_smul (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {x₀ : Fin κ → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀)
    {u : Fin κ → ℝ} (hu : ∀ i, 0 < u i) (hLu : L *ᵥ u = u) :
    Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 ((∑ i : Fin κ, u i)⁻¹ • u)) := by
  rw [inv_sum_smul_eq_primitiveStationaryVec hL hprim hu hLu]
  exact tendsto_pow_mulVec_primitiveStationaryVec hL hprim hx₀
/-- Starting from any initial probability distribution $x_0$, $L^t x_0 \to \|u\|_1^{-1} u$ for
every strictly positive right $1$-eigenvector $u$ of $L$. -/
theorem tendsto_pow_mulVec_inv_norm_L1_smul (hL : L ∈ Matrix.colStochastic ℝ (Fin κ))
    (hprim : L.IsPrimitive) {x₀ : Fin κ → ℝ} (hx₀ : ProbabilityTheory.IsProbDist x₀)
    {u : Fin κ → ℝ} (hu : ∀ i, 0 < u i) (hLu : L *ᵥ u = u) :
    Tendsto (fun t : ℕ ↦ (L ^ t) *ᵥ x₀) atTop (𝓝 ((‖WithLp.toLp 1 u‖)⁻¹ • u)) := by
  rw [inv_norm_L1_smul_eq_primitiveStationaryVec hL hprim hu hLu]
  exact tendsto_pow_mulVec_primitiveStationaryVec hL hprim hx₀

end ErgodicConvergence

/-! ### 6. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Asymmetric $2 \times 2$ primitive column-stochastic PEE transition matrix
$L = \begin{bmatrix} 1/2 & 1/4 \\ 1/2 & 3/4 \end{bmatrix}$. -/
noncomputable def finTwoPrimitivePEE : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 4; 1 / 2, 3 / 4]
/-- Unfolding formula for `finTwoPrimitivePEE`. -/
theorem finTwoPrimitivePEE_def :
    finTwoPrimitivePEE = !![(1 / 2 : ℝ), 1 / 4; 1 / 2, 3 / 4] := rfl
/-- `finTwoPrimitivePEE` is column-stochastic. -/
theorem finTwoPrimitivePEE_mem_colStochastic :
    finTwoPrimitivePEE ∈ Matrix.colStochastic ℝ (Fin 2) :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finTwoPrimitivePEE],
     fun j ↦ by fin_cases j <;> norm_num [finTwoPrimitivePEE, Fin.sum_univ_two]⟩
/-- `finTwoPrimitivePEE` is primitive. -/
theorem finTwoPrimitivePEE_isPrimitive : finTwoPrimitivePEE.IsPrimitive :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [finTwoPrimitivePEE],
    1, Nat.one_pos, fun i j ↦ by
      rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [finTwoPrimitivePEE]⟩

/-- Complete concrete verification on `finTwoPrimitivePEE`: stationary distribution
$u = (1/3, 2/3)^T$, Perron root $1$, Laplacian rank $1 = 2 - 1$, explicit adjugate
$(L - I_2)^* = \begin{bmatrix} -1/4 & -1/4 \\ -1/2 & -1/2 \end{bmatrix}$ of rank $1$, explicit
nonzero proportionality scalar $-3/4$, and $\ell_1$-normalized ergodic limit from $(2, 4)^T$. -/
theorem finTwoPrimitivePEE_properties :
    primitiveStationaryVec finTwoPrimitivePEE finTwoPrimitivePEE_mem_colStochastic
        finTwoPrimitivePEE_isPrimitive = ![(1 / 3 : ℝ), 2 / 3] ∧
      Matrix.perronRoot finTwoPrimitivePEE = 1 ∧
      (peeLaplacian finTwoPrimitivePEE).rank = 1 ∧
      (peeLaplacian finTwoPrimitivePEE).adjugate =
        !![(-1 / 4 : ℝ), -1 / 4; -1 / 2, -1 / 2] ∧
      (peeLaplacian finTwoPrimitivePEE).adjugate.rank = 1 ∧
      (∀ j : Fin 2, (fun i ↦ (peeLaplacian finTwoPrimitivePEE).adjugate i j) =
        (-3 / 4 : ℝ) • ![(1 / 3 : ℝ), 2 / 3]) ∧
      Tendsto (fun t : ℕ ↦ (finTwoPrimitivePEE ^ t) *ᵥ ![(1 : ℝ), 0]) atTop
        (𝓝 ((‖WithLp.toLp 1 (![(2 : ℝ), 4] : Fin 2 → ℝ)‖)⁻¹ • ![(2 : ℝ), 4])) := by
  let hL := finTwoPrimitivePEE_mem_colStochastic
  let hprim := finTwoPrimitivePEE_isPrimitive
  let u₀ : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
  have hu₀_prob : ProbabilityTheory.IsProbDist u₀ :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [u₀], by norm_num [u₀, Fin.sum_univ_two]⟩
  have hu₀_fix : finTwoPrimitivePEE *ᵥ u₀ = u₀ := by
    ext i; fin_cases i <;> norm_num [finTwoPrimitivePEE, u₀, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hstat : primitiveStationaryVec finTwoPrimitivePEE hL hprim = u₀ :=
    (eq_primitiveStationaryVec_of_isProbDist hL hprim hu₀_prob hu₀_fix).symm
  have hadj : (peeLaplacian finTwoPrimitivePEE).adjugate =
      !![(-1 / 4 : ℝ), -1 / 4; -1 / 2, -1 / 2] := by
    ext i j; rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> norm_num [peeLaplacian, finTwoPrimitivePEE]
  have hcol : ∀ j : Fin 2, (fun i ↦ (peeLaplacian finTwoPrimitivePEE).adjugate i j) =
      (-3 / 4 : ℝ) • u₀ := fun j ↦ by
    ext i; rw [hadj]; fin_cases i <;> fin_cases j <;> norm_num [u₀]
  have hx₀ : ProbabilityTheory.IsProbDist (![(1 : ℝ), 0] : Fin 2 → ℝ) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hu_pos : ∀ i : Fin 2, 0 < (![(2 : ℝ), 4] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  have hu_fix : finTwoPrimitivePEE *ᵥ ![(2 : ℝ), 4] = ![(2 : ℝ), 4] := by
    ext i; fin_cases i <;> norm_num [finTwoPrimitivePEE, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  exact ⟨hstat, perronRoot_eq_one_of_colStochastic hL,
    rank_peeLaplacian_of_isPrimitive hL hprim, hadj,
    rank_adjugate_peeLaplacian_of_isPrimitive hL hprim, hcol,
    tendsto_pow_mulVec_inv_norm_L1_smul hL hprim hx₀ hu_pos hu_fix⟩

/-- Sharpness witness for primitivity: the $2 \times 2$ swap matrix
$\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$ is column-stochastic and irreducible, yet not
primitive and admits $-1$ as a second unit-modulus eigenvalue, while $I_2$ is column-stochastic
with $\mathrm{rank}(I_2 - I_2) = 0 < 2 - 1$ and zero adjugate. -/
theorem swap_and_id_sharpness_witnesses :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
    S ∈ Matrix.colStochastic ℝ (Fin 2) ∧ S.IsIrreducible ∧ ¬ S.IsPrimitive ∧
      (-1 : ℂ) ∈ spectrum ℂ (S.map (↑) : Matrix (Fin 2) (Fin 2) ℂ) ∧ ‖(-1 : ℂ)‖ = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      (peeLaplacian (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 0 ∧
      (peeLaplacian (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate = 0 := by
  intro S
  have hS_sto : S ∈ Matrix.colStochastic ℝ (Fin 2) :=
    Matrix.mem_colStochastic_iff_sum.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S],
       fun j ↦ by fin_cases j <;> norm_num [S, Fin.sum_univ_two]⟩
  have hS_irr : S.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hS_sto.1]
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨2, by decide, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, Nat.one_pos, by rw [pow_one]; norm_num [S]⟩
    · exact ⟨1, Nat.one_pos, by rw [pow_one]; norm_num [S]⟩
    · exact ⟨2, by decide, by norm_num [S, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hS_neg1 : (-1 : ℂ) ∈ spectrum ℂ (S.map (↑) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![(1 : ℂ), -1], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
    ext i; fin_cases i <;> norm_num [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hS_not_prim : ¬ S.IsPrimitive := fun hprim ↦ by
    have hlt := norm_lt_one_of_mem_spectrum_of_isPrimitive_colStochastic hS_sto hprim hS_neg1
      (by norm_num)
    norm_num at hlt
  exact ⟨hS_sto, hS_irr, hS_not_prim, hS_neg1, norm_neg (1 : ℂ) ▸ norm_one, one_mem _,
    by simp [peeLaplacian], by simp [peeLaplacian]⟩

end Witnesses

end Papers.arxiv_2311_07124
