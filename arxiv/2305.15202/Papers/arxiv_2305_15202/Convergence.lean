module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2305_15202.Defs
public import Papers.arxiv_2305_15202.PrFTPS

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Convergence Analysis of PrFTPS-GD (`arXiv:2305.15202`, Section III.C & Section IV)

Formalizes the Perron–Frobenius spectral deflation lemmas, global optimality characterization,
linear convergence of PrFTPS-GD (`Algorithm 2`), and the Section IV `n = 5, p = 3` distributed
least-squares simulation witness from Xiaomeng Chen, Wei Jiang, Themistoklis Charalambous, and
Ling Shi, *"A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for Distributed
Optimization over Digraphs"* (`arXiv:2305.15202`):

1. **Left Perron eigenvector uniqueness** (`Lemma 1`, Horn & Johnson Theorem 8.4.4, formulated on
   an irreducible row-stochastic matrix `Abar : Matrix V V ℝ`; see
   `Papers/arxiv_2305_15202/README.md`, `## Formalization Notes`, regarding the Kronecker
   statement in the preprint): `existsUnique_left_perron_eigenvector`.
2. **Weighted similarity contraction norm** (`Lemma 2`, adapted from Pu & Nedić Lemma 4):
   `exists_similarity_contraction_norm_of_spectralRadius_lt` and
   `exists_similarity_contraction_norm`, proving Schur stability (`ρ(M) < 1`) of the deflated
   matrix `M = Abar - n⁻¹ • (1 ⊗ uᵀ)` via Perron–Frobenius spectral deflation, constructing the
   discrete Lyapunov metric `P = steinSeries B 1`, factoring `Cᵀ * C = P`, and lifting contraction
   arbitrarily close to `ρ(M)` onto `PiLp 2 fun _ : V ↦ E` via `Matrix.kronIdMap`.
3. **Global optimality & linear convergence of PrFTPS-GD** (`Problem (1)`,
   `Assumption 2`, `Theorem 1(2)`): `isMinOn_sum_iff_sum_grad_eq_zero`,
   `existsUnique_isMinOn_sum_of_strongConvexOn_of_hasLipschitzGrad`, `prftpsGd_linear_convergence`,
   `prftpsGdCoupledTraj_eq_prftpsGdTraj_of_polyAvg`, `prftpsGdCoupledTraj_eq_prftpsGdTraj`,
   `prftpsGd_coupled_linear_convergence`, and `prftpsGd_hankel_coupled_linear_convergence`.
4. **Section IV distributed least-squares joint witness** (`\eqref{pro2}`, L490–L495):
   `simDigraphFive`, `simMixMatrixFive`, `simTargetFive`, `simLeastSquaresObj`,
   `simLeastSquaresGrad`, and `section_iv_least_squares_witness`.

## Main declarations

* `existsUnique_left_perron_eigenvector`: unique strictly positive left `1`-eigenvector `u` with
  `u ⬝ᵥ 1 = Fintype.card V` for an irreducible row-stochastic matrix `Abar`.
* `exists_similarity_contraction_norm_of_spectralRadius_lt`: proves `ρ(M) < 1` for
  `M = Abar - n⁻¹ • (1 ⊗ uᵀ)` and constructs, for every `γ > ρ(M)`, an invertible similarity
  matrix `C` with `‖(C ⊗ I)(M ⊗ I)y‖ ≤ γ * ‖(C ⊗ I)y‖` on every real inner product space `E`.
* `exists_similarity_contraction_norm`: Schur stability of `M = Abar - n⁻¹ • (1 ⊗ uᵀ)` and
  invertible similarity matrix `C` with `‖(C ⊗ I)(M ⊗ I)y‖ ≤ σ_A * ‖(C ⊗ I)y‖` (`0 < σ_A < 1`).
* `IsDigraphRowStochastic.isPrimitive`: primitivity of a digraph-adapted row-stochastic matrix with
  positive diagonal and arc weights on a strongly connected digraph.
* `isMinOn_sum_iff_sum_grad_eq_zero`: first-order global optimality equivalence
  `IsMinOn (fun x ↦ ∑ i, f i x) Set.univ xstar ↔ ∑ i, grad i xstar = 0`.
* `existsUnique_isMinOn_sum_of_strongConvexOn_of_hasLipschitzGrad`: existence and uniqueness of
  the global minimizer `xstar` of `∑ i, f i x` on any complete real inner product space `E`.
* `prftpsGd_linear_convergence`: explicit geometric convergence bound `C₀ * ρ ^ t` (`0 ≤ ρ < 1`)
  for `prftpsGdTraj` on any real inner product space `E` when `0 < η < 1 / (μ + L)`.
* `prftpsGdCoupledTraj_eq_prftpsGdTraj_of_polyAvg`, `prftpsGdCoupledTraj_eq_prftpsGdTraj`, and
  `prftpsGd_coupled_linear_convergence`: trajectory equivalence and linear convergence of the
  coupled `Algorithm 2` trajectory `prftpsGdCoupledTraj` from admissible step-`0` weights and
  gradient decompositions on any real inner product space `E`.
* `prftpsGd_hankel_coupled_linear_convergence`: end-to-end `Algorithm 1` + `Algorithm 2` linear
  convergence on `EuclideanSpace ℝ (Fin p)` where round `t = 0` recovers `p_hat i` from the
  full-rank Hankel kernel and reuses `p_hat i` across all rounds `t ≥ 0`.
* `section_iv_least_squares_witness`: joint non-vacuity witness for `n = 5, p = 3, η = 0.1`.

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section I` (`\label{pro1}`, L83–L85) & `Section III.B` (`\label{asp3}`, L338–L349):
  `isMinOn_sum_iff_sum_grad_eq_zero`,
  `existsUnique_isMinOn_sum_of_strongConvexOn_of_hasLipschitzGrad`.
* `Section III.C` (`\label{lem1}`, L415–L435) & `Appendix A`
  (`\label{pt1}`, L549–L586): `existsUnique_left_perron_eigenvector`,
  `exists_similarity_contraction_norm_of_spectralRadius_lt`, `exists_similarity_contraction_norm`,
  `prftpsGd_linear_convergence`, `prftpsGdCoupledTraj_eq_prftpsGdTraj_of_polyAvg`,
  `prftpsGdCoupledTraj_eq_prftpsGdTraj`, `prftpsGd_coupled_linear_convergence`,
  `prftpsGd_hankel_coupled_linear_convergence`.
* `Section IV` (`\label{pro2}`, L490–L495): `simDigraphFive`, `simMixMatrixFive`,
  `simTargetFive`, `simLeastSquaresObj`, `simLeastSquaresGrad`,
  `section_iv_least_squares_witness`.

## Formalization notes

`Lemma 1` and `Lemma 2` in `pr_arxiv.tex` (L415–L420) are stated directly for the Kronecker
product `A = Abar ⊗ I_p` rather than the `n × n` mixing matrix `Abar`; for `p ≥ 2`, `Abar ⊗ I_p`
has a `p`-dimensional left `1`-eigenspace and spectral radius `1` after subtracting `1_{np} uᵀ / n`.
We formalize `Lemma 1` and `Lemma 2` on `Abar : Matrix V V ℝ` and lift the contraction via
`Matrix.kronIdMap` on `PiLp 2 fun _ : V ↦ E`; see `Papers/arxiv_2305_15202/README.md`
(`## Formalization Notes`).
-/

public section

open Filter Finset Matrix Polynomial Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2305_15202

/-! ### 1. Left Perron Eigenvector and Similarity Contraction (`Lemma 1` & `Lemma 2`) -/

section SpectralLemmas

/-- **Lemma 1** (Horn & Johnson, Theorem 8.4.4): every irreducible row-stochastic matrix
`Abar : Matrix V V ℝ` on a nonempty finite vertex set has a unique strictly positive left
eigenvector `u` for eigenvalue `1` normalized by `u ⬝ᵥ (fun _ ↦ 1) = Fintype.card V`. -/
theorem existsUnique_left_perron_eigenvector {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V) (hirr : Abar.IsIrreducible) :
    ∃! u : V → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* Abar = u ∧ u ⬝ᵥ (fun _ ↦ 1) = Fintype.card V := by
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπA⟩, hπ_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hA hirr
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨n • π, ⟨fun i ↦ mul_pos hn_pos (hπ_pos i), ?_, ?_⟩, fun u' ⟨hu'_pos, hu'A, hu'_sum⟩ ↦ ?_⟩
  · rw [Matrix.smul_vecMul, hπA]
  · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_one, ← Finset.mul_sum, hπ_sum, mul_one]
  · have hπ'_eq : n⁻¹ • u' = π := by
      refine hπ_uniq (n⁻¹ • u') ⟨fun i ↦ mul_pos (inv_pos.mpr hn_pos) (hu'_pos i), ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        have hsum' : ∑ i : V, u' i = n := by simpa [dotProduct] using hu'_sum
        rw [hsum', inv_mul_cancel₀ hn_pos.ne']
      · rw [Matrix.smul_vecMul, hu'A]
    rw [← hπ'_eq, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]

private lemma posDef_transpose_mul_one_mul_of_isUnit {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hB : IsUnit B) :
    (Bᵀ * (1 : Matrix V V ℝ) * B).PosDef := by
  rw [Matrix.mul_one, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsSymm, Matrix.transpose_mul], fun x hx ↦ ?_⟩
  have hBx : B *ᵥ x ≠ 0 := by
    intro h0
    obtain ⟨Binv, hBinv⟩ := hB.exists_left_inv
    apply hx
    calc
      x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Binv * B) *ᵥ x := by rw [hBinv]
      _ = Binv *ᵥ (B *ᵥ x) := (Matrix.mulVec_mulVec x Binv B).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdot : star x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hdot]
  exact Matrix.dotProduct_self_star_pos_iff.mpr hBx

private lemma exists_contraction_of_one_sub_transpose_mul_posDef {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ} (hQ : (1 - Wᵀ * W).PosDef) :
    ∃ σ_A ∈ Set.Ioo (0 : ℝ) 1, ((σ_A ^ 2) • (1 : Matrix V V ℝ) - Wᵀ * W).PosSemidef := by
  set Q : Matrix V V ℝ := 1 - Wᵀ * W
  have hQh : Q.IsHermitian := hQ.isHermitian
  set lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hQh.eigenvalues
  have hlmin_pos : 0 < lmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hQ.eigenvalues_pos i
  set δ : ℝ := min (1 / 2) lmin
  have hδ_pos : 0 < δ := lt_min (by norm_num) hlmin_pos
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eig : ∀ i : V, δ ≤ hQh.eigenvalues i := fun i ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  let U : Matrix V V ℝ := hQh.eigenvectorUnitary
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hQh.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal hQh.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hQh.spectral_theorem
  have hdiag_δ : δ • (1 : Matrix V V ℝ) = U * Matrix.diagonal (fun _ ↦ δ) * star U := by
    calc
      δ • (1 : Matrix V V ℝ) = U * (δ • (1 : Matrix V V ℝ)) * star U := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
      _ = U * Matrix.diagonal (fun _ ↦ δ) * star U := by
        simp [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Pi.smul_def]
  have hQ_sub_psd : (Q - δ • (1 : Matrix V V ℝ)).PosSemidef := by
    rw [hspec, hdiag_δ, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU_unit).mpr
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hδ_le_eig i))
  set σ_A : ℝ := Real.sqrt (1 - δ)
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt_one : 1 - δ < 1 := by linarith
  refine ⟨σ_A, ⟨Real.sqrt_pos.mpr h1δ_pos, ?_⟩, ?_⟩
  · calc
      σ_A = Real.sqrt (1 - δ) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt h1δ_pos.le h1δ_lt_one
      _ = 1 := Real.sqrt_one
  · have hsq : σ_A ^ 2 = 1 - δ := Real.sq_sqrt h1δ_pos.le
    dsimp [Q] at hQ_sub_psd
    rw [hsq, sub_smul, one_smul, sub_right_comm]
    exact hQ_sub_psd

private lemma isSchurStable_deflated_of_isPrimitive {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V)
    (hprim : Abar.IsPrimitive) {u : V → ℝ} (huA : u ᵥ* Abar = u)
    (hu_sum : u ⬝ᵥ (fun _ ↦ 1) = Fintype.card V) :
    (Abar - ((Fintype.card V : ℝ))⁻¹ • Matrix.of fun (_ j : V) ↦ u j).IsSchurStable := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set w : V → ℝ := n⁻¹ • u
  have hM_eq : Abar - n⁻¹ • Matrix.of (fun (_ j : V) ↦ u j) =
      (1 : ℝ)⁻¹ • Abar - Matrix.vecMulVec (fun _ : V ↦ (1 : ℝ)) w := by
    ext i j
    simp [w, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, n]
  have hA_one : Abar *ᵥ (fun _ : V ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : V ↦ (1 : ℝ)) := by
    rw [one_smul]
    exact Matrix.one_vecMul_of_mem_rowStochastic hA
  have hAw : Abarᵀ *ᵥ w = (1 : ℝ) • w := by
    rw [one_smul, Matrix.mulVec_smul, Matrix.mulVec_transpose, huA]
  have hw_one : w ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
    rw [smul_dotProduct, hu_sum, smul_eq_mul, inv_mul_cancel₀ hn_pos.ne']
  refine Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun μ hμ ↦ ?_
  have hmap :
      (Abar - n⁻¹ • Matrix.of fun (_ j : V) ↦ u j).map Complex.ofRealHom =
        (Abar - n⁻¹ • Matrix.of fun (_ j : V) ↦ u j).map ((↑) : ℝ → ℂ) := rfl
  rw [hmap, hM_eq] at hμ
  exact hprim.norm_lt_one_of_mem_spectrum_deflation zero_lt_one (fun _ ↦ zero_lt_one)
    hA_one hAw hw_one hμ

private lemma exists_similarity_contraction_of_isSchurStable.{u} {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {B : Matrix V V ℝ} (hB : B.IsSchurStable) :
    ∃ (C : Matrix V V ℝ) (σ : ℝ),
      IsUnit C ∧ σ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (y : PiLp 2 fun _ : V ↦ E),
        ‖Matrix.kronIdMap C (Matrix.kronIdMap B y)‖ ≤ σ * ‖Matrix.kronIdMap C y‖ := by
  set P : Matrix V V ℝ := Matrix.steinSeries B 1
  have hP_pos : P.PosDef := hB.posDef_steinSeries Matrix.PosDef.one
  have hP_stein : P - Bᵀ * P * B = 1 := hB.steinLinearMap_steinSeries 1
  obtain ⟨S, hS⟩ := hP_pos.exists_generalLinearGroup_mul_transpose_eq
  set C : Matrix V V ℝ := (S : Matrix V V ℝ)ᵀ
  set Cinv : Matrix V V ℝ := ((S⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)ᵀ
  have hC_mul_inv : C * Cinv = 1 := by
    calc
      C * Cinv = (((S⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) *
          (S : Matrix V V ℝ))ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix V V ℝ)ᵀ := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = 1 := Matrix.transpose_one
  have hC_inv_mul : Cinv * C = 1 := by
    calc
      Cinv * C = ((S : Matrix V V ℝ) *
          ((S⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ))ᵀ :=
        (Matrix.transpose_mul _ _).symm
      _ = (1 : Matrix V V ℝ)ᵀ := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = 1 := Matrix.transpose_one
  have hC_unit : IsUnit C := ⟨⟨C, Cinv, hC_mul_inv, hC_inv_mul⟩, rfl⟩
  have hC_inv_unit : IsUnit Cinv := ⟨⟨Cinv, C, hC_inv_mul, hC_mul_inv⟩, rfl⟩
  have hCTC : Cᵀ * C = P := by
    simpa [C, Matrix.transpose_transpose] using hS
  set W : Matrix V V ℝ := C * B * Cinv
  have hQ_eq : 1 - Wᵀ * W = Cinvᵀ * (1 : Matrix V V ℝ) * Cinv := by
    have hW_id : Cinvᵀ * P * Cinv = 1 := by
      calc
        Cinvᵀ * P * Cinv = Cinvᵀ * (Cᵀ * C) * Cinv := by rw [hCTC]
        _ = (Cinvᵀ * Cᵀ) * (C * Cinv) := by simp only [Matrix.mul_assoc]
        _ = (C * Cinv)ᵀ * (C * Cinv) := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hC_mul_inv, Matrix.transpose_one, Matrix.one_mul]
    have hWTW : Wᵀ * W = Cinvᵀ * (Bᵀ * P * B) * Cinv := by
      calc
        Wᵀ * W = (C * B * Cinv)ᵀ * (C * B * Cinv) := rfl
        _ = (Cinvᵀ * Bᵀ * Cᵀ) * (C * B * Cinv) := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        _ = Cinvᵀ * (Bᵀ * ((Cᵀ * C) * B)) * Cinv := by simp only [Matrix.mul_assoc]
        _ = Cinvᵀ * (Bᵀ * P * B) * Cinv := by
          rw [hCTC]
          simp only [Matrix.mul_assoc]
    calc
      1 - Wᵀ * W = Cinvᵀ * P * Cinv - Cinvᵀ * (Bᵀ * P * B) * Cinv := by rw [hW_id, hWTW]
      _ = Cinvᵀ * (P - Bᵀ * P * B) * Cinv := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = Cinvᵀ * (1 : Matrix V V ℝ) * Cinv := by rw [hP_stein]
  have hQ_pos : (1 - Wᵀ * W).PosDef := by
    rw [hQ_eq]
    exact posDef_transpose_mul_one_mul_of_isUnit hC_inv_unit
  obtain ⟨σ, hσ, hW_psd⟩ := exists_contraction_of_one_sub_transpose_mul_posDef hQ_pos
  refine ⟨C, σ, hC_unit, hσ, fun {E} _ _ y ↦ ?_⟩
  have hCB_eq : Matrix.kronIdMap C (Matrix.kronIdMap B y) =
      Matrix.kronIdMap W (Matrix.kronIdMap C y) := by
    rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul]
    refine congrArg (fun X ↦ Matrix.kronIdMap X y) ?_
    calc
      C * B = C * B * 1 := (Matrix.mul_one _).symm
      _ = C * B * (Cinv * C) := by rw [hC_inv_mul]
      _ = W * C := by simp only [W, Matrix.mul_assoc]
  rw [hCB_eq]
  exact Matrix.norm_kronIdMap_le_of_mul_transpose hσ.1.le hW_psd (Matrix.kronIdMap C y)

/-- Full-strength **Lemma 2** (adapted from Pu & Nedić, Lemma 4): for a primitive row-stochastic
matrix `Abar : Matrix V V ℝ` with normalized left Perron eigenvector `u`, the deflated matrix
`M = Abar - n⁻¹ • (1 ⊗ uᵀ)` has spectral radius `ρ(M) < 1`, and for every `γ > ρ(M)` there exists
an invertible matrix `C` such that `‖(C ⊗ I)(M ⊗ I)y‖ ≤ γ * ‖(C ⊗ I)y‖` in every real inner
product space `E`. -/
theorem exists_similarity_contraction_norm_of_spectralRadius_lt.{u} {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V)
    (hprim : Abar.IsPrimitive) {u : V → ℝ} (huA : u ᵥ* Abar = u)
    (hu_sum : u ⬝ᵥ (fun _ ↦ 1) = Fintype.card V) :
    let M : Matrix V V ℝ := Abar - ((Fintype.card V : ℝ))⁻¹ • Matrix.of fun (_ j : V) ↦ u j
    spectralRadius ℂ (M.map Complex.ofRealHom) < 1 ∧
      ∀ (γ : ℝ), spectralRadius ℂ (M.map Complex.ofRealHom) < ENNReal.ofReal γ →
        ∃ C : Matrix V V ℝ, IsUnit C ∧
          ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
            (y : PiLp 2 fun _ : V ↦ E),
            ‖Matrix.kronIdMap C (Matrix.kronIdMap M y)‖ ≤ γ * ‖Matrix.kronIdMap C y‖ := by
  intro M
  have hM_schur : M.IsSchurStable :=
    isSchurStable_deflated_of_isPrimitive hA hprim huA hu_sum
  refine ⟨Matrix.isSchurStable_iff_spectralRadius_lt_one.mp hM_schur, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_eq_zero.mpr hle] at hγ
    exact not_lt_zero hγ
  have hγinv_ne : (γ⁻¹ : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero hγ_pos.ne'
  have hγM_schur : (γ⁻¹ • M).IsSchurStable := by
    refine Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun μ hμ ↦ ?_
    have hmap_smul : (γ⁻¹ • M).map Complex.ofRealHom =
        (Units.mk0 (γ⁻¹ : ℂ) hγinv_ne) • (M.map Complex.ofRealHom) := by
      ext i j
      simp [Units.smul_def]
    rw [hmap_smul, spectrum.unit_smul_eq_smul] at hμ
    rcases Set.mem_smul_set.mp hμ with ⟨lam, hlam, rfl⟩
    have hlam_lt : ‖lam‖ < γ := by
      by_contra hge
      push Not at hge
      have hlt : spectralRadius ℂ (M.map Complex.ofRealHom) < (‖lam‖₊ : ℝ≥0∞) := by
        refine hγ.trans_le ?_
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
        simpa using hge
      exact hlam (spectrum.mem_resolventSet_of_spectralRadius_lt hlt)
    change ‖(γ⁻¹ : ℂ) * lam‖ < 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    calc
      γ⁻¹ * ‖lam‖ < γ⁻¹ * γ := mul_lt_mul_of_pos_left hlam_lt (inv_pos.mpr hγ_pos)
      _ = 1 := inv_mul_cancel₀ hγ_pos.ne'
  obtain ⟨C, σ, hC_unit, hσ, hcontract⟩ :=
    exists_similarity_contraction_of_isSchurStable.{u} hγM_schur
  refine ⟨C, hC_unit, fun {E} _ _ y ↦ ?_⟩
  have hscale : Matrix.kronIdMap C (Matrix.kronIdMap M y) =
      γ • Matrix.kronIdMap C (Matrix.kronIdMap (γ⁻¹ • M) y) := by
    rw [Matrix.kronIdMap_smul, LinearMap.smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hγ_pos.ne', one_smul]
  rw [hscale, norm_smul, Real.norm_of_nonneg hγ_pos.le]
  calc
    γ * ‖Matrix.kronIdMap C (Matrix.kronIdMap (γ⁻¹ • M) y)‖
      ≤ γ * (σ * ‖Matrix.kronIdMap C y‖) :=
        mul_le_mul_of_nonneg_left (hcontract y) hγ_pos.le
    _ ≤ γ * (1 * ‖Matrix.kronIdMap C y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hσ.2.le (norm_nonneg _)) hγ_pos.le
    _ = γ * ‖Matrix.kronIdMap C y‖ := by rw [one_mul]

/-- **Lemma 2** (adapted from Pu & Nedić, Lemma 4): for a primitive row-stochastic matrix
`Abar : Matrix V V ℝ` with normalized left Perron eigenvector `u`, the deflated matrix
`M = Abar - n⁻¹ • (1 ⊗ uᵀ)` is Schur-stable, and there exist an invertible matrix `C` and
`σ_A ∈ (0, 1)` such that `‖(C ⊗ I)(M ⊗ I)y‖ ≤ σ_A * ‖(C ⊗ I)y‖` in every real inner product
space `E`. -/
theorem exists_similarity_contraction_norm.{u} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V) (hprim : Abar.IsPrimitive)
    {u : V → ℝ} (huA : u ᵥ* Abar = u)
    (hu_sum : u ⬝ᵥ (fun _ ↦ 1) = Fintype.card V) :
    let M : Matrix V V ℝ := Abar - ((Fintype.card V : ℝ))⁻¹ • Matrix.of fun (_ j : V) ↦ u j
    M.IsSchurStable ∧
      ∃ (C : Matrix V V ℝ) (σ_A : ℝ),
        IsUnit C ∧ σ_A ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          (y : PiLp 2 fun _ : V ↦ E),
          ‖Matrix.kronIdMap C (Matrix.kronIdMap M y)‖ ≤ σ_A * ‖Matrix.kronIdMap C y‖ := by
  intro M
  have hM_schur : M.IsSchurStable :=
    isSchurStable_deflated_of_isPrimitive hA hprim huA hu_sum
  exact ⟨hM_schur, exists_similarity_contraction_of_isSchurStable.{u} hM_schur⟩

/-- A digraph-adapted row-stochastic matrix `Abar` on a strongly connected digraph `G` with
strictly positive diagonal entries and strictly positive arc weights is primitive. -/
theorem IsDigraphRowStochastic.isPrimitive {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected) {Abar : Matrix V V ℝ}
    (hA : IsDigraphRowStochastic G Abar) (hdiag : ∀ i : V, 0 < Abar i i)
    (harc : ∀ i j : V, G.Adj j i → 0 < Abar i j) :
    Abar.IsPrimitive := by
  obtain ⟨hsto, _⟩ := isDigraphRowStochastic_iff.mp hA
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hle : G.reverse ≤ Abar.supportDigraph := fun i j hij ↦ harc i j hij
  have hsc : Abar.supportDigraph.IsStronglyConnected := hG.reverse.mono hle
  have hirr : Abar.IsIrreducible :=
    (Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hsto.1).mpr
      ⟨hsc, fun i ↦ ⟨i, hdiag i⟩⟩
  exact Matrix.isPrimitive_of_isIrreducible_of_pos_diag hirr ⟨i₀, hdiag i₀⟩

end SpectralLemmas

/-! ### 2. Linear Convergence of PrFTPS-GD (`Theorem 1(2)`, `Appendix A`) -/

section LinearConvergence

private lemma convexOn_finset_sum {V : Type*}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset V) {g : V → E → ℝ} (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun z : E ↦ ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (convexOn_const (0 : ℝ) convex_univ : ConvexOn ℝ Set.univ (fun _ : E ↦ (0 : ℝ)))
  | @insert a s ha ih =>
    have hadd : ConvexOn ℝ Set.univ (g a + fun z : E ↦ ∑ i ∈ s, g i z) :=
      (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    refine hadd.congr fun z _ ↦ ?_
    simp [Finset.sum_insert ha]

private lemma strongConvexOn_avg {V : Type*} [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : V → E → ℝ} {μ : ℝ} (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i)) :
    StrongConvexOn Set.univ μ
      (fun z : E ↦ ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, f i z) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rw [strongConvexOn_iff_convex]
  have hsum_conv : ConvexOn ℝ Set.univ
      (fun z : E ↦ ∑ i : V, (f i z - μ / 2 * ‖z‖ ^ 2)) :=
    convexOn_finset_sum Finset.univ fun i _ ↦ strongConvexOn_iff_convex.mp (hconv i)
  have hsmul_conv : ConvexOn ℝ Set.univ
      (fun z : E ↦ n⁻¹ • ∑ i : V, (f i z - μ / 2 * ‖z‖ ^ 2)) :=
    hsum_conv.smul (inv_nonneg.mpr hn_pos.le)
  refine hsmul_conv.congr fun z _ ↦ ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul, mul_sub]
  congr 1
  calc
    n⁻¹ * (n * (μ / 2 * ‖z‖ ^ 2)) = (n⁻¹ * n) * (μ / 2 * ‖z‖ ^ 2) := by ring
    _ = μ / 2 * ‖z‖ ^ 2 := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma hasLipschitzGrad_avg {V : Type*} [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : V → E → ℝ} {grad : V → E → E} {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i)) :
    TauCeti.HasLipschitzGrad L
      (fun z : E ↦ ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, f i z)
      (fun z : E ↦ ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, grad i z) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL.le, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hfd_sum : HasFDerivAt (∑ i : V, f i) (∑ i : V, innerSL ℝ (grad i z)) z :=
      HasFDerivAt.sum fun i _ ↦ (hsmooth i).hasFDerivAt z
    have hfd_fun : HasFDerivAt (fun x : E ↦ ∑ i : V, f i x)
        (∑ i : V, innerSL ℝ (grad i z)) z := by
      convert hfd_sum using 1
      ext x
      simp [Finset.sum_apply]
    have hfd := hfd_fun.const_smul n⁻¹
    refine hfd.congr_fderiv ?_
    rw [map_smul, map_sum]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
      ← Finset.sum_sub_distrib]
    calc
      n⁻¹ * ‖∑ i : V, (grad i z₁ - grad i z₂)‖
        ≤ n⁻¹ * ∑ i : V, ‖grad i z₁ - grad i z₂‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ n⁻¹ * ∑ _i : V, L * ‖z₁ - z₂‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz z₁ z₂)
            (inv_nonneg.mpr hn_pos.le)
      _ = (n⁻¹ * n) * (L * ‖z₁ - z₂‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
          ring
      _ = L * ‖z₁ - z₂‖ := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- First-order global optimality characterization for `Problem (1)` (`\label{pro1}`,
`L83–L85`): under `μ`-strong convexity and `L`-smoothness (`μ, L > 0`), `xstar` globally
minimizes `F(x) = ∑ i, f_i(x)` on `Set.univ` if and only if `∑ i, grad i xstar = 0`. -/
theorem isMinOn_sum_iff_sum_grad_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : V → E → ℝ} {grad : V → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i)) (xstar : E) :
    IsMinOn (fun x : E ↦ ∑ i : V, f i x) Set.univ xstar ↔ ∑ i : V, grad i xstar = 0 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  set F_avg : E → ℝ := fun z ↦ n⁻¹ • ∑ i : V, f i z
  set g : E → E := fun z ↦ n⁻¹ • ∑ i : V, grad i z
  have hF_conv : StrongConvexOn Set.univ μ F_avg := strongConvexOn_avg hconv
  have hF_smooth : TauCeti.HasLipschitzGrad L F_avg g := hasLipschitzGrad_avg hL hsmooth
  constructor
  · intro hmin
    have hmin_avg : IsMinOn F_avg Set.univ xstar := by
      intro y _
      simp only [F_avg, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmin (Set.mem_univ y)) (inv_nonneg.mpr hn_pos.le)
    have hg0 : g xstar = 0 := hF_smooth.grad_eq_zero_of_isMin hmin_avg
    have h1 : n • g xstar = 0 := by rw [hg0, smul_zero]
    simpa [g, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] using h1
  · intro hxstar y _
    have hg0 : g xstar = 0 := by simp [g, hxstar]
    have hquad := hF_conv.add_inner_add_half_le_of_hasFDerivAt (hF_smooth.hasFDerivAt xstar) y
    rw [hg0, inner_zero_left, add_zero] at hquad
    have hnonneg : 0 ≤ μ / 2 * ‖y - xstar‖ ^ 2 := by positivity
    have havg_le : F_avg xstar ≤ F_avg y := by linarith
    simp only [F_avg, smul_eq_mul] at havg_le
    exact le_of_mul_le_mul_left havg_le (inv_pos.mpr hn_pos)

/-- Unique optimal solution `xstar` of `Problem (1)` (`\label{pro1}`, `L349`) on any complete
real inner product space `E` under `Assumption 2`. -/
theorem existsUnique_isMinOn_sum_of_strongConvexOn_of_hasLipschitzGrad
    {V : Type*} [Fintype V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : V → E → ℝ} {grad : V → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i)) :
    ∃! xstar : E, IsMinOn (fun x : E ↦ ∑ i : V, f i x) Set.univ xstar := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · exact ⟨0, fun y _ ↦ Subsingleton.elim (0 : E) y ▸ le_rfl, fun y _ ↦ Subsingleton.elim y 0⟩
  · set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    set F_avg : E → ℝ := fun z ↦ n⁻¹ • ∑ i : V, f i z
    set g : E → E := fun z ↦ n⁻¹ • ∑ i : V, grad i z
    have hF_conv : StrongConvexOn Set.univ μ F_avg := strongConvexOn_avg hconv
    have hF_smooth : TauCeti.HasLipschitzGrad L F_avg g := hasLipschitzGrad_avg hL hsmooth
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hμ_le_L : μ ≤ L := (hconv i₀).le_of_hasLipschitzGrad (hsmooth i₀)
    set α : ℝ := 1 / (μ + L)
    have hμL_pos : 0 < μ + L := add_pos hμ hL
    have hα_pos : 0 < α := by positivity
    have hα_le : α ≤ 2 / (μ + L) := by
      dsimp [α]
      gcongr
      norm_num
    have hμα_pos : 0 < μ * α := mul_pos hμ hα_pos
    have hμα_lt : μ * α < 1 := by
      dsimp [α]
      rw [mul_one_div, div_lt_one hμL_pos]
      linarith
    have hμα_le : μ * α ≤ 1 := hμα_lt.le
    set T : E → E := fun x ↦ x - α • g x
    have hlip : LipschitzWith (Real.toNNReal (1 - μ * α)) T :=
      TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad
        hμ hL hF_conv hF_smooth hα_pos.le hα_le hμα_le
    have hK_lt : Real.toNNReal (1 - μ * α) < 1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal (1 - μ * α) (sub_nonneg.mpr hμα_le)]
      exact sub_lt_self 1 hμα_pos
    have hcontr : ContractingWith (Real.toNNReal (1 - μ * α)) T := ⟨hK_lt, hlip⟩
    have hfix_iff : ∀ x : E, T x = x ↔ IsMinOn (fun z : E ↦ ∑ i : V, f i z) Set.univ x := by
      intro x
      rw [isMinOn_sum_iff_sum_grad_eq_zero hμ hL hconv hsmooth x]
      constructor
      · intro hTx
        have hsmul : α • g x = 0 := sub_eq_self.mp hTx
        have hgx : g x = 0 := (smul_eq_zero.mp hsmul).resolve_left hα_pos.ne'
        have h1 : n • g x = 0 := by rw [hgx, smul_zero]
        simpa [g, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] using h1
      · intro hsum0
        have hgx : g x = 0 := by simp [g, hsum0]
        simp [T, hgx]
    exact ⟨ContractingWith.fixedPoint T hcontr,
      (hfix_iff _).mp (ContractingWith.fixedPoint_isFixedPt hcontr),
      fun y hy ↦ ContractingWith.fixedPoint_unique hcontr ((hfix_iff y).mpr hy)⟩

private lemma sum_norm_le_sqrt_card_mul_norm {V : Type*} [Fintype V]
    {E : Type*} [NormedAddCommGroup E] (e : PiLp 2 fun _ : V ↦ E) :
    ∑ i : V, ‖e i‖ ≤ Real.sqrt (Fintype.card V) * ‖e‖ := by
  have hcs : (∑ i : V, (1 : ℝ) * ‖e i‖) ^ 2 ≤
      (∑ _i : V, (1 : ℝ) ^ 2) * ∑ i : V, ‖e i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖e i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hnorm_sq : ∑ i : V, ‖e i‖ ^ 2 = ‖e‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ E) e).symm
  rw [hnorm_sq] at hcs
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hcs

private lemma norm_piLp_const_le {V : Type*} [Fintype V]
    {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖(WithLp.toLp 2 fun _ : V ↦ v)‖ ≤ Real.sqrt (Fintype.card V) * ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 fun _ : V ↦ v)‖ ^ 2 = (Fintype.card V : ℝ) * ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma coupled_triangle_bound {α₁ α₂ β : ℝ} (hα₁ : 0 < α₁) (hα₁_lt : α₁ < 1)
    (hα₂_lt : α₂ < 1) (hβ : 0 ≤ β) {a b : ℕ → ℝ}
    (ha0 : ∀ t, 0 ≤ a t) (hb0 : ∀ t, 0 ≤ b t)
    (ha_step : ∀ t, a (t + 1) ≤ α₁ * a t + β * b t)
    (hb_step : ∀ t, b (t + 1) ≤ α₂ * b t) :
    ∃ (K ρ : ℝ), 1 ≤ K ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ t : ℕ, a t + K * b t ≤ (a 0 + K * b 0) * ρ ^ t := by
  set r : ℝ := max α₁ α₂
  have hr_pos : 0 < r := lt_max_of_lt_left hα₁
  have hr_lt : r < 1 := max_lt hα₁_lt hα₂_lt
  set ρ : ℝ := (r + 1) / 2
  have hr_lt_ρ : r < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hdiff_pos : 0 < ρ - r := sub_pos.mpr hr_lt_ρ
  set K : ℝ := β / (ρ - r) + 1
  have hK_ge_one : 1 ≤ K := le_add_of_nonneg_left (div_nonneg hβ hdiff_pos.le)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge_one
  have hstep : ∀ t : ℕ, a (t + 1) + K * b (t + 1) ≤ ρ * (a t + K * b t) := by
    intro t
    have hα₁_le_ρ : α₁ ≤ ρ := (le_max_left α₁ α₂).trans hr_lt_ρ.le
    have hα₂_le_r : α₂ ≤ r := le_max_right α₁ α₂
    have hβ_le : β ≤ (ρ - r) * K := by
      have h1 : β = (ρ - r) * (β / (ρ - r)) := (mul_div_cancel₀ β hdiff_pos.ne').symm
      calc
        β = (ρ - r) * (β / (ρ - r)) := h1
        _ ≤ (ρ - r) * K := mul_le_mul_of_nonneg_left (by simp [K]) hdiff_pos.le
    calc
      a (t + 1) + K * b (t + 1)
        ≤ (α₁ * a t + β * b t) + K * (α₂ * b t) :=
          add_le_add (ha_step t) (mul_le_mul_of_nonneg_left (hb_step t) hK_pos.le)
      _ = α₁ * a t + (β + K * α₂) * b t := by ring
      _ ≤ ρ * a t + ((ρ - r) * K + K * r) * b t :=
          add_le_add (mul_le_mul_of_nonneg_right hα₁_le_ρ (ha0 t))
            (mul_le_mul_of_nonneg_right
              (add_le_add hβ_le (mul_le_mul_of_nonneg_left hα₂_le_r hK_pos.le)) (hb0 t))
      _ = ρ * (a t + K * b t) := by ring
  refine ⟨K, ρ, hK_ge_one, ⟨hρ_pos.le, hρ_lt⟩, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      a (t + 1) + K * b (t + 1)
        ≤ ρ * (a t + K * b t) := hstep t
      _ ≤ ρ * ((a 0 + K * b 0) * ρ ^ t) := mul_le_mul_of_nonneg_left ih hρ_pos.le
      _ = (a 0 + K * b 0) * ρ ^ (t + 1) := by rw [pow_succ]; ring

/-- **Theorem 1(2)**: on any real inner product space `E`, when `Abar` is
primitive and row-stochastic, each `f i` is `μ`-strongly convex with `L`-Lipschitz gradient
`grad i`, `∑ i, grad i xstar = 0`, and `0 < η < 1 / (μ + L)`, the PrFTPS-GD trajectory
`prftpsGdTraj Abar grad η x₀` converges linearly to the consensus optimal vector `1 ⊗ xstar`. -/
theorem prftpsGd_linear_convergence {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V) (hprim : Abar.IsPrimitive)
    {f : V → E → ℝ} {grad : V → E → E} {μ L η : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i))
    {xstar : E} (hxstar : ∑ i : V, grad i xstar = 0)
    (hη0 : 0 < η) (hη : η < 1 / (μ + L)) (x₀ : V → E) :
    ∃ (C₀ ρ : ℝ), 0 ≤ C₀ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ t : ℕ,
        ‖WithLp.toLp 2 (prftpsGdTraj Abar grad η x₀ t) -
          WithLp.toLp 2 (fun _ : V ↦ xstar)‖ ≤ C₀ * ρ ^ t := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · refine ⟨0, 0, le_rfl, ⟨le_rfl, zero_lt_one⟩, fun t ↦ ?_⟩
    have hzero :
        WithLp.toLp 2 (prftpsGdTraj Abar grad η x₀ t) -
          WithLp.toLp 2 (fun _ : V ↦ xstar) = 0 :=
      PiLp.ext fun _ ↦ Subsingleton.elim _ _
    simp [hzero]
  · obtain ⟨u, ⟨_, huA, hu_sum⟩, _⟩ :=
      existsUnique_left_perron_eigenvector hA hprim.isIrreducible
    obtain ⟨_, C, σ_A, hC_unit, hσ_A, hM_contract⟩ :=
      exists_similarity_contraction_norm hA hprim huA hu_sum
    set n : ℝ := (Fintype.card V : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    set M : Matrix V V ℝ := Abar - n⁻¹ • Matrix.of fun (_ j : V) ↦ u j
    obtain ⟨Cinv, hC_inv_mul⟩ := hC_unit.exists_left_inv
    set q : ℝ := ‖Matrix.kronIdCLM (E := E) Cinv‖
    have hq_nonneg : 0 ≤ q := norm_nonneg _
    have hnorm_le_q : ∀ y : PiLp 2 fun _ : V ↦ E, ‖y‖ ≤ q * ‖Matrix.kronIdMap C y‖ := by
      intro y
      have hy : Matrix.kronIdCLM (E := E) Cinv (Matrix.kronIdMap C y) = y := by
        rw [Matrix.kronIdCLM_apply, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
          hC_inv_mul, Matrix.kronIdMap_id, LinearMap.id_apply]
      calc
        ‖y‖ = ‖Matrix.kronIdCLM (E := E) Cinv (Matrix.kronIdMap C y)‖ := by rw [hy]
        _ ≤ q * ‖Matrix.kronIdMap C y‖ := (Matrix.kronIdCLM (E := E) Cinv).le_opNorm _
    set x : ℕ → V → E := prftpsGdTraj Abar grad η x₀
    set xbar : ℕ → E := fun t ↦ n⁻¹ • ∑ i : V, u i • x t i
    set ybar : ℕ → E := fun t ↦ n⁻¹ • ∑ i : V, grad i (x t i)
    set F_avg : E → ℝ := fun z ↦ n⁻¹ • ∑ i : V, f i z
    set g : E → E := fun z ↦ n⁻¹ • ∑ i : V, grad i z
    set e : ℕ → PiLp 2 fun _ : V ↦ E := fun t ↦ WithLp.toLp 2 fun i : V ↦ x t i - xbar t
    have hxbar_step : ∀ t : ℕ, xbar (t + 1) = xbar t - η • ybar t := by
      intro t
      have huA_entry : ∀ j : V, ∑ i : V, u i * Abar i j = u j := fun j ↦ congrFun huA j
      have hu_sum' : ∑ i : V, u i = n := by simpa [dotProduct] using hu_sum
      have h1 : ∑ i : V, u i • ∑ j : V, Abar i j • x t j = ∑ j : V, u j • x t j := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, huA_entry j]
      have h2 : n⁻¹ • ∑ i : V, u i • (η • ybar t) = η • ybar t := by
        rw [← Finset.sum_smul, hu_sum', smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
      simp only [xbar, x, prftpsGdTraj_succ, prftpsGdStep_def, ybar, smul_sub,
        Finset.sum_sub_distrib]
      rw [h1, h2]
    have he_step : ∀ t : ℕ, e (t + 1) = Matrix.kronIdMap M (e t) := by
      intro t
      ext i
      have hrow : ∑ j : V, Abar i j = 1 := Matrix.sum_row_of_mem_rowStochastic hA i
      have hu_sum' : ∑ j : V, u j = n := by simpa [dotProduct] using hu_sum
      have hLHS : e (t + 1) i = (∑ j : V, Abar i j • x t j) - xbar t := by
        simp only [e, x, prftpsGdTraj_succ, prftpsGdStep_def, ybar, hxbar_step t]
        abel
      have hRHS : Matrix.kronIdMap M (e t) i = (∑ j : V, Abar i j • x t j) - xbar t := by
        rw [Matrix.kronIdMap_apply]
        have hterm : ∀ j : V, M i j • e t j =
            Abar i j • x t j - Abar i j • xbar t - (n⁻¹ * u j) • x t j +
              (n⁻¹ * u j) • xbar t := by
          intro j
          simp only [e, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
            smul_eq_mul, sub_smul, smul_sub]
          abel
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ j : V, Abar i j • xbar t = xbar t := by
          rw [← Finset.sum_smul, hrow, one_smul]
        have hs2 : ∑ j : V, (n⁻¹ * u j) • x t j = xbar t := by
          simp only [mul_smul, ← Finset.smul_sum]
          rfl
        have hs3 : ∑ j : V, (n⁻¹ * u j) • xbar t = xbar t := by
          rw [← Finset.sum_smul, ← Finset.mul_sum, hu_sum', inv_mul_cancel₀ hn_pos.ne', one_smul]
        rw [hs1, hs2, hs3]
        abel
      rw [hLHS, hRHS]
    have hF_conv : StrongConvexOn Set.univ μ F_avg := strongConvexOn_avg hconv
    have hF_smooth : TauCeti.HasLipschitzGrad L F_avg g := hasLipschitzGrad_avg hL hsmooth
    have hg_xstar : g xstar = 0 := by simp [g, hxstar]
    have hμL_pos : 0 < μ + L := add_pos hμ hL
    have hη_le : η ≤ 2 / (μ + L) := hη.le.trans (by gcongr; norm_num)
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hμ_le_L : μ ≤ L := (hconv i₀).le_of_hasLipschitzGrad (hsmooth i₀)
    have hη_mul_lt : η * (μ + L) < 1 := (lt_div_iff₀ hμL_pos).mp hη
    have hημ_pos : 0 < η * μ := mul_pos hη0 hμ
    have hημ_lt : η * μ < 1 := by nlinarith
    set α₁ : ℝ := 1 - η * μ
    have hα₁_pos : 0 < α₁ := sub_pos.mpr hημ_lt
    have hα₁_lt : α₁ < 1 := sub_lt_self 1 hημ_pos
    set β : ℝ := η * q * L / Real.sqrt n
    have hβ_nonneg : 0 ≤ β := by positivity
    have ha_step : ∀ t : ℕ,
        ‖xbar (t + 1) - xstar‖ ≤ α₁ * ‖xbar t - xstar‖ + β * ‖Matrix.kronIdMap C (e t)‖ := by
      intro t
      have hsplit : xbar (t + 1) - xstar =
          ((xbar t - η • g (xbar t)) - (xstar - η • g xstar)) - η • (ybar t - g (xbar t)) := by
        rw [hxbar_step t, hg_xstar, smul_zero, sub_zero]
        simp only [smul_sub]
        abel
      have hgrad_step :
          ‖(xbar t - η • g (xbar t)) - (xstar - η • g xstar)‖ ≤ α₁ * ‖xbar t - xstar‖ := by
        have h :=
          TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
            hμ hL hF_conv hF_smooth hη0.le hη_le (xbar t) xstar
        simpa [α₁, mul_comm η μ] using h
      have hybar_diff : ‖ybar t - g (xbar t)‖ ≤ (L / Real.sqrt n) * ‖e t‖ := by
        have heq : ybar t - g (xbar t) =
            n⁻¹ • ∑ i : V, (grad i (x t i) - grad i (xbar t)) := by
          simp only [ybar, g, ← smul_sub, ← Finset.sum_sub_distrib]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        have hsum_le : ∑ i : V, ‖grad i (x t i) - grad i (xbar t)‖ ≤
            L * (Real.sqrt n * ‖e t‖) := by
          calc
            ∑ i : V, ‖grad i (x t i) - grad i (xbar t)‖
              ≤ ∑ i : V, L * ‖x t i - xbar t‖ :=
                Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz (x t i) (xbar t)
            _ = L * ∑ i : V, ‖e t i‖ := by simp [e, Finset.mul_sum]
            _ ≤ L * (Real.sqrt n * ‖e t‖) :=
                mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_card_mul_norm (e t)) hL.le
        calc
          n⁻¹ * ‖∑ i : V, (grad i (x t i) - grad i (xbar t))‖
            ≤ n⁻¹ * ∑ i : V, ‖grad i (x t i) - grad i (xbar t)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
          _ ≤ n⁻¹ * (L * (Real.sqrt n * ‖e t‖)) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
          _ = (L / Real.sqrt n) * ‖e t‖ := by
              have hinv : n⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
                apply mul_right_cancel₀ hsqrt_pos.ne'
                rw [inv_mul_cancel₀ hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le,
                  inv_mul_cancel₀ hn_pos.ne']
              calc
                n⁻¹ * (L * (Real.sqrt n * ‖e t‖))
                  = (n⁻¹ * Real.sqrt n) * (L * ‖e t‖) := by ring
                _ = (Real.sqrt n)⁻¹ * (L * ‖e t‖) := by rw [hinv]
                _ = (L / Real.sqrt n) * ‖e t‖ := by rw [div_eq_mul_inv]; ring
      have heta_diff : η * ‖ybar t - g (xbar t)‖ ≤ β * ‖Matrix.kronIdMap C (e t)‖ := by
        calc
          η * ‖ybar t - g (xbar t)‖
            ≤ η * ((L / Real.sqrt n) * ‖e t‖) := mul_le_mul_of_nonneg_left hybar_diff hη0.le
          _ ≤ η * ((L / Real.sqrt n) * (q * ‖Matrix.kronIdMap C (e t)‖)) := by
              gcongr
              exact hnorm_le_q (e t)
          _ = β * ‖Matrix.kronIdMap C (e t)‖ := by simp only [β]; ring
      calc
        ‖xbar (t + 1) - xstar‖
          ≤ ‖(xbar t - η • g (xbar t)) - (xstar - η • g xstar)‖ +
              ‖η • (ybar t - g (xbar t))‖ := by
            rw [hsplit]
            exact norm_sub_le _ _
        _ = ‖(xbar t - η • g (xbar t)) - (xstar - η • g xstar)‖ +
              η * ‖ybar t - g (xbar t)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη0.le]
        _ ≤ α₁ * ‖xbar t - xstar‖ + β * ‖Matrix.kronIdMap C (e t)‖ :=
            add_le_add hgrad_step heta_diff
    have hb_step :
        ∀ t : ℕ, ‖Matrix.kronIdMap C (e (t + 1))‖ ≤ σ_A * ‖Matrix.kronIdMap C (e t)‖ := by
      intro t
      rw [he_step t]
      exact hM_contract (e t)
    obtain ⟨K, ρ, hK_ge_one, hρ, hlyap⟩ := coupled_triangle_bound
      (a := fun t ↦ ‖xbar t - xstar‖) (b := fun t ↦ ‖Matrix.kronIdMap C (e t)‖)
      hα₁_pos hα₁_lt hσ_A.2 hβ_nonneg
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha_step hb_step
    set M₀ : ℝ := max (Real.sqrt n) q
    have hM₀_nonneg : 0 ≤ M₀ := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
    set Φ₀ : ℝ := ‖xbar 0 - xstar‖ + K * ‖Matrix.kronIdMap C (e 0)‖
    have hΦ₀_nonneg : 0 ≤ Φ₀ := by positivity
    refine ⟨M₀ * Φ₀, ρ, mul_nonneg hM₀_nonneg hΦ₀_nonneg, hρ, fun t ↦ ?_⟩
    have hvec_split :
        WithLp.toLp 2 (x t) - WithLp.toLp 2 (fun _ : V ↦ xstar) =
          e t + WithLp.toLp 2 (fun _ : V ↦ xbar t - xstar) := by
      ext i
      simp [e]
    calc
      ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (fun _ : V ↦ xstar)‖
        ≤ ‖e t‖ + ‖WithLp.toLp 2 (fun _ : V ↦ xbar t - xstar)‖ := by
          rw [hvec_split]
          exact norm_add_le _ _
      _ ≤ q * ‖Matrix.kronIdMap C (e t)‖ + Real.sqrt n * ‖xbar t - xstar‖ :=
          add_le_add (hnorm_le_q (e t)) (norm_piLp_const_le (xbar t - xstar))
      _ ≤ M₀ * (‖xbar t - xstar‖ + K * ‖Matrix.kronIdMap C (e t)‖) := by
          have h1 : Real.sqrt n * ‖xbar t - xstar‖ ≤ M₀ * ‖xbar t - xstar‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          have h2 : q * ‖Matrix.kronIdMap C (e t)‖ ≤ M₀ * (K * ‖Matrix.kronIdMap C (e t)‖) := by
            calc
              q * ‖Matrix.kronIdMap C (e t)‖
                ≤ M₀ * ‖Matrix.kronIdMap C (e t)‖ :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
              _ = M₀ * (1 * ‖Matrix.kronIdMap C (e t)‖) := by ring
              _ ≤ M₀ * (K * ‖Matrix.kronIdMap C (e t)‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hK_ge_one (norm_nonneg _)) hM₀_nonneg
          linarith
      _ ≤ M₀ * (Φ₀ * ρ ^ t) := mul_le_mul_of_nonneg_left (hlyap t) hM₀_nonneg
      _ = (M₀ * Φ₀) * ρ ^ t := by ring

/-- When `Algorithm 1` (`prftpsPolyAvg`) delivers the exact network-average gradient at every
optimization round `t`, the coupled `Algorithm 2` trajectory `prftpsGdCoupledTraj` coincides
identically with `prftpsGdTraj`. -/
theorem prftpsGdCoupledTraj_eq_prftpsGdTraj_of_polyAvg {V : Type*} [Fintype V] [DecidableEq V]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E)
    (havg : ∀ (t : ℕ) (i : V),
      prftpsPolyAvg G (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) i (prftpsPairReducedPoly G i) =
        ((Fintype.card V : ℝ))⁻¹ •
          ∑ j : V, grad j (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t j))
    (t : ℕ) :
    prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t = prftpsGdTraj Abar grad η x₀ t := by
  induction t with
  | zero => rw [prftpsGdCoupledTraj_zero, prftpsGdTraj_zero]
  | succ t ih =>
    ext i
    rw [prftpsGdCoupledTraj_succ, prftpsGdTraj_succ, prftpsGdCoupledStep_def, prftpsGdStep_def,
      havg t i, ih]

/-- On a loopless strongly connected digraph `G`, whenever each round `t` uses admissible step-`0`
weights `(p₀ t, aβα₀ t)` and an admissible initial decomposition `(xα₀ t, xβ₀ t)` of the round-`t`
local gradients `grad j (x_j(t))`, the coupled `Algorithm 2` trajectory `prftpsGdCoupledTraj`
coincides identically with `prftpsGdTraj`. -/
theorem prftpsGdCoupledTraj_eq_prftpsGdTraj {V : Type*} [Fintype V] [DecidableEq V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    (Abar : Matrix V V ℝ) (grad : V → E → E) (η : ℝ)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E)
    (hw : ∀ t : ℕ, IsZeroStepWeight G (p₀ t) (aβα₀ t))
    (hinit : ∀ t : ℕ,
      IsDecompInit (fun j : V ↦ grad j (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t j))
        (xα₀ t) (xβ₀ t))
    (t : ℕ) :
    prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t = prftpsGdTraj Abar grad η x₀ t :=
  prftpsGdCoupledTraj_eq_prftpsGdTraj_of_polyAvg G Abar grad η p₀ aβα₀ xα₀ xβ₀ x₀
    (fun s i ↦ prftpsPolyAvg_eq_average hloop hconn (hw s) (hinit s) i) t

/-- **Combined Theorem 1(1) + Theorem 1(2)**: on any real inner product space `E`,
linear convergence of the coupled PrFTPS-GD trajectory `prftpsGdCoupledTraj` (`Algorithm 2`) to
the consensus global minimizer `1 ⊗ xstar` under admissible step-`0` weights and gradient
decompositions at each round `t`. -/
theorem prftpsGd_coupled_linear_convergence {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V)
    (hprim : Abar.IsPrimitive) {f : V → E → ℝ} {grad : V → E → E} {μ L η : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i))
    {xstar : E} (hxstar : ∑ i : V, grad i xstar = 0)
    (hη0 : 0 < η) (hη : η < 1 / (μ + L))
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (x₀ : V → E)
    (hw : ∀ t : ℕ, IsZeroStepWeight G (p₀ t) (aβα₀ t))
    (hinit : ∀ t : ℕ,
      IsDecompInit (fun j : V ↦ grad j (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t j))
        (xα₀ t) (xβ₀ t)) :
    ∃ (C₀ ρ : ℝ), 0 ≤ C₀ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ t : ℕ,
        ‖WithLp.toLp 2 (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t) -
          WithLp.toLp 2 (fun _ : V ↦ xstar)‖ ≤ C₀ * ρ ^ t := by
  obtain ⟨C₀, ρ, hC₀, hρ, hbound⟩ :=
    prftpsGd_linear_convergence hA hprim hμ hL hconv hsmooth hxstar hη0 hη x₀
  refine ⟨C₀, ρ, hC₀, hρ, fun t ↦ ?_⟩
  rw [prftpsGdCoupledTraj_eq_prftpsGdTraj hloop hconn Abar grad η p₀ aβα₀ xα₀ xβ₀ x₀ hw hinit t]
  exact hbound t

/-- Full end-to-end **Theorem 1** (`Algorithm 1` + `Algorithm 2` on `ℝ^p`): at round `t = 0`, each
node `i` recovers `p_hat i = ∑ k, C (β i k) * X ^ k.val` from its full-rank `D_i × D_i` Hankel
matrix (in some coordinate `r i : Fin p`) and monic kernel `β i`, and reuses `p_hat i` across all
rounds `t ≥ 0` (`Algorithm 1` Else branch). The resulting trajectory converges linearly to
`1 ⊗ xstar`. -/
theorem prftpsGd_hankel_coupled_linear_convergence {p : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (hloop : G.IsLoopless) (hconn : G.IsStronglyConnected)
    {Abar : Matrix V V ℝ} (hA : Abar ∈ Matrix.rowStochastic ℝ V) (hprim : Abar.IsPrimitive)
    {f : V → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : V → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {μ L η : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i : V, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : V, TauCeti.HasLipschitzGrad L (f i) (grad i))
    {xstar : EuclideanSpace ℝ (Fin p)} (hxstar : ∑ i : V, grad i xstar = 0)
    (hη0 : 0 < η) (hη : η < 1 / (μ + L))
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ)
    (xα₀ xβ₀ : ℕ → V → EuclideanSpace ℝ (Fin p))
    (x₀ : V → EuclideanSpace ℝ (Fin p))
    (r : V → Fin p)
    {β : ∀ i : V, Fin (prftpsDegree G i + 1) → ℝ}
    (hunit : ∀ i : V,
      IsUnit (prftpsHankel G (p₀ 0) (aβα₀ 0) (fun u ↦ xα₀ 0 u (r i)) (fun u ↦ xβ₀ 0 u (r i))
        i (prftpsDegree G i)))
    (hker : ∀ i : V,
      prftpsHankel G (p₀ 0) (aβα₀ 0) (fun u ↦ xα₀ 0 u (r i)) (fun u ↦ xβ₀ 0 u (r i))
        i (prftpsDegree G i + 1) *ᵥ β i = 0)
    (hmonic : ∀ i : V, β i ⟨prftpsDegree G i, Nat.lt_succ_self _⟩ = 1)
    (hw : ∀ t : ℕ, IsZeroStepWeight G (p₀ t) (aβα₀ t))
    (hinit : ∀ t : ℕ,
      let p_hat : V → ℝ[X] := fun i ↦
        ∑ k : Fin (prftpsDegree G i + 1), Polynomial.C (β i k) * Polynomial.X ^ k.val
      let x_hankel : ℕ → V → EuclideanSpace ℝ (Fin p) :=
        Nat.rec x₀ fun s prev i ↦
          (∑ j : V, Abar i j • prev j) -
            η • prftpsPolyAvg G (p₀ s) (aβα₀ s) (xα₀ s) (xβ₀ s) i (p_hat i)
      IsDecompInit (fun j : V ↦ grad j (x_hankel t j)) (xα₀ t) (xβ₀ t)) :
    let p_hat : V → ℝ[X] := fun i ↦
      ∑ k : Fin (prftpsDegree G i + 1), Polynomial.C (β i k) * Polynomial.X ^ k.val
    let x_hankel : ℕ → V → EuclideanSpace ℝ (Fin p) :=
      Nat.rec x₀ fun s prev i ↦
        (∑ j : V, Abar i j • prev j) -
          η • prftpsPolyAvg G (p₀ s) (aβα₀ s) (xα₀ s) (xβ₀ s) i (p_hat i)
    (∀ i : V, p_hat i = prftpsPairReducedPoly G i) ∧
      ∃ (C₀ ρ : ℝ), 0 ≤ C₀ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ t : ℕ,
          ‖WithLp.toLp 2 (x_hankel t) -
            WithLp.toLp 2 (fun _ : V ↦ xstar)‖ ≤ C₀ * ρ ^ t := by
  intro p_hat x_hankel
  have hp_hat : ∀ i : V, p_hat i = prftpsPairReducedPoly G i := fun i ↦
    eq_prftpsPairReducedPoly_of_hankel_ker hloop hconn (hunit i) (hker i) (hmonic i)
  refine ⟨hp_hat, ?_⟩
  have hx_eq :
      ∀ t : ℕ, x_hankel t = prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t := by
    intro t
    induction t with
    | zero => rw [prftpsGdCoupledTraj_zero]; rfl
    | succ t ih =>
      funext i
      rw [prftpsGdCoupledTraj_succ, prftpsGdCoupledStep_def, ← ih]
      dsimp only [x_hankel]
      rw [hp_hat i]
  have hinit' : ∀ t : ℕ,
      IsDecompInit (fun j : V ↦ grad j (prftpsGdCoupledTraj G Abar η p₀ aβα₀ xα₀ xβ₀ x₀ t j))
        (xα₀ t) (xβ₀ t) := by
    intro t
    have ht : IsDecompInit (fun j : V ↦ grad j (x_hankel t j)) (xα₀ t) (xβ₀ t) := hinit t
    rw [hx_eq t] at ht
    exact ht
  obtain ⟨C₀, ρ, hC₀, hρ, hbound⟩ :=
    prftpsGd_coupled_linear_convergence hloop hconn hA hprim hμ hL hconv hsmooth
      hxstar hη0 hη p₀ aβα₀ xα₀ xβ₀ x₀ hw hinit'
  refine ⟨C₀, ρ, hC₀, hρ, fun t ↦ ?_⟩
  rw [hx_eq t]
  exact hbound t

end LinearConvergence

/-! ### 3. Section IV `n = 5, p = 3` Distributed Least-Squares Witness (`\eqref{pro2}`) -/

section SectionIVWitness

/-- Directed `5`-cycle communication topology (`n = 5`) from Section IV (`\eqref{pro2}`). -/
def simDigraphFive : Digraph (Fin 5) where
  Adj u v := v = u + 1

theorem simDigraphFive_adj_iff (u v : Fin 5) : simDigraphFive.Adj u v ↔ v = u + 1 :=
  Iff.rfl

theorem simDigraphFive_isLoopless : simDigraphFive.IsLoopless := by
  intro u h
  fin_cases u <;> simp [simDigraphFive] at h

theorem simDigraphFive_isStronglyConnected : simDigraphFive.IsStronglyConnected := by
  intro u v
  fin_cases u <;> fin_cases v <;> dsimp <;>
    repeat' first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head (rfl : simDigraphFive.Adj _ _) ?_

/-- Lazy-cycle row-stochastic mixing matrix `(1/2) I_5 + (1/2) P_cycle` on `simDigraphFive`. -/
noncomputable def simMixMatrixFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 / 2 else if j + 1 = i then 1 / 2 else 0

theorem simMixMatrixFive_isDigraphRowStochastic :
    IsDigraphRowStochastic simDigraphFive simMixMatrixFive := by
  refine isDigraphRowStochastic_iff.mpr ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [simMixMatrixFive]
  · intro i
    fin_cases i <;> norm_num [simMixMatrixFive, Fin.sum_univ_five]
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp [simMixMatrixFive, simDigraphFive] at hne ⊢

theorem simMixMatrixFive_isPrimitive : simMixMatrixFive.IsPrimitive := by
  refine simMixMatrixFive_isDigraphRowStochastic.isPrimitive simDigraphFive_isStronglyConnected
    (fun i ↦ ?_) (fun i j hadj ↦ ?_)
  · fin_cases i <;> norm_num [simMixMatrixFive]
  · fin_cases i <;> fin_cases j <;> simp [simDigraphFive, simMixMatrixFive] at hadj ⊢

/-- Distinct balanced measurement vectors `b_i ∈ ℝ^3` (`∑ i, b_i = 0`) for the `n = 5, p = 3`
distributed least-squares problem (`\eqref{pro2}`). -/
noncomputable def simTargetFive (i : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 <| match i with
    | 0 => ![1, 0, 0]
    | 1 => ![-1, 0, 0]
    | 2 => ![0, 1, 0]
    | 3 => ![0, -1, 0]
    | 4 => ![0, 0, 0]

theorem sum_simTargetFive_eq_zero : ∑ i : Fin 5, simTargetFive i = 0 := by
  ext k
  fin_cases k <;> norm_num [simTargetFive, Fin.sum_univ_five]

/-- Local quadratic least-squares cost `f_i(x) = ‖I_3 x - b_i‖^2` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def simLeastSquaresObj (i : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x - simTargetFive i‖ ^ 2

/-- Exact gradient `∇f_i(x) = 2 (x - b_i)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def simLeastSquaresGrad (i : Fin 5) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • (x - simTargetFive i)

theorem strongConvexOn_simLeastSquaresObj (i : Fin 5) :
    StrongConvexOn Set.univ (2 : ℝ) (simLeastSquaresObj i) := by
  rw [strongConvexOn_iff_convex]
  have hlin : ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (-2 : ℝ) * ⟪simTargetFive i, x⟫ + ‖simTargetFive i‖ ^ 2) := by
    have h0 : ConvexOn ℝ Set.univ
        ((-fun x : EuclideanSpace ℝ (Fin 3) ↦
            (2 : ℝ) • (innerSL ℝ (simTargetFive i)).toLinearMap x) +
          fun _ : EuclideanSpace ℝ (Fin 3) ↦ ‖simTargetFive i‖ ^ 2) :=
      (((innerSL ℝ (simTargetFive i)).toLinearMap.concaveOn convex_univ).smul
        (by norm_num : (0 : ℝ) ≤ 2)).neg.add_const (‖simTargetFive i‖ ^ 2)
    refine h0.congr fun x _ ↦ ?_
    simp [smul_eq_mul]
  refine hlin.congr fun x _ ↦ ?_
  simp only [simLeastSquaresObj, norm_sub_sq_real, real_inner_comm x (simTargetFive i)]
  ring

theorem hasLipschitzGrad_simLeastSquaresObj (i : Fin 5) :
    TauCeti.HasLipschitzGrad (2 : ℝ) (simLeastSquaresObj i) (simLeastSquaresGrad i) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - simTargetFive i)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      (hasFDerivAt_id x).sub_const (simTargetFive i)
    have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - simTargetFive i)) (x - simTargetFive i) := by
      convert (hasStrictFDerivAt_norm_sq (x - simTargetFive i)).hasFDerivAt using 1
      ext v
      simp [nsmul_eq_mul]
    have hcomp : HasFDerivAt (simLeastSquaresObj i)
        (((2 : ℝ) • innerSL ℝ (x - simTargetFive i)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x := by
      change HasFDerivAt ((fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2) ∘
        fun z : EuclideanSpace ℝ (Fin 3) ↦ z - simTargetFive i) _ x
      exact hnorm.comp x hsub
    refine hcomp.congr_fderiv ?_
    ext v
    simp [simLeastSquaresGrad]
  · simp only [simLeastSquaresGrad, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact le_rfl

private lemma isZeroStepWeight_pushSumMatrix {V : Type*} [Fintype V]
    {G : Digraph V} (hloop : G.IsLoopless) :
    IsZeroStepWeight G (pushSumMatrix G) (0 : V → ℝ) := by
  classical
  rw [isZeroStepWeight_iff]
  refine ⟨fun i j hadj hne ↦ ?_, fun i ↦ ?_⟩
  · simp only [pushSumMatrix_apply, pushSumWeight_apply]
    exact ite_eq_right_iff.mpr fun hor ↦ (hor.elim (fun h ↦ hne h.symm) hadj).elim
  · simp only [pushSumMatrix_apply, pushSumWeight_apply, Pi.zero_apply, add_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilter :
        Finset.univ.filter (fun j : V ↦ j = i ∨ G.Adj i j) =
          insert i (Finset.univ.filter (fun j : V ↦ G.Adj i j)) := by
      ext j
      simp [Finset.mem_filter, Finset.mem_insert]
    have hi_notMem : i ∉ Finset.univ.filter (fun j : V ↦ G.Adj i j) := by
      simp [hloop.not_adj_self i]
    rw [hfilter, Finset.card_insert_of_notMem hi_notMem, ← Digraph.outDegree_eq_card_filter]
    have hcast : ((G.outDegree i + 1 : ℕ) : ℝ) = ((1 + G.outDegree i : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_comm (G.outDegree i) 1
    rw [hcast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- **Section IV Joint Non-Vacuity Witness** (`\eqref{pro2}`, L490–L495): on the `n = 5` directed
cycle with `p = 3`, stepsize `η = 0.1`, and `2`-strongly convex `2`-smooth distributed least-squares
costs `f_i(x) = ‖x - b_i‖^2`, all hypotheses of `Problem (1)` and `Theorem 1` are jointly
inhabited — including global optimality of `xstar = 0`, admissible step-`0` weights and gradient
decompositions, and linear convergence of both `prftpsGdTraj` and the coupled `Algorithm 2`
trajectory `prftpsGdCoupledTraj` to `0`. -/
theorem section_iv_least_squares_witness (x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    simDigraphFive.IsLoopless ∧
      simDigraphFive.IsStronglyConnected ∧
      IsDigraphRowStochastic simDigraphFive simMixMatrixFive ∧
      simMixMatrixFive.IsPrimitive ∧
      (∀ i : Fin 5, StrongConvexOn Set.univ (2 : ℝ) (simLeastSquaresObj i)) ∧
      (∀ i : Fin 5, TauCeti.HasLipschitzGrad (2 : ℝ) (simLeastSquaresObj i)
        (simLeastSquaresGrad i)) ∧
      (∑ i : Fin 5, simLeastSquaresGrad i 0 = 0) ∧
      IsMinOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 5 : ℝ) * ∑ i : Fin 5, simLeastSquaresObj i x)
        Set.univ 0 ∧
      (0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 / ((2 : ℝ) + 2)) ∧
      (∃ (C₀ ρ : ℝ), 0 ≤ C₀ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ t : ℕ,
          ‖WithLp.toLp 2 (prftpsGdTraj simMixMatrixFive simLeastSquaresGrad (1 / 10 : ℝ) x₀ t) -
            WithLp.toLp 2 (fun _ : Fin 5 ↦ (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ C₀ * ρ ^ t) ∧
      ∃ (p₀ : ℕ → Matrix (Fin 5) (Fin 5) ℝ) (aβα₀ : ℕ → Fin 5 → ℝ)
        (xα₀ xβ₀ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3)),
        (∀ t : ℕ, IsZeroStepWeight simDigraphFive (p₀ t) (aβα₀ t)) ∧
        (∀ t : ℕ,
          IsDecompInit
            (fun j : Fin 5 ↦
              simLeastSquaresGrad j
                (prftpsGdCoupledTraj simDigraphFive simMixMatrixFive (1 / 10 : ℝ)
                  p₀ aβα₀ xα₀ xβ₀ x₀ t j))
            (xα₀ t) (xβ₀ t)) ∧
        ∃ (C₀ ρ : ℝ), 0 ≤ C₀ ∧ ρ ∈ Set.Ico (0 : ℝ) 1 ∧
          ∀ t : ℕ,
            ‖WithLp.toLp 2
                (prftpsGdCoupledTraj simDigraphFive simMixMatrixFive (1 / 10 : ℝ)
                  p₀ aβα₀ xα₀ xβ₀ x₀ t) -
              WithLp.toLp 2 (fun _ : Fin 5 ↦ (0 : EuclideanSpace ℝ (Fin 3)))‖ ≤ C₀ * ρ ^ t := by
  have hA_sto : simMixMatrixFive ∈ Matrix.rowStochastic ℝ (Fin 5) :=
    (isDigraphRowStochastic_iff.mp simMixMatrixFive_isDigraphRowStochastic).1
  have hsum_grad : ∑ i : Fin 5, simLeastSquaresGrad i 0 = 0 := by
    simp only [simLeastSquaresGrad, zero_sub, smul_neg, Finset.sum_neg_distrib,
      ← Finset.smul_sum, sum_simTargetFive_eq_zero, smul_zero, neg_zero]
  have hmin_sum : IsMinOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 5, simLeastSquaresObj i x)
      Set.univ 0 :=
    (isMinOn_sum_iff_sum_grad_eq_zero (by norm_num) (by norm_num)
      strongConvexOn_simLeastSquaresObj hasLipschitzGrad_simLeastSquaresObj 0).mpr hsum_grad
  have hmin_avg :
      IsMinOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 5 : ℝ) * ∑ i : Fin 5, simLeastSquaresObj i x)
        Set.univ 0 := fun y hy ↦
    mul_le_mul_of_nonneg_left (hmin_sum hy) (by norm_num)
  have hη_bounds : 0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 / ((2 : ℝ) + 2) := by norm_num
  have htraj_conv :=
    prftpsGd_linear_convergence hA_sto simMixMatrixFive_isPrimitive (by norm_num) (by norm_num)
      strongConvexOn_simLeastSquaresObj hasLipschitzGrad_simLeastSquaresObj
      hsum_grad hη_bounds.1 hη_bounds.2 x₀
  let x_ref : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    prftpsGdTraj simMixMatrixFive simLeastSquaresGrad (1 / 10 : ℝ) x₀
  let p₀ : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun _ ↦ pushSumMatrix simDigraphFive
  let aβα₀ : ℕ → Fin 5 → ℝ := fun _ _ ↦ 0
  let xα₀ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    fun t i ↦ simLeastSquaresGrad i (x_ref t i)
  let xβ₀ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    fun t i ↦ simLeastSquaresGrad i (x_ref t i)
  have hw : ∀ t : ℕ, IsZeroStepWeight simDigraphFive (p₀ t) (aβα₀ t) := fun _ ↦
    isZeroStepWeight_pushSumMatrix simDigraphFive_isLoopless
  have hinit_ref :
      ∀ t : ℕ, IsDecompInit (fun j : Fin 5 ↦ simLeastSquaresGrad j (x_ref t j)) (xα₀ t) (xβ₀ t) :=
    fun t ↦ isDecompInit_iff.mpr fun j ↦ (two_smul ℝ (simLeastSquaresGrad j (x_ref t j))).symm
  have hcoupled_eq :
      ∀ t : ℕ,
        prftpsGdCoupledTraj simDigraphFive simMixMatrixFive (1 / 10 : ℝ)
          p₀ aβα₀ xα₀ xβ₀ x₀ t = x_ref t := by
    intro t
    induction t with
    | zero =>
      dsimp only [x_ref]
      rw [prftpsGdCoupledTraj_zero, prftpsGdTraj_zero]
    | succ t ih =>
      funext i
      rw [prftpsGdCoupledTraj_succ, prftpsGdCoupledStep_def, ih,
        prftpsPolyAvg_eq_average simDigraphFive_isLoopless simDigraphFive_isStronglyConnected
          (hw t) (hinit_ref t) i]
      dsimp only [x_ref]
      rw [prftpsGdTraj_succ, prftpsGdStep_def]
  have hinit :
      ∀ t : ℕ,
        IsDecompInit
          (fun j : Fin 5 ↦
            simLeastSquaresGrad j
              (prftpsGdCoupledTraj simDigraphFive simMixMatrixFive (1 / 10 : ℝ)
                p₀ aβα₀ xα₀ xβ₀ x₀ t j))
          (xα₀ t) (xβ₀ t) := by
    intro t
    simpa only [hcoupled_eq t] using hinit_ref t
  have hcoupled_conv :=
    prftpsGd_coupled_linear_convergence simDigraphFive_isLoopless simDigraphFive_isStronglyConnected
      hA_sto simMixMatrixFive_isPrimitive (by norm_num) (by norm_num)
      strongConvexOn_simLeastSquaresObj hasLipschitzGrad_simLeastSquaresObj
      hsum_grad hη_bounds.1 hη_bounds.2 p₀ aβα₀ xα₀ xβ₀ x₀ hw hinit
  exact ⟨simDigraphFive_isLoopless,
    simDigraphFive_isStronglyConnected,
    simMixMatrixFive_isDigraphRowStochastic,
    simMixMatrixFive_isPrimitive,
    strongConvexOn_simLeastSquaresObj,
    hasLipschitzGrad_simLeastSquaresObj,
    hsum_grad,
    hmin_avg,
    hη_bounds,
    htraj_conv,
    ⟨p₀, aβα₀, xα₀, xβ₀, hw, hinit, hcoupled_conv⟩⟩

end SectionIVWitness

end Papers.arxiv_2305_15202
