/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Toward a certified
   greedy Loewner framework with minimal sampling", arXiv:2303.01015v3,
   https://arxiv.org/abs/2303.01015v3, DOI: https://doi.org/10.1007/s10444-023-10091-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2303_01015.BarycentricTransfer

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Non-Intrusive State Residual Equivalence, Output Error Factorization, and Arrowhead Minima

This module develops the non-intrusive frequency-domain error indicator and surrogate residual/error
factorization theory for interpolatory barycentric rational model order reduction of descriptor
linear time-invariant systems:

1. **Mixed Frobenius–spectral norm submultiplicativity**:
   `frobenius_norm_mul_le_l2_opNorm_mul` and `frobenius_norm_mul_le_mul_l2_opNorm` over
   `[RCLike 𝕜]`.
2. **State residual equivalence**:
   `barycentricStateSurrogate`, `barycentricStateDefect`, `stateResidualFactor`,
   $Q(z) r(\widetilde{G}, z) = \widetilde{B}$, $\rho(\widetilde{G}, z) = \gamma |Q(z)|^{-1}$,
   support vanishing, and extension to interpolating type $[S - 1 / S - 1]$ matrix polynomial
   quotients.
3. **Greedy next-point optimization equivalence and condition-number state error bound**:
   equivalence between maximizing $\rho(\widetilde{G}, z)$ and minimizing $|Q(z)|$ over continuous
   domains and finite grids, plus the Euclidean condition-number bound
   $\|\widetilde{G}(z) - G(z)\|_F / \|G(z)\|_F \le \gamma \mathcal{K}(zE - A) |Q(z)|^{-1}$.
4. **Output relative error factorization and spectral-norm amplification bound**:
   `barycentricOutputSurrogate`, $\widetilde{H}(z) = C \widetilde{G}(z)$,
   `outputConditionFactor` ($\Delta(z)$), $\varepsilon(\widetilde{H}, z) = \Delta(z)|Q(z)|^{-1}$,
   and $\Delta(z) \le \|C\|_F \|\widetilde{B}\|_F \|(zE - A)^{-1}\|_\star / (\|H(z)\|_F + \delta)$.
5. **Arrowhead generalized eigenvalue characterization of denominator roots**:
   4-way equivalence between zeros of `Complex.barycentricDen` off `Set.range z_nodes`, roots of
   `Complex.barycentricDenPoly`, vanishing arrowhead pencil determinant, and nonzero generalized
   eigenvectors of `(Complex.arrowheadMatrix, Complex.arrowheadMassMatrix)`.

## Main declarations

All local declarations live in `namespace Papers.arxiv_2303_01015`:

* `frobenius_norm_mul_le_l2_opNorm_mul`, `frobenius_norm_mul_le_mul_l2_opNorm`.
* `barycentricStateSurrogate`, `barycentricStateDefect`, `barycentricStateDefect_eq_mul_sum`,
  `stateResidualFactor`, `barycentricDen_smul_stateResidual`,
  `stateRelResidual_barycentricStateSurrogate`,
  `exists_const_stateRelResidual_barycentricStateSurrogate`,
  `stateRelResidual_barycentricStateSurrogate_support`,
  `exists_barycentric_stateRelResidual_of_poly_interp`.
* `isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen`,
  `isMaxOn_stateRelResidual_iff_isMinOn_norm_barycentricDen`,
  `forall_mem_finset_stateRelResidual_le_iff`,
  `exists_finset_isMinOn_norm_barycentricDen_isMaxOn_stateRelResidual`,
  `norm_barycentricStateSurrogate_sub_div_le_l2CondNumber`.
* `barycentricOutputSurrogate`, `barycentricOutputSurrogate_eq_mul_stateSurrogate`,
  `outputConditionFactor`, `adjustedRelError_barycentricOutputSurrogate`,
  `outputConditionFactor_le_mul_l2_opNorm`, `exists_pos_const_outputConditionFactor_le`,
  `pos_mul_norm_barycentricStateDefect_and_outputConditionFactor_le`.
* `eval_barycentricDenPoly_eq_zero_iff`,
  `isMinOn_norm_barycentricDen_of_eval_barycentricDenPoly_eq_zero`,
  `isMinOn_and_sInf_norm_barycentricDen_eq_zero`,
  `barycentricDen_eq_zero_iff_exists_arrowhead_eigenvector`, `barycentricDen_zero_arrowhead_equiv`,
  `isMinOn_norm_barycentricDen_of_arrowhead_eigenvector`.
* `exists_fin2_residualEquivalence_witness`.

## Source correspondence

Corresponds to `arXiv:2303.01015v3` (`paper.tex`),
Section 3:

* `\label{eq:statesurr}`: `barycentricStateSurrogate`, `barycentricStateSurrogate_support`,
  `barycentricStateSurrogate_of_notMem_range`.
* `\label{eq:resvect}`: `barycentricStateDefect`, `barycentricStateDefect_eq_mul_sum`,
  `barycentricDen_smul_stateResidual`.
* `\label{prop:resequiv}`, `\label{eq:resequiv}`: `stateResidualFactor`,
  `norm_stateResidual_barycentricStateSurrogate`, `stateRelResidual_barycentricStateSurrogate`,
  `exists_const_stateRelResidual_barycentricStateSurrogate`,
  `stateRelResidual_barycentricStateSurrogate_support`,
  `exists_barycentric_stateRelResidual_of_poly_interp`.
* `\label{eq:nextptQ}`, `\label{sec:greedy}`:
  `isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen`,
  `isMaxOn_stateRelResidual_iff_isMinOn_norm_barycentricDen`,
  `forall_mem_finset_stateRelResidual_le_iff`,
  `exists_finset_isMinOn_norm_barycentricDen_isMaxOn_stateRelResidual`,
  `sub_stateTransfer_eq_inv_mul_stateResidual`,
  `norm_barycentricStateSurrogate_sub_div_le_l2CondNumber`.
* `\label{prop:resequivH}`, `\label{eq:delta}`:
  `barycentricOutputSurrogate`, `barycentricOutputSurrogate_eq_mul_stateSurrogate`,
  `outputConditionFactor`, `barycentricOutputSurrogate_sub_pencilTransfer`,
  `adjustedRelError_barycentricOutputSurrogate`, `outputConditionFactor_le_mul_l2_opNorm`,
  `exists_pos_const_outputConditionFactor_le`,
  `pos_mul_norm_barycentricStateDefect_and_outputConditionFactor_le`.
* `\label{eq:eigenarrow}`: `eval_barycentricDenPoly_eq_zero_iff`,
  `isMinOn_norm_barycentricDen_of_eval_barycentricDenPoly_eq_zero`,
  `isMinOn_and_sInf_norm_barycentricDen_eq_zero`,
  `det_arrowheadMatrix_sub_smul_eq_zero_iff_exists_eigenvector`,
  `barycentricDen_eq_zero_iff_exists_arrowhead_eigenvector`, `barycentricDen_zero_arrowhead_equiv`,
  `isMinOn_norm_barycentricDen_of_arrowhead_eigenvector`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01015

open Matrix Polynomial Set
open scoped InnerProductSpace

/-! ### 1. Mixed Frobenius–Spectral (`L2Operator`) Norm Submultiplicativity -/

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_nonneg {𝕜 l n : Type*} [RCLike 𝕜] [Fintype l] [Fintype n]
    [DecidableEq n] (M : Matrix l n 𝕜) : 0 ≤ ‖M‖ :=
  norm_nonneg M

private lemma sum_mulVec_col_norm_sq_le {𝕜 l n r : Type*} [RCLike 𝕜] [Fintype l] [Fintype n]
    [DecidableEq n] (M : Matrix l n 𝕜) (X : Matrix n r 𝕜) (k : r) :
    ∑ i : l, ‖(M * X) i k‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : n, ‖X j k‖ ^ 2 := by
  let xk : EuclideanSpace 𝕜 n := WithLp.toLp 2 (fun j ↦ X j k)
  have hlhs : ∑ i : l, ‖(M * X) i k‖ ^ 2 =
      ‖(WithLp.toLp 2 (M *ᵥ xk.ofLp) : EuclideanSpace 𝕜 l)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hrhs : ∑ j : n, ‖X j k‖ ^ 2 = ‖xk‖ ^ 2 :=
    (EuclideanSpace.norm_sq_eq xk).symm
  rw [hlhs, hrhs, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec xk) 2

end L2OpHelpers

section MixedFrobeniusOpNorm

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_norm_sq {𝕜 a b : Type*} [RCLike 𝕜] [Fintype a]
    [Fintype b] (Y : Matrix a b 𝕜) : ‖Y‖ ^ 2 = ∑ i : a, ∑ j : b, ‖Y i j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma frobenius_norm_conjTranspose_eq {𝕜 a b : Type*} [RCLike 𝕜] [Fintype a]
    [Fintype b] (Y : Matrix a b 𝕜) : ‖Yᴴ‖ = ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Left submultiplicativity of the Frobenius norm under the Euclidean `ℓ₂` operator norm:
`‖M * X‖_F ≤ ‖M‖_op * ‖X‖_F` for matrices over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul {𝕜 l n r : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [DecidableEq n] [Fintype r] (M : Matrix l n 𝕜) (X : Matrix n r 𝕜) :
    ‖M * X‖ ≤ (@Norm.norm (Matrix l n 𝕜) instL2OpNormedAddCommGroup.toNorm M) * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (l2_opNorm_nonneg M) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq,
    Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset n)), Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ sum_mulVec_col_norm_sq_le M X k

/-- Right submultiplicativity of the Frobenius norm under the Euclidean `ℓ₂` operator norm:
`‖X * M‖_F ≤ ‖X‖_F * ‖M‖_op` for matrices over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_le_mul_l2_opNorm {𝕜 l n r : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype n] [Fintype r] [DecidableEq r] (X : Matrix l n 𝕜) (M : Matrix n r 𝕜) :
    ‖X * M‖ ≤ ‖X‖ * (@Norm.norm (Matrix n r 𝕜) instL2OpNormedAddCommGroup.toNorm M) := by
  classical
  have hop_conj : @Norm.norm (Matrix r n 𝕜) instL2OpNormedAddCommGroup.toNorm Mᴴ =
      @Norm.norm (Matrix n r 𝕜) instL2OpNormedAddCommGroup.toNorm M := l2_opNorm_conjTranspose M
  calc
    ‖X * M‖ = ‖Mᴴ * Xᴴ‖ := by rw [← frobenius_norm_conjTranspose_eq (X * M), conjTranspose_mul]
    _ ≤ (@Norm.norm (Matrix r n 𝕜) instL2OpNormedAddCommGroup.toNorm Mᴴ) * ‖Xᴴ‖ :=
        frobenius_norm_mul_le_l2_opNorm_mul Mᴴ Xᴴ
    _ = ‖X‖ * (@Norm.norm (Matrix n r 𝕜) instL2OpNormedAddCommGroup.toNorm M) := by
        rw [hop_conj, frobenius_norm_conjTranspose_eq, mul_comm]

end MixedFrobeniusOpNorm

/-! ### 2. State Surrogate, Defect Matrix, and State Residual Equivalence -/

section StateSurrogateDefs

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Interpolatory barycentric surrogate `G̃(z)` for the state transfer function `G(z)`, built from
exact state samples `stateTransfer E A B (z_nodes j)` at `z_nodes` with barycentric weights `q`. -/
noncomputable def barycentricStateSurrogate {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes : Fin (r + 1) → ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) : Matrix n m ℂ :=
  barycentricInterpEval z_nodes (fun j ↦ stateTransfer E A B (z_nodes j)) q z

/-- Definitional formula for `barycentricStateSurrogate`. -/
theorem barycentricStateSurrogate_def {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) (z : ℂ) :
    barycentricStateSurrogate E A B z_nodes q z =
      barycentricInterpEval z_nodes (fun j ↦ stateTransfer E A B (z_nodes j)) q z := by rfl

@[simp, grind =] theorem barycentricStateSurrogate_apply {r : ℕ} (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (z_nodes q : Fin (r + 1) → ℂ) (z : ℂ) (a : n) (b : m) :
    barycentricStateSurrogate E A B z_nodes q z a b =
      Complex.barycentricEval z_nodes (fun j ↦ stateTransfer E A B (z_nodes j) a b) q z := by
  rw [barycentricStateSurrogate_def, barycentricInterpEval_apply]

/-- At any support node `z_nodes j` with `q j ≠ 0` and injective `z_nodes`,
`barycentricStateSurrogate` reconstructs `stateTransfer E A B (z_nodes j)` exactly. -/
@[simp] theorem barycentricStateSurrogate_support {r : ℕ} {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {z_nodes q : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes) {j : Fin (r + 1)}
    (hq : q j ≠ 0) :
    barycentricStateSurrogate E A B z_nodes q (z_nodes j) = stateTransfer E A B (z_nodes j) := by
  rw [barycentricStateSurrogate_def, barycentricInterpEval_support hz hq]

/-- Off `Set.range z_nodes`, `barycentricStateSurrogate` equals the barycentric ratio
`(Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • G(z_nodes j)`. -/
theorem barycentricStateSurrogate_of_notMem_range {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) {z : ℂ} (hz : z ∉ Set.range z_nodes) :
    barycentricStateSurrogate E A B z_nodes q z =
      (Complex.barycentricDen z_nodes q z)⁻¹ •
        ∑ j, (q j / (z - z_nodes j)) • stateTransfer E A B (z_nodes j) := by
  rw [barycentricStateSurrogate_def, barycentricInterpEval_of_notMem_range _ _ _ hz]

/-- Frequency-independent state residual defect matrix `∑ j, q j • (E * G(z_nodes j))`. -/
noncomputable def barycentricStateDefect {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) : Matrix n m ℂ :=
  ∑ j : Fin (r + 1), q j • (E * stateTransfer E A B (z_nodes j))

/-- Definitional formula for `barycentricStateDefect`. -/
theorem barycentricStateDefect_def {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) :
    barycentricStateDefect E A B z_nodes q =
      ∑ j : Fin (r + 1), q j • (E * stateTransfer E A B (z_nodes j)) := by rfl

@[simp, grind =] theorem barycentricStateDefect_apply {r : ℕ} (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (z_nodes q : Fin (r + 1) → ℂ) (a : n) (b : m) :
    barycentricStateDefect E A B z_nodes q a b =
      ∑ j : Fin (r + 1), q j * (E * stateTransfer E A B (z_nodes j)) a b := by
  simp [barycentricStateDefect_def, Matrix.sum_apply]

@[simp, grind =] theorem barycentricStateDefect_zero_B {r : ℕ} (E A : Matrix n n ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) :
    barycentricStateDefect E A (0 : Matrix n m ℂ) z_nodes q = 0 := by
  simp [barycentricStateDefect_def]

/-- Factorization `barycentricStateDefect E A B z_nodes q = E * ∑ j, q j • G(z_nodes j)`. -/
theorem barycentricStateDefect_eq_mul_sum {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) :
    barycentricStateDefect E A B z_nodes q =
      E * ∑ j : Fin (r + 1), q j • stateTransfer E A B (z_nodes j) := by
  rw [barycentricStateDefect_def, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (Matrix.mul_smul E (q j) _).symm

/-- Exact vector-valued state residual identity: away from the regular sample nodes `z_nodes j`
where `Complex.barycentricDen z_nodes q z ≠ 0`, multiplying the surrogate state residual by
`Complex.barycentricDen z_nodes q z` yields the frequency-independent matrix
`barycentricStateDefect`. -/
theorem barycentricDen_smul_stateResidual {r : ℕ} {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {z_nodes q : Fin (r + 1) → ℂ} {z : ℂ} (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hz : z ∉ Set.range z_nodes) (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    Complex.barycentricDen z_nodes q z •
        stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z =
      barycentricStateDefect E A B z_nodes q := by
  let Q := Complex.barycentricDen z_nodes q z
  have hzj : ∀ j, z - z_nodes j ≠ 0 := fun j ↦ sub_ne_zero.mpr fun h ↦ hz ⟨j, h.symm⟩
  calc
    Q • stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z
        = (z • E - A) * ∑ j, (q j / (z - z_nodes j)) • stateTransfer E A B (z_nodes j) -
            Q • B := by
          rw [stateResidual_def, barycentricStateSurrogate_of_notMem_range E A B z_nodes q hz,
            smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hden, one_smul]
    _ = (∑ j, (q j / (z - z_nodes j)) • ((z • E - A) * stateTransfer E A B (z_nodes j))) -
          ∑ j, (q j / (z - z_nodes j)) • B := by
          rw [Matrix.mul_sum]; congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ Matrix.mul_smul _ _ _
          · rw [show Q = ∑ j, q j / (z - z_nodes j) from Complex.barycentricDen_def z_nodes q z,
              Finset.sum_smul]
    _ = ∑ j, (q j / (z - z_nodes j)) • ((z • E - A) * stateTransfer E A B (z_nodes j) - B) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    _ = ∑ j, q j • (E * stateTransfer E A B (z_nodes j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsplit : z • E - A = (z - z_nodes j) • E + (z_nodes j • E - A) := by
            rw [sub_smul]; abel
          rw [hsplit, Matrix.add_mul, sub_mul_stateTransfer B (hreg j), add_sub_cancel_right,
            Matrix.smul_mul, smul_smul, div_mul_cancel₀ _ (hzj j)]
    _ = barycentricStateDefect E A B z_nodes q := (barycentricStateDefect_def E A B z_nodes q).symm

/-- At an interpolated regular support node `z_nodes j` with `q j ≠ 0` and injective `z_nodes`,
the state residual of `barycentricStateSurrogate` vanishes. -/
@[simp] theorem stateResidual_barycentricStateSurrogate_support {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes)
    {j : Fin (r + 1)} (hreg : IsUnit (z_nodes j • E - A)) (hq : q j ≠ 0) :
    stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) (z_nodes j) = 0 := by
  rw [stateResidual_def, barycentricStateSurrogate_support hz hq, sub_mul_stateTransfer B hreg,
    sub_self]

/-- Algebraic link `G_surr z - G(z) = (z • E - A)⁻¹ * stateResidual E A B G_surr z` at any regular
frequency `z` where `z • E - A` is invertible. -/
theorem sub_stateTransfer_eq_inv_mul_stateResidual {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    (G_surr : ℂ → Matrix n m ℂ) {z : ℂ} (hz : IsUnit (z • E - A)) :
    G_surr z - stateTransfer E A B z = (z • E - A)⁻¹ * stateResidual E A B G_surr z := by
  calc
    G_surr z - stateTransfer E A B z
        = (pencilResolvent E A z * (z • E - A)) * G_surr z - pencilResolvent E A z * B := by
          rw [pencilResolvent_mul_sub hz, Matrix.one_mul, stateTransfer_eq_pencilResolvent_mul]
    _ = (z • E - A)⁻¹ * stateResidual E A B G_surr z := by
          rw [Matrix.mul_assoc, ← Matrix.mul_sub, pencilResolvent_def, stateResidual_def]

end StateSurrogateDefs

section StateResidualEquivalence

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Frequency-independent scaling constant `γ = ‖barycentricStateDefect E A B z_nodes q‖ / ‖B‖`
for the state relative residual of an interpolatory barycentric state surrogate. -/
noncomputable def stateResidualFactor {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) : ℝ :=
  ‖barycentricStateDefect E A B z_nodes q‖ / ‖B‖

theorem stateResidualFactor_def {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) :
    stateResidualFactor E A B z_nodes q =
      ‖barycentricStateDefect E A B z_nodes q‖ / ‖B‖ := by rfl

/-- `stateResidualFactor` is always nonnegative. -/
theorem stateResidualFactor_nonneg {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) : 0 ≤ stateResidualFactor E A B z_nodes q :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

@[simp, grind =] theorem stateResidualFactor_zero_B {r : ℕ} (E A : Matrix n n ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) :
    stateResidualFactor E A (0 : Matrix n m ℂ) z_nodes q = 0 := by simp [stateResidualFactor_def]

/-- Exact Frobenius norm of the state residual of `barycentricStateSurrogate` away from regular
sample nodes where `Complex.barycentricDen z_nodes q z ≠ 0`. -/
theorem norm_stateResidual_barycentricStateSurrogate {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    ‖stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z‖ =
      ‖barycentricStateDefect E A B z_nodes q‖ * ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  have hmul : ‖Complex.barycentricDen z_nodes q z‖ *
      ‖stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z‖ =
      ‖barycentricStateDefect E A B z_nodes q‖ := by
    rw [← norm_smul, barycentricDen_smul_stateResidual hreg hz hden]
  rw [← inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hden) ‖stateResidual _ _ _ _ _‖, hmul, mul_comm]

/-- Explicit state relative residual formula: away from regular sample nodes where the barycentric
denominator is nonzero, `stateRelResidual` equals `stateResidualFactor` times the reciprocal
magnitude of `Complex.barycentricDen`. -/
theorem stateRelResidual_barycentricStateSurrogate {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q) z =
      stateResidualFactor E A B z_nodes q * ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [stateRelResidual_def, norm_stateResidual_barycentricStateSurrogate hreg hz hden,
    stateResidualFactor_def]
  ring

/-- Existence of a nonnegative frequency-independent proportionality constant `γ` such that
`stateRelResidual` equals `γ * ‖Complex.barycentricDen z_nodes q z‖⁻¹` off `Set.range z_nodes`
wherever the barycentric denominator is nonzero. -/
theorem exists_const_stateRelResidual_barycentricStateSurrogate {r : ℕ} {E A : Matrix n n ℂ}
    (B : Matrix n m ℂ) {z_nodes : Fin (r + 1) → ℂ} (q : Fin (r + 1) → ℂ)
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) :
    ∃ γ ≥ 0, ∀ z, z ∉ Set.range z_nodes → Complex.barycentricDen z_nodes q z ≠ 0 →
      stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q) z =
        γ * ‖Complex.barycentricDen z_nodes q z‖⁻¹ :=
  ⟨stateResidualFactor E A B z_nodes q, stateResidualFactor_nonneg E A B z_nodes q,
    fun _ hz hden ↦ stateRelResidual_barycentricStateSurrogate hreg hz hden⟩

/-- At an interpolated regular support node `z_nodes j` with `q j ≠ 0` and injective `z_nodes`,
the relative state residual of `barycentricStateSurrogate` vanishes. -/
@[simp] theorem stateRelResidual_barycentricStateSurrogate_support {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes)
    {j : Fin (r + 1)} (hreg : IsUnit (z_nodes j • E - A)) (hq : q j ≠ 0) :
    stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q) (z_nodes j) = 0 := by
  rw [stateRelResidual_def, stateResidual_barycentricStateSurrogate_support hz hreg hq, norm_zero,
    zero_div]

/-- Polynomial-quotient state residual equivalence: any matrix rational function of degree at most
`r` in numerator and denominator that interpolates `stateTransfer E A B` at distinct regular nodes
`z_nodes j` (with `Q_poly.eval (z_nodes j) ≠ 0`) admits nonzero barycentric weights `q` such that
`Complex.barycentricDenPoly z_nodes q = Q_poly` and its state relative residual satisfies the
inverse-denominator proportionality law with constant `stateResidualFactor E A B z_nodes q`. -/
theorem exists_barycentric_stateRelResidual_of_poly_interp {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes : Fin (r + 1) → ℂ} (hz_inj : Function.Injective z_nodes)
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (Q_poly : ℂ[X]) (hQ_deg : Q_poly.degree ≤ r)
    (hQ_ne : ∀ j, Q_poly.eval (z_nodes j) ≠ 0) (P_poly : Matrix n m ℂ[X])
    (hP_deg : ∀ a b, (P_poly a b).degree ≤ r)
    (hinterp : ∀ j,
      (Q_poly.eval (z_nodes j))⁻¹ • Matrix.of (fun a b ↦ (P_poly a b).eval (z_nodes j)) =
        stateTransfer E A B (z_nodes j)) :
    ∃ q : Fin (r + 1) → ℂ, (∀ j, q j ≠ 0) ∧ Complex.barycentricDenPoly z_nodes q = Q_poly ∧
      ∀ z, z ∉ Set.range z_nodes → Complex.barycentricDen z_nodes q z ≠ 0 →
        stateRelResidual E A B
          (fun w ↦ (Q_poly.eval w)⁻¹ • Matrix.of (fun a b ↦ (P_poly a b).eval w)) z =
          stateResidualFactor E A B z_nodes q * ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  obtain ⟨q, hq_ne, hden_eq, _, heval⟩ := exists_barycentric_weights_of_poly_interp hz_inj Q_poly
    (Polynomial.natDegree_le_iff_degree_le.mpr hQ_deg) hQ_ne P_poly
    (fun a b ↦ Polynomial.natDegree_le_iff_degree_le.mpr (hP_deg a b))
    (fun j ↦ stateTransfer E A B (z_nodes j)) hinterp
  refine ⟨q, hq_ne, hden_eq, fun z hz hden ↦ ?_⟩
  have hnodal_ne : ∏ j, (z - z_nodes j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hz ⟨j, h.symm⟩
  have hQz_ne : Q_poly.eval z ≠ 0 := by
    rw [← hden_eq, Complex.eval_barycentricDenPoly_eq z_nodes q hz]
    exact mul_ne_zero hnodal_ne hden
  have hsurr_eq : (Q_poly.eval z)⁻¹ • Matrix.of (fun a b ↦ (P_poly a b).eval z) =
      barycentricStateSurrogate E A B z_nodes q z := by
    rw [barycentricStateSurrogate_def, heval z hQz_ne]
  rw [stateRelResidual_def, stateResidual_def, hsurr_eq, ← stateResidual_def,
    ← stateRelResidual_def, stateRelResidual_barycentricStateSurrogate hreg hz hden]

/-! ### 3. Greedy Next-Point Selection Equivalence and Condition-Number Error Bound -/

/-- Unconditional forward greedy selection implication: on any candidate domain `Ω` disjoint from
`Set.range z_nodes` on which `Complex.barycentricDen z_nodes q` is nonvanishing, every minimizer of
`‖Complex.barycentricDen z_nodes q ·‖` maximizes `stateRelResidual` (even when
`stateResidualFactor = 0`). -/
theorem isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes : Fin (r + 1) → ℂ} {q : Fin (r + 1) → ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) {Ω : Set ℂ}
    (hΩ : ∀ w ∈ Ω, w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0)
    {z_next : ℂ} (hz_next : z_next ∈ Ω)
    (hmin : IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω z_next) :
    IsMaxOn (stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q)) Ω z_next := by
  rw [isMaxOn_iff]; rw [isMinOn_iff] at hmin; intro w hw
  have hnext := hΩ z_next hz_next; have hw_prop := hΩ w hw
  rw [stateRelResidual_barycentricStateSurrogate hreg hw_prop.1 hw_prop.2,
    stateRelResidual_barycentricStateSurrogate hreg hnext.1 hnext.2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.mpr hnext.2) (hmin w hw))
    (stateResidualFactor_nonneg E A B z_nodes q)

/-- Exact greedy next-point equivalence: when `0 < stateResidualFactor E A B z_nodes q` and `Ω`
avoids `Set.range z_nodes` and zeros of `Complex.barycentricDen z_nodes q`, a candidate point
`z_next ∈ Ω` maximizes `stateRelResidual` on `Ω` if and only if it minimizes
`‖Complex.barycentricDen z_nodes q ·‖` on `Ω`. -/
theorem isMaxOn_stateRelResidual_iff_isMinOn_norm_barycentricDen {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hγ : 0 < stateResidualFactor E A B z_nodes q) {Ω : Set ℂ}
    (hΩ : ∀ w ∈ Ω, w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0)
    {z_next : ℂ} (hz_next : z_next ∈ Ω) :
    IsMaxOn (stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q)) Ω z_next ↔
      IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω z_next := by
  refine ⟨fun hmax ↦ ?_,
    isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen hreg hΩ hz_next⟩
  rw [isMaxOn_iff] at hmax; rw [isMinOn_iff]; intro w hw
  have hnext := hΩ z_next hz_next; have hw_prop := hΩ w hw; have hineq := hmax w hw
  rw [stateRelResidual_barycentricStateSurrogate hreg hw_prop.1 hw_prop.2,
    stateRelResidual_barycentricStateSurrogate hreg hnext.1 hnext.2] at hineq
  exact (inv_le_inv₀ (norm_pos_iff.mpr hw_prop.2) (norm_pos_iff.mpr hnext.2)).mp
    (le_of_mul_le_mul_left hineq hγ)

/-- Discrete test-grid greedy equivalence on a finite candidate set `s : Finset ℂ`: when
`0 < stateResidualFactor E A B z_nodes q`, maximizing `stateRelResidual` over `s` is equivalent to
minimizing `‖Complex.barycentricDen z_nodes q ·‖` over `s`. -/
theorem forall_mem_finset_stateRelResidual_le_iff {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hγ : 0 < stateResidualFactor E A B z_nodes q) {s : Finset ℂ}
    (hs : ∀ w ∈ s, w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0)
    {z_next : ℂ} (hz_next : z_next ∈ s) :
    (∀ w ∈ s, stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q) w ≤
        stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q) z_next) ↔
      (∀ w ∈ s,
        ‖Complex.barycentricDen z_nodes q z_next‖ ≤ ‖Complex.barycentricDen z_nodes q w‖) := by
  have hΩ : ∀ w ∈ (s : Set ℂ), w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0 :=
    fun w hw ↦ hs w (Finset.mem_coe.mp hw)
  simpa only [isMaxOn_iff, isMinOn_iff, Finset.mem_coe] using
    isMaxOn_stateRelResidual_iff_isMinOn_norm_barycentricDen (B := B) hreg hγ hΩ
      (Finset.mem_coe.mpr hz_next)

/-- Discrete greedy attainment on any nonempty finite test grid `s : Finset ℂ` avoiding support
nodes and denominator zeros: there exists `z_next ∈ s` simultaneously minimizing
`‖Complex.barycentricDen z_nodes q ·‖` on `s` and maximizing `stateRelResidual` on `s`. -/
theorem exists_finset_isMinOn_norm_barycentricDen_isMaxOn_stateRelResidual {r : ℕ}
    {E A : Matrix n n ℂ} (B : Matrix n m ℂ) {z_nodes : Fin (r + 1) → ℂ} (q : Fin (r + 1) → ℂ)
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) {s : Finset ℂ} (hs_ne : s.Nonempty)
    (hs : ∀ w ∈ s, w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0) :
    ∃ z_next ∈ s, IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) (s : Set ℂ) z_next ∧
      IsMaxOn (stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q))
        (s : Set ℂ) z_next := by
  obtain ⟨z_next, hz_mem, hz_min⟩ :=
    s.exists_min_image (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) hs_ne
  have hmin : IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) (s : Set ℂ) z_next :=
    isMinOn_iff.mpr fun w hw ↦ hz_min w (Finset.mem_coe.mp hw)
  have hΩ : ∀ w ∈ (s : Set ℂ), w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0 :=
    fun w hw ↦ hs w (Finset.mem_coe.mp hw)
  exact ⟨z_next, hz_mem, hmin,
    isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen hreg hΩ (Finset.mem_coe.mpr hz_mem)
      hmin⟩

/-- Euclidean condition-number upper bound on the relative state approximation error: when all
sample nodes and the evaluation frequency `z` are regular, `B ≠ 0`, `z ∉ Set.range z_nodes`, and
`Complex.barycentricDen z_nodes q z ≠ 0`, `‖stateTransfer E A B z‖` is strictly positive and the
relative Frobenius state error is bounded by
`stateResidualFactor E A B z_nodes q * (z • E - A).l2CondNumber * ‖Q(z)‖⁻¹`. -/
theorem norm_barycentricStateSurrogate_sub_div_le_l2CondNumber {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {z_nodes q : Fin (r + 1) → ℂ} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_unit : IsUnit (z • E - A)) (hB : B ≠ 0)
    (hz : z ∉ Set.range z_nodes) (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    0 < ‖stateTransfer E A B z‖ ∧
      ‖barycentricStateSurrogate E A B z_nodes q z - stateTransfer E A B z‖ /
          ‖stateTransfer E A B z‖ ≤
        stateResidualFactor E A B z_nodes q * (z • E - A).l2CondNumber *
          ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  have hG_pos : 0 < ‖stateTransfer E A B z‖ :=
    norm_pos_iff.mpr (stateTransfer_ne_zero_of_ne_zero hz_unit hB)
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  refine ⟨hG_pos, (div_le_iff₀ hG_pos).mpr ?_⟩
  let opP : ℝ := @Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)
  let opPInv : ℝ := @Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹
  have herr_le : ‖barycentricStateSurrogate E A B z_nodes q z - stateTransfer E A B z‖ ≤
      opPInv * ‖stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z‖ := by
    rw [sub_stateTransfer_eq_inv_mul_stateResidual _ hz_unit]
    exact frobenius_norm_mul_le_l2_opNorm_mul (z • E - A)⁻¹ _
  have hB_le : ‖B‖ ≤ opP * ‖stateTransfer E A B z‖ := by
    simpa only [sub_mul_stateTransfer B hz_unit] using
      frobenius_norm_mul_le_l2_opNorm_mul (z • E - A) (stateTransfer E A B z)
  have hres_eq : ‖stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z‖ =
      stateResidualFactor E A B z_nodes q * ‖Complex.barycentricDen z_nodes q z‖⁻¹ * ‖B‖ := by
    have hrel := stateRelResidual_barycentricStateSurrogate (B := B) hreg hz hden
    rwa [stateRelResidual_def, div_eq_iff hB_pos.ne'] at hrel
  have hfac_nonneg :
      0 ≤ stateResidualFactor E A B z_nodes q * ‖Complex.barycentricDen z_nodes q z‖⁻¹ :=
    mul_nonneg (stateResidualFactor_nonneg E A B z_nodes q) (inv_nonneg.mpr (norm_nonneg _))
  calc
    ‖barycentricStateSurrogate E A B z_nodes q z - stateTransfer E A B z‖
        ≤ opPInv * (stateResidualFactor E A B z_nodes q *
            ‖Complex.barycentricDen z_nodes q z‖⁻¹ * ‖B‖) := by rwa [hres_eq] at herr_le
    _ ≤ opPInv * (stateResidualFactor E A B z_nodes q * ‖Complex.barycentricDen z_nodes q z‖⁻¹ *
          (opP * ‖stateTransfer E A B z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_le hfac_nonneg)
          (l2_opNorm_nonneg (z • E - A)⁻¹)
    _ = stateResidualFactor E A B z_nodes q * (opP * opPInv) *
          ‖Complex.barycentricDen z_nodes q z‖⁻¹ * ‖stateTransfer E A B z‖ := by ring
    _ = stateResidualFactor E A B z_nodes q * (z • E - A).l2CondNumber *
          ‖Complex.barycentricDen z_nodes q z‖⁻¹ * ‖stateTransfer E A B z‖ := by
        rw [Matrix.l2CondNumber_def]

end StateResidualEquivalence

/-! ### 4. Output Surrogate, Output Error Factorization, and Spectral-Norm Bound -/

section OutputSurrogateDefs

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Interpolatory barycentric surrogate `H̃(z)` for the output transfer function `H(z)`, built from
exact output transfer samples `pencilTransfer E A B C (z_nodes j)` at `z_nodes` with weights `q`. -/
noncomputable def barycentricOutputSurrogate {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (z_nodes : Fin (r + 1) → ℂ) (q : Fin (r + 1) → ℂ) (z : ℂ) : Matrix p m ℂ :=
  barycentricInterpEval z_nodes (fun j ↦ pencilTransfer E A B C (z_nodes j)) q z

/-- Definitional formula for `barycentricOutputSurrogate`. -/
theorem barycentricOutputSurrogate_def {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (z_nodes q : Fin (r + 1) → ℂ) (z : ℂ) :
    barycentricOutputSurrogate E A B C z_nodes q z =
      barycentricInterpEval z_nodes (fun j ↦ pencilTransfer E A B C (z_nodes j)) q z := by rfl

@[simp, grind =] theorem barycentricOutputSurrogate_apply {r : ℕ} (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (z_nodes q : Fin (r + 1) → ℂ) (z : ℂ) (a : p) (b : m) :
    barycentricOutputSurrogate E A B C z_nodes q z a b =
      Complex.barycentricEval z_nodes (fun j ↦ pencilTransfer E A B C (z_nodes j) a b) q z := by
  rw [barycentricOutputSurrogate_def, barycentricInterpEval_apply]

/-- At any support node `z_nodes j` with `q j ≠ 0` and injective `z_nodes`,
`barycentricOutputSurrogate` reconstructs `pencilTransfer E A B C (z_nodes j)` exactly. -/
@[simp] theorem barycentricOutputSurrogate_support {r : ℕ} {E A : Matrix n n ℂ} {B : Matrix n m ℂ}
    {C : Matrix p n ℂ} {z_nodes q : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes)
    {j : Fin (r + 1)} (hq : q j ≠ 0) :
    barycentricOutputSurrogate E A B C z_nodes q (z_nodes j) =
      pencilTransfer E A B C (z_nodes j) := by
  rw [barycentricOutputSurrogate_def, barycentricInterpEval_support hz hq]

/-- Off `Set.range z_nodes`, `barycentricOutputSurrogate` equals the barycentric ratio
`(Complex.barycentricDen z_nodes q z)⁻¹ • ∑ j, (q j / (z - z_nodes j)) • H(z_nodes j)`. -/
theorem barycentricOutputSurrogate_of_notMem_range {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (z_nodes q : Fin (r + 1) → ℂ) {z : ℂ} (hz : z ∉ Set.range z_nodes) :
    barycentricOutputSurrogate E A B C z_nodes q z =
      (Complex.barycentricDen z_nodes q z)⁻¹ •
        ∑ j, (q j / (z - z_nodes j)) • pencilTransfer E A B C (z_nodes j) := by
  rw [barycentricOutputSurrogate_def, barycentricInterpEval_of_notMem_range _ _ _ hz]

/-- Off `Set.range z_nodes`, `barycentricOutputSurrogate` factors as `C * barycentricStateSurrogate`
without any assumptions on `z_nodes` or the weights `q`. -/
theorem barycentricOutputSurrogate_eq_mul_stateSurrogate_of_notMem_range {r : ℕ}
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (z_nodes q : Fin (r + 1) → ℂ) {z : ℂ} (hz : z ∉ Set.range z_nodes) :
    barycentricOutputSurrogate E A B C z_nodes q z =
      C * barycentricStateSurrogate E A B z_nodes q z := by
  rw [barycentricOutputSurrogate_def, barycentricStateSurrogate_def,
    mul_barycentricInterpEval_of_notMem_range C z_nodes _ q hz]
  simp_rw [pencilTransfer_eq_mul_stateTransfer]

/-- Globally for all `z : ℂ`, `barycentricOutputSurrogate` equals `C * barycentricStateSurrogate`
whenever `z_nodes` is injective and all weights `q j` are nonzero. -/
theorem barycentricOutputSurrogate_eq_mul_stateSurrogate {r : ℕ} (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) {z_nodes q : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) (hq : ∀ j, q j ≠ 0) (z : ℂ) :
    barycentricOutputSurrogate E A B C z_nodes q z =
      C * barycentricStateSurrogate E A B z_nodes q z := by
  rw [barycentricOutputSurrogate_def, barycentricStateSurrogate_def,
    mul_barycentricInterpEval C _ hz hq z]
  simp_rw [pencilTransfer_eq_mul_stateTransfer]

/-- Exact matrix-valued output error identity: away from regular sample nodes `z_nodes j` at any
regular frequency `z` where `Complex.barycentricDen z_nodes q z ≠ 0`,
`H̃(z) - H(z) = (Q(z))⁻¹ • (C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q)`. -/
theorem barycentricOutputSurrogate_sub_pencilTransfer {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} (C : Matrix p n ℂ) {z_nodes q : Fin (r + 1) → ℂ} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_unit : IsUnit (z • E - A))
    (hz : z ∉ Set.range z_nodes) (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    barycentricOutputSurrogate E A B C z_nodes q z - pencilTransfer E A B C z =
      (Complex.barycentricDen z_nodes q z)⁻¹ •
        (C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q) := by
  have hres : stateResidual E A B (barycentricStateSurrogate E A B z_nodes q) z =
      (Complex.barycentricDen z_nodes q z)⁻¹ • barycentricStateDefect E A B z_nodes q := by
    rw [← barycentricDen_smul_stateResidual hreg hz hden, inv_smul_smul₀ hden]
  calc
    barycentricOutputSurrogate E A B C z_nodes q z - pencilTransfer E A B C z
        = C * (barycentricStateSurrogate E A B z_nodes q z - stateTransfer E A B z) := by
          rw [barycentricOutputSurrogate_eq_mul_stateSurrogate_of_notMem_range E A B C z_nodes q hz,
            pencilTransfer_eq_mul_stateTransfer, Matrix.mul_sub]
    _ = (Complex.barycentricDen z_nodes q z)⁻¹ •
          (C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q) := by
          rw [sub_stateTransfer_eq_inv_mul_stateResidual _ hz_unit, hres, Matrix.mul_smul,
            Matrix.mul_smul, Matrix.mul_assoc]

end OutputSurrogateDefs

section OutputErrorFactorization

open scoped Matrix.Norms.Frobenius

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Exact vanishing of `adjustedRelError` for `barycentricOutputSurrogate` at every
interpolated support node `z_nodes j` with nonzero weight `q j ≠ 0`. -/
@[simp] theorem adjustedRelError_barycentricOutputSurrogate_support {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} {C : Matrix p n ℂ} {z_nodes q : Fin (r + 1) → ℂ} (δ : ℝ)
    (hz : Function.Injective z_nodes) {j : Fin (r + 1)} (hq : q j ≠ 0) :
    adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ
      (z_nodes j) = 0 := by
  rw [adjustedRelError_def, barycentricOutputSurrogate_support hz hq, sub_self, norm_zero, zero_div]

/-- Frequency-dependent output error condition factor
`Δ(z) = ‖C * (z • E - A)⁻¹ * B_tilde‖ / (‖pencilTransfer E A B C z‖ + δ)`. -/
noncomputable def outputConditionFactor (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (δ : ℝ) (B_tilde : Matrix n m ℂ) (z : ℂ) : ℝ :=
  ‖C * (z • E - A)⁻¹ * B_tilde‖ / (‖pencilTransfer E A B C z‖ + δ)

theorem outputConditionFactor_def (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (δ : ℝ) (B_tilde : Matrix n m ℂ) (z : ℂ) : outputConditionFactor E A B C δ B_tilde z =
      ‖C * (z • E - A)⁻¹ * B_tilde‖ / (‖pencilTransfer E A B C z‖ + δ) := by rfl

/-- When `0 ≤ δ`, `outputConditionFactor` is nonnegative. -/
theorem outputConditionFactor_nonneg (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (B_tilde : Matrix n m ℂ) (z : ℂ) :
    0 ≤ outputConditionFactor E A B C δ B_tilde z :=
  div_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) hδ)

@[simp, grind =] theorem outputConditionFactor_zero_right (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (δ : ℝ) (z : ℂ) :
    outputConditionFactor E A B C δ 0 z = 0 := by simp [outputConditionFactor_def]

@[simp, grind =] theorem outputConditionFactor_zero_C (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (δ : ℝ) (B_tilde : Matrix n m ℂ) (z : ℂ) :
    outputConditionFactor E A B (0 : Matrix p n ℂ) δ B_tilde z = 0 := by
  simp [outputConditionFactor_def]

/-- Exact output relative error factorization: at any regular frequency `z ∉ Set.range z_nodes`
where `Complex.barycentricDen z_nodes q z ≠ 0`, the `δ`-adjusted relative error of
`barycentricOutputSurrogate` equals `outputConditionFactor` (with defect matrix
`barycentricStateDefect E A B z_nodes q`) times `‖Complex.barycentricDen z_nodes q z‖⁻¹`. -/
theorem adjustedRelError_barycentricOutputSurrogate {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} (C : Matrix p n ℂ) {z_nodes q : Fin (r + 1) → ℂ} (δ : ℝ) {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_unit : IsUnit (z • E - A))
    (hz : z ∉ Set.range z_nodes) (hden : Complex.barycentricDen z_nodes q z ≠ 0) :
    adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ z =
      outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z *
        ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [adjustedRelError_def, barycentricOutputSurrogate_sub_pencilTransfer C hreg hz_unit hz hden,
    norm_smul, norm_inv, outputConditionFactor_def]
  ring

/-- Mixed Frobenius–spectral norm bound on `C * (z • E - A)⁻¹ * B_tilde`: the Frobenius norm is
bounded by `(‖C‖ * ‖B_tilde‖)` times the spectral (`L2Operator`) norm of `(z • E - A)⁻¹`. -/
theorem norm_mul_inv_mul_le_mul_l2_opNorm (E A : Matrix n n ℂ) (C : Matrix p n ℂ)
    (B_tilde : Matrix n m ℂ) (z : ℂ) :
    ‖C * (z • E - A)⁻¹ * B_tilde‖ ≤ (‖C‖ * ‖B_tilde‖) *
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) := by
  rw [Matrix.mul_assoc]
  exact (Matrix.frobenius_norm_mul C ((z • E - A)⁻¹ * B_tilde)).trans <| by
    have h := mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_l2_opNorm_mul (z • E - A)⁻¹ B_tilde)
      (norm_nonneg C)
    linarith

/-- Spectral-norm upper bound on `outputConditionFactor` whenever the adjusted denominator
`‖pencilTransfer E A B C z‖ + δ` is nonnegative. -/
theorem outputConditionFactor_le_mul_l2_opNorm (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) {δ : ℝ} (B_tilde : Matrix n m ℂ) {z : ℂ}
    (hden_nonneg : 0 ≤ ‖pencilTransfer E A B C z‖ + δ) :
    outputConditionFactor E A B C δ B_tilde z ≤ (‖C‖ * ‖B_tilde‖) *
      ((@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ)) := by
  rw [outputConditionFactor_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (norm_mul_inv_mul_le_mul_l2_opNorm E A C B_tilde z) hden_nonneg

/-- Spectral-norm upper bound on `outputConditionFactor` for nonnegative shift `0 ≤ δ`. -/
theorem outputConditionFactor_le_mul_l2_opNorm_of_nonneg (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (B_tilde : Matrix n m ℂ) (z : ℂ) :
    outputConditionFactor E A B C δ B_tilde z ≤ (‖C‖ * ‖B_tilde‖) *
      ((@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ)) :=
  outputConditionFactor_le_mul_l2_opNorm E A B C B_tilde (add_nonneg (norm_nonneg _) hδ)

/-- Combined output-error factorization and spectral-norm amplification bound: for any descriptor
system `(E, A, B, C)` with regular sample nodes `z_nodes j` and weights `q`, there exist a
frequency-independent matrix `B_tilde : Matrix n m ℂ` and a strictly positive constant `γ > 0`
(depending only on `E, A, B, C, z_nodes, q`) simultaneously satisfying the exact output error
factorization and the spectral-norm resolvent bound on `outputConditionFactor`. -/
theorem exists_pos_const_outputConditionFactor_le {r : ℕ} {E A : Matrix n n ℂ}
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) {z_nodes : Fin (r + 1) → ℂ} (q : Fin (r + 1) → ℂ)
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) :
    ∃ (B_tilde : Matrix n m ℂ) (γ : ℝ), 0 < γ ∧
      (∀ δ z, IsUnit (z • E - A) → z ∉ Set.range z_nodes →
        Complex.barycentricDen z_nodes q z ≠ 0 →
        adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
          (pencilTransfer E A B C) δ z =
          outputConditionFactor E A B C δ B_tilde z * ‖Complex.barycentricDen z_nodes q z‖⁻¹) ∧
      (∀ δ z, 0 ≤ ‖pencilTransfer E A B C z‖ + δ →
        outputConditionFactor E A B C δ B_tilde z ≤ γ *
          ((@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
            (‖pencilTransfer E A B C z‖ + δ))) := by
  let B_tilde := barycentricStateDefect E A B z_nodes q
  let γ : ℝ := if 0 < ‖C‖ * ‖B_tilde‖ then ‖C‖ * ‖B_tilde‖ else 1
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hγ_ge : ‖C‖ * ‖B_tilde‖ ≤ γ := by
    dsimp only [γ]; split_ifs with h
    · exact le_rfl
    · linarith [not_lt.mp h]
  refine ⟨B_tilde, γ, hγ_pos,
    fun δ z hz_unit hz hden ↦ adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden,
    fun δ z hden_nonneg ↦ (outputConditionFactor_le_mul_l2_opNorm E A B C B_tilde hden_nonneg).trans
      (mul_le_mul_of_nonneg_right hγ_ge (div_nonneg (l2_opNorm_nonneg _) hden_nonneg))⟩

/-- Non-degenerate exact constant `γ = ‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖`: when both
`C ≠ 0` and `barycentricStateDefect E A B z_nodes q ≠ 0`, their Frobenius norm product is strictly
positive and bounds `outputConditionFactor` directly. -/
theorem pos_mul_norm_barycentricStateDefect_and_outputConditionFactor_le {r : ℕ}
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) {C : Matrix p n ℂ} (z_nodes q : Fin (r + 1) → ℂ)
    (hC : C ≠ 0) (hdefect : barycentricStateDefect E A B z_nodes q ≠ 0) :
    0 < ‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖ ∧
      ∀ δ z, 0 ≤ ‖pencilTransfer E A B C z‖ + δ →
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z ≤
          (‖C‖ * ‖barycentricStateDefect E A B z_nodes q‖) *
            ((@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
              (‖pencilTransfer E A B C z‖ + δ)) :=
  ⟨mul_pos (norm_pos_iff.mpr hC) (norm_pos_iff.mpr hdefect),
    fun _ _ hden_nonneg ↦ outputConditionFactor_le_mul_l2_opNorm E A B C _ hden_nonneg⟩

end OutputErrorFactorization

/-! ### 5. Arrowhead Generalized Eigenvalue Problem for Minima of `|Q(z)|` -/

section ArrowheadEigenvalue

/-- Away from the support set `Set.range z_nodes`, `Complex.barycentricDenPoly z_nodes q` vanishes
at `μ` if and only if `Complex.barycentricDen z_nodes q μ = 0`. -/
theorem eval_barycentricDenPoly_eq_zero_iff {r : ℕ} {z_nodes q : Fin (r + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range z_nodes) :
    (Complex.barycentricDenPoly z_nodes q).eval μ = 0 ↔
      Complex.barycentricDen z_nodes q μ = 0 := by
  rw [Complex.eval_barycentricDenPoly_eq z_nodes q hμ]
  have hnodal : ∏ j, (μ - z_nodes j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hμ ⟨j, h.symm⟩
  exact mul_eq_zero_iff_left hnodal

/-- Global minimum attainment of `‖Complex.barycentricDen ·‖` at non-support roots of
`Complex.barycentricDenPoly`: if `μ ∉ Set.range z_nodes` and
`(Complex.barycentricDenPoly z_nodes q).eval μ` vanishes, then `Complex.barycentricDen z_nodes q μ`
vanishes and `μ` minimizes `‖Complex.barycentricDen z_nodes q ·‖` on `Ω`. -/
theorem isMinOn_norm_barycentricDen_of_eval_barycentricDenPoly_eq_zero {r : ℕ}
    {z_nodes q : Fin (r + 1) → ℂ} (Ω : Set ℂ) {μ : ℂ} (hμ : μ ∉ Set.range z_nodes)
    (hroot : (Complex.barycentricDenPoly z_nodes q).eval μ = 0) :
    Complex.barycentricDen z_nodes q μ = 0 ∧
      IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω μ := by
  have hden0 : Complex.barycentricDen z_nodes q μ = 0 :=
    (eval_barycentricDenPoly_eq_zero_iff hμ).mp hroot
  exact ⟨hden0, fun _ _ ↦ by simp only [hden0, norm_zero]; exact norm_nonneg _⟩

/-- When a non-support root `μ` of `Complex.barycentricDenPoly` belongs to `Ω`, `μ` minimizes
`‖Complex.barycentricDen z_nodes q ·‖` on `Ω` with attained infimum `0`. -/
theorem isMinOn_and_sInf_norm_barycentricDen_eq_zero {r : ℕ} {z_nodes q : Fin (r + 1) → ℂ}
    {Ω : Set ℂ} {μ : ℂ} (hμ_mem : μ ∈ Ω) (hμ_notMem : μ ∉ Set.range z_nodes)
    (hroot : (Complex.barycentricDenPoly z_nodes q).eval μ = 0) :
    IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω μ ∧
      sInf ((fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) '' Ω) = 0 := by
  obtain ⟨hden0, hmin⟩ :=
    isMinOn_norm_barycentricDen_of_eval_barycentricDenPoly_eq_zero Ω hμ_notMem hroot
  refine ⟨hmin, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      ⟨μ, hμ_mem, by simp only [hden0, norm_zero]⟩
  · exact le_csInf ⟨0, μ, hμ_mem, by simp only [hden0, norm_zero]⟩
      (by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _)

/-- Generalized eigenvector characterization of singularity of the arrowhead pencil: for every
`μ : ℂ`, `det (Complex.arrowheadMatrix z_nodes q - μ • Complex.arrowheadMassMatrix r) = 0` iff
there exists `v ≠ 0` with
`Complex.arrowheadMatrix z_nodes q *ᵥ v = μ • (Complex.arrowheadMassMatrix r *ᵥ v)`. -/
theorem det_arrowheadMatrix_sub_smul_eq_zero_iff_exists_eigenvector {r : ℕ}
    (z_nodes q : Fin (r + 1) → ℂ) (μ : ℂ) :
    (Complex.arrowheadMatrix z_nodes q - μ • Complex.arrowheadMassMatrix r).det = 0 ↔
      ∃ v : Option (Fin (r + 1)) → ℂ, v ≠ 0 ∧
        Complex.arrowheadMatrix z_nodes q *ᵥ v = μ • (Complex.arrowheadMassMatrix r *ᵥ v) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦ and_congr_right fun _ ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

/-- Unconditional equivalence between roots of `Complex.barycentricDenPoly` and generalized
eigenvectors of `(Complex.arrowheadMatrix z_nodes q, Complex.arrowheadMassMatrix r)`. -/
theorem eval_barycentricDenPoly_eq_zero_iff_exists_arrowhead_eigenvector {r : ℕ}
    (z_nodes q : Fin (r + 1) → ℂ) (μ : ℂ) :
    (Complex.barycentricDenPoly z_nodes q).eval μ = 0 ↔
      ∃ v : Option (Fin (r + 1)) → ℂ, v ≠ 0 ∧
        Complex.arrowheadMatrix z_nodes q *ᵥ v = μ • (Complex.arrowheadMassMatrix r *ᵥ v) := by
  have hsign : (-1 : ℂ) ^ (r + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← det_arrowheadMatrix_sub_smul_eq_zero_iff_exists_eigenvector,
    Complex.det_arrowheadMatrix_sub_smul, mul_eq_zero_iff_left hsign]

/-- Generalized arrowhead eigenvector characterization of zeros of `Complex.barycentricDen`: for
`μ ∉ Set.range z_nodes`, `Complex.barycentricDen z_nodes q μ = 0` iff `μ` is a generalized
eigenvalue of `(Complex.arrowheadMatrix z_nodes q, Complex.arrowheadMassMatrix r)` with nonzero
eigenvector `v`. -/
theorem barycentricDen_eq_zero_iff_exists_arrowhead_eigenvector {r : ℕ}
    {z_nodes q : Fin (r + 1) → ℂ} {μ : ℂ} (hμ : μ ∉ Set.range z_nodes) :
    Complex.barycentricDen z_nodes q μ = 0 ↔
      ∃ v : Option (Fin (r + 1)) → ℂ, v ≠ 0 ∧
        Complex.arrowheadMatrix z_nodes q *ᵥ v = μ • (Complex.arrowheadMassMatrix r *ᵥ v) := by
  rw [← Complex.det_arrowheadMatrix_sub_smul_eq_zero_iff hμ,
    det_arrowheadMatrix_sub_smul_eq_zero_iff_exists_eigenvector]

/-- Four-way equivalence for non-support zeros `μ ∉ Set.range z_nodes` of
`Complex.barycentricDen`: vanishing of `Complex.barycentricDen`, root of
`Complex.barycentricDenPoly`, vanishing arrowhead pencil determinant, and existence of a nonzero
generalized eigenvector. -/
theorem barycentricDen_zero_arrowhead_equiv {r : ℕ} {z_nodes q : Fin (r + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range z_nodes) :
    (Complex.barycentricDen z_nodes q μ = 0 ↔
        (Complex.barycentricDenPoly z_nodes q).eval μ = 0) ∧
      ((Complex.barycentricDenPoly z_nodes q).eval μ = 0 ↔
        (Complex.arrowheadMatrix z_nodes q - μ • Complex.arrowheadMassMatrix r).det = 0) ∧
      ((Complex.arrowheadMatrix z_nodes q - μ • Complex.arrowheadMassMatrix r).det = 0 ↔
        ∃ v : Option (Fin (r + 1)) → ℂ, v ≠ 0 ∧
          Complex.arrowheadMatrix z_nodes q *ᵥ v =
            μ • (Complex.arrowheadMassMatrix r *ᵥ v)) :=
  ⟨(eval_barycentricDenPoly_eq_zero_iff hμ).symm,
    by rw [Complex.det_arrowheadMatrix_sub_smul_eq_zero_iff hμ,
      eval_barycentricDenPoly_eq_zero_iff hμ],
    det_arrowheadMatrix_sub_smul_eq_zero_iff_exists_eigenvector z_nodes q μ⟩

/-- Any generalized eigenvalue `μ ∉ Set.range z_nodes` of
`(Complex.arrowheadMatrix z_nodes q, Complex.arrowheadMassMatrix r)` with a nonzero eigenvector `v`
vanishes in `Complex.barycentricDen` and minimizes `fun z ↦ ‖Complex.barycentricDen z_nodes q z‖`
on every `Ω : Set ℂ`. -/
theorem isMinOn_norm_barycentricDen_of_arrowhead_eigenvector {r : ℕ}
    {z_nodes q : Fin (r + 1) → ℂ} (Ω : Set ℂ) {μ : ℂ} (hμ : μ ∉ Set.range z_nodes)
    {v : Option (Fin (r + 1)) → ℂ} (hv : v ≠ 0)
    (heig : Complex.arrowheadMatrix z_nodes q *ᵥ v =
      μ • (Complex.arrowheadMassMatrix r *ᵥ v)) :
    Complex.barycentricDen z_nodes q μ = 0 ∧
      IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω μ :=
  isMinOn_norm_barycentricDen_of_eval_barycentricDenPoly_eq_zero Ω hμ
    ((eval_barycentricDenPoly_eq_zero_iff_exists_arrowhead_eigenvector z_nodes q μ).mpr
      ⟨v, hv, heig⟩)

end ArrowheadEigenvalue

/-! ### 6. Concrete Non-Degenerate `Fin 2` Descriptor System Sanity Check -/

section Fin2Witness

open scoped Matrix.Norms.Frobenius

/-- Concrete `2 × 2` two-sample descriptor system witness simultaneously inhabiting all
hypotheses of state residual equivalence, strict positivity of `stateResidualFactor`, output error
factorization, and the arrowhead generalized eigenvalue characterization of the exact denominator
root `μ = -1 / 2`. -/
theorem exists_fin2_residualEquivalence_witness :
    ∃ (E A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 1) ℂ)
      (C : Matrix (Fin 2) (Fin 2) ℂ) (z_nodes q : Fin 2 → ℂ) (z μ : ℂ),
      Function.Injective z_nodes ∧ (∀ j, IsUnit (z_nodes j • E - A)) ∧ IsUnit (z • E - A) ∧
      B ≠ 0 ∧ C ≠ 0 ∧ z ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q z ≠ 0 ∧
      0 < stateResidualFactor E A B z_nodes q ∧ μ ∉ Set.range z_nodes ∧
      (∃ v : Option (Fin 2) → ℂ, v ≠ 0 ∧
        Complex.arrowheadMatrix z_nodes q *ᵥ v = μ • (Complex.arrowheadMassMatrix 1 *ᵥ v)) ∧
      Complex.barycentricDen z_nodes q μ = 0 := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let z_nodes : Fin 2 → ℂ := ![-1, 0]; let q : Fin 2 → ℂ := ![1, 1]
  have hz_inj : Function.Injective z_nodes := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z_nodes] at hij ⊢
  have hdiag_unit : ∀ w : ℂ, w ≠ 1 → w ≠ 2 → IsUnit (w • E - A) := fun w hw1 hw2 ↦ by
    have hdiag : w • E - A = Matrix.diagonal ![w - 1, w - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, A]
    rw [hdiag, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    exact IsUnit.mul (Ne.isUnit (sub_ne_zero.mpr hw1)) (Ne.isUnit (sub_ne_zero.mpr hw2))
  have hreg : ∀ j, IsUnit (z_nodes j • E - A) := fun j ↦ by
    fin_cases j
    · exact hdiag_unit (-1) (by norm_num) (by norm_num)
    · exact hdiag_unit 0 (by norm_num) (by norm_num)
  have hB_ne : B ≠ 0 := fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; norm_num [B] at h
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0; norm_num at h
  have hz3_notMem : (3 : ℂ) ∉ Set.range z_nodes := by
    rintro ⟨j, hj⟩; fin_cases j <;> norm_num [z_nodes] at hj
  have hden3_ne : Complex.barycentricDen z_nodes q 3 ≠ 0 := by
    rw [Complex.barycentricDen_def, Fin.sum_univ_two]; norm_num [z_nodes, q]
  have hentry : ∀ j : Fin 2, (z_nodes j - 1) * stateTransfer E A B (z_nodes j) 0 0 = 1 := fun j ↦ by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, E, A, B,
      Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, mul_one,
      Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      Matrix.diagonal_apply_ne, sub_zero, mul_zero, zero_mul, add_zero, Matrix.of_apply] using
      congrFun (congrFun (sub_mul_stateTransfer B (hreg j)) 0) 0
  have hdefect_ne : barycentricStateDefect E A B z_nodes q ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; have he0 := hentry 0; have he1 := hentry 1
    simp only [z_nodes, Matrix.cons_val_zero, Matrix.cons_val_one] at he0 he1
    have hg0 : stateTransfer E A B (-1) 0 0 = -1 / 2 := by linear_combination -he0 / 2
    have hg1 : stateTransfer E A B 0 0 0 = -1 := by linear_combination -he1
    rw [barycentricStateDefect_apply, Fin.sum_univ_two] at h00
    simp only [E, z_nodes, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul] at h00
    rw [hg0, hg1] at h00; norm_num at h00
  have hγ_pos : 0 < stateResidualFactor E A B z_nodes q :=
    div_pos (norm_pos_iff.mpr hdefect_ne) (norm_pos_iff.mpr hB_ne)
  have hμ_notMem : (-1 / 2 : ℂ) ∉ Set.range z_nodes := by
    rintro ⟨j, hj⟩; fin_cases j <;> norm_num [z_nodes] at hj
  have hden_μ : Complex.barycentricDen z_nodes q (-1 / 2) = 0 := by
    rw [Complex.barycentricDen_def, Fin.sum_univ_two]; norm_num [z_nodes, q]
  exact ⟨E, A, B, 1, z_nodes, q, 3, -1 / 2, hz_inj, hreg,
    hdiag_unit 3 (by norm_num) (by norm_num), hB_ne, h1_ne, hz3_notMem, hden3_ne, hγ_pos,
    hμ_notMem,
    (barycentricDen_eq_zero_iff_exists_arrowhead_eigenvector hμ_notMem).mp hden_μ,
    hden_μ⟩

end Fin2Witness

end Papers.arxiv_2303_01015
