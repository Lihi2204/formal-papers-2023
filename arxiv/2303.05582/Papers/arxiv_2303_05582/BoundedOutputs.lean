module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicky Kouni, Yannis Panagakis,
   "Generalization analysis of an unfolding network for analysis-based Compressed Sensing",
   arXiv:2303.05582 (v3), https://arxiv.org/abs/2303.05582, DOI:
   https://doi.org/10.1016/j.acha.2025.101787. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05582.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unrolling Identities, Frame Operator Bounds, Perturbation Lemmas, and Bounded Outputs

Formalization of the ADMM-DAD unrolling equivalence, frame-operator spectral bounds, matrix
perturbation lemmas, and bounded intermediate-decoder output estimate for `arXiv:2303.05582v3`.

## Main declarations

- `Papers.«arxiv-2303.05582».admm_unrolling_layer1`,
  `Papers.«arxiv-2303.05582».admm_unrolling_step`: algebraic equivalence between the analysis-ADMM
  iterates `(x^{k+1}, z^{k+1}, u^{k+1})` and the unrolled ADMM-DAD layer and affine readout maps.
- `Papers.«arxiv-2303.05582».remark_phibound`: existence of positive frame bounds and spectral
  norm inequalities for any redundant analysis operator `Φ` with invertible `frameOpMat Φ`
  (`\label{phibound}`).
- `Papers.«arxiv-2303.05582».frobNorm_sampleMatY_le`: Frobenius-norm bound `‖Y‖_F ≤ √s * B_in` on
  bounded measurement batches (`\eqref{boundedin}`).
- `Papers.«arxiv-2303.05582».lemma_invab`, `Papers.«arxiv-2303.05582».lemma_invsubtract`:
  invertibility perturbation and resolvent difference bounds for sub-multiplicative matrix norms
  (`\label{invab}`, `\label{invsubtract}`).
- `Papers.«arxiv-2303.05582».isUnit_admmR`, `Papers.«arxiv-2303.05582».opNorm_admmR_inv_le`:
  invertibility of `admmR A ρ Φ` and spectral-norm inverse bound
  `opNorm (admmR A ρ Φ)⁻¹ ≤ qConst α ρ`.
- `Papers.«arxiv-2303.05582».prop_boundedoutput`: Frobenius-norm bound on `k`-layer intermediate
  decoder outputs `admmIntermediateDecoder A ρ lam Φ k Y` (`\label{boundedoutput}`).

## Source correspondence

Corresponds to `elsarticle_template_num_names.tex`
(`arXiv:2303.05582v3`):
- Notation (`L190`) and Remark `phibound` (`\label{phibound}`, `L328–330`): `remark_phibound`.
- Section `analcs` (`L237–285`): `admm_unrolling_layer1`, `admm_unrolling_step`.
- Section `boundsec` (`L401–452`): `frobNorm_sampleMatY_le` (`\eqref{boundedin}`), `lemma_invab`
  (`\label{invab}`), `lemma_invsubtract` (`\label{invsubtract}`), `isUnit_admmR`,
  `opNorm_admmR_inv_le`, and `prop_boundedoutput` (`\label{boundedoutput}`, Eq. (42)).
- Formalization note: Proposition `\ref{boundedoutput}` (`L429`, Eq. (44)) writes
  `q = ρ / (α - ρ * ‖Aᵀ A‖_{2→2})`, invoking Lemma `\ref{invab}` under
  `ρ * ‖S⁻¹‖_{2→2} * ‖Aᵀ A‖_{2→2} < 1` and misplacing `ρ`; because `Aᵀ A` is positive
  semidefinite and `ρ • Φᵀ Φ ⪰ (ρ * α) • I`, `admmR A ρ Φ` is unconditionally invertible with
  `opNorm (admmR A ρ Φ)⁻¹ ≤ (ρ * α)⁻¹ = qConst α ρ` for all `ρ > 0` and
  `Φ ∈ frameClass N n α β` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2303_05582

/-! ### 1. Matrix Perturbation Lemmas (Lemmas `invab`, `invsubtract`) -/

section MatrixPerturbation

/-- Sub-multiplicative matrix perturbation lemma (`\label{invab}`): if `nrm` is a nonnegative,
symmetric, sub-additive, sub-multiplicative matrix norm with `nrm X = 0 → X = 0`, `A` is
invertible, and `nrm A⁻¹ * nrm B < 1`, then `A + B` is invertible and
`nrm (A + B)⁻¹ ≤ nrm A⁻¹ / (1 - nrm A⁻¹ * nrm B)`. -/
theorem lemma_invab {n : ℕ} (nrm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hnrm_nonneg : ∀ X, 0 ≤ nrm X)
    (hnrm_zero : ∀ X, nrm X = 0 → X = 0)
    (hnrm_neg : ∀ X, nrm (-X) = nrm X)
    (hnrm_add : ∀ X Y, nrm (X + Y) ≤ nrm X + nrm Y)
    (hnrm_mul : ∀ X Y, nrm (X * Y) ≤ nrm X * nrm Y)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hAB : nrm A⁻¹ * nrm B < 1) :
    IsUnit (A + B) ∧ nrm (A + B)⁻¹ ≤ nrm A⁻¹ / (1 - nrm A⁻¹ * nrm B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAB_unit : IsUnit (A + B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_zero⟩
    let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i _ ↦ v i
    have hV_ne : V ≠ 0 := fun hV0 ↦ hv_ne <| funext fun i ↦ by
      simpa [V] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i) hV0
    have hV_pos : 0 < nrm V := lt_of_le_of_ne (hnrm_nonneg V) fun h0 ↦ hV_ne (hnrm_zero V h0.symm)
    have hABV : (A + B) * V = 0 := by ext i j; exact congrFun hv_zero i
    have hV_eq : V = -(A⁻¹ * B * V) := by
      have h1 : A⁻¹ * ((A + B) * V) = 0 := by rw [hABV, Matrix.mul_zero]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hAdet,
        ← Matrix.mul_assoc] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hle : nrm V ≤ nrm A⁻¹ * nrm B * nrm V := by
      calc nrm V = nrm (-(A⁻¹ * B * V)) := by conv_lhs => rw [hV_eq]
        _ = nrm (A⁻¹ * B * V) := hnrm_neg _
        _ ≤ nrm (A⁻¹ * B) * nrm V := hnrm_mul _ _
        _ ≤ nrm A⁻¹ * nrm B * nrm V :=
          mul_le_mul_of_nonneg_right (hnrm_mul A⁻¹ B) (hnrm_nonneg V)
    nlinarith
  refine ⟨hAB_unit, ?_⟩
  have hABdet : IsUnit (A + B).det := (Matrix.isUnit_iff_isUnit_det _).mp hAB_unit
  have hres : (A + B)⁻¹ = A⁻¹ - A⁻¹ * B * (A + B)⁻¹ := by
    have h1 : A⁻¹ * ((A + B) * (A + B)⁻¹) = A⁻¹ := by
      rw [Matrix.mul_nonsing_inv _ hABdet, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.nonsing_inv_mul_cancel_left _ _ hAdet,
      ← Matrix.mul_assoc] at h1
    exact eq_sub_of_add_eq h1
  have hbound : nrm (A + B)⁻¹ ≤ nrm A⁻¹ + nrm A⁻¹ * nrm B * nrm (A + B)⁻¹ := by
    calc nrm (A + B)⁻¹ = nrm (A⁻¹ + -(A⁻¹ * B * (A + B)⁻¹)) := by
            conv_lhs => rw [hres]; rw [sub_eq_add_neg]
      _ ≤ nrm A⁻¹ + nrm (-(A⁻¹ * B * (A + B)⁻¹)) := hnrm_add _ _
      _ = nrm A⁻¹ + nrm (A⁻¹ * B * (A + B)⁻¹) := by rw [hnrm_neg]
      _ ≤ nrm A⁻¹ + nrm (A⁻¹ * B) * nrm (A + B)⁻¹ := add_le_add_right (hnrm_mul _ _) _
      _ ≤ nrm A⁻¹ + nrm A⁻¹ * nrm B * nrm (A + B)⁻¹ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (hnrm_mul A⁻¹ B) (hnrm_nonneg _)) _
  rw [le_div_iff₀ (sub_pos.mpr hAB)]
  linarith

/-- Resolvent-identity difference bound (`\label{invsubtract}`) for any sub-multiplicative matrix
norm: if `A` and `B` are invertible, then `nrm (B⁻¹ - A⁻¹) ≤ nrm B⁻¹ * nrm A⁻¹ * nrm (A - B)`. -/
theorem lemma_invsubtract {n : ℕ} (nrm : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hnrm_nonneg : ∀ X, 0 ≤ nrm X)
    (hnrm_mul : ∀ X Y, nrm (X * Y) ≤ nrm X * nrm Y)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    nrm (B⁻¹ - A⁻¹) ≤ nrm B⁻¹ * nrm A⁻¹ * nrm (A - B) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdiff : B⁻¹ - A⁻¹ = B⁻¹ * (A - B) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc B⁻¹ A A⁻¹,
      Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hBdet,
      Matrix.one_mul]
  rw [hdiff]
  calc nrm (B⁻¹ * (A - B) * A⁻¹) ≤ nrm (B⁻¹ * (A - B)) * nrm A⁻¹ := hnrm_mul _ _
    _ ≤ nrm B⁻¹ * nrm (A - B) * nrm A⁻¹ :=
      mul_le_mul_of_nonneg_right (hnrm_mul B⁻¹ (A - B)) (hnrm_nonneg A⁻¹)
    _ = nrm B⁻¹ * nrm A⁻¹ * nrm (A - B) := by ring

end MatrixPerturbation

/-! ### 2. Frame Operator Spectral Bounds and Bounded Sample Inputs -/

section FrameAndSampleBounds

/-- Frobenius-norm bound on the sample measurement matrix `Y = sampleMatY S` under bounded inputs
`‖y_j‖_2 ≤ B_in` (Eq. `\eqref{boundedin}`, `L402`). -/
theorem frobNorm_sampleMatY_le {m n s : ℕ} {B_in : ℝ} (hB : 0 ≤ B_in)
    (S : Fin s → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
    (hS : ∀ j : Fin s, ‖(S j).2‖ ≤ B_in) :
    frobNorm (sampleMatY S) ≤ √(s : ℝ) * B_in := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp ?_
  rw [frobNorm_sq_eq_sum_col_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]
  calc (∑ j : Fin s, ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ sampleMatY S i j)‖ ^ 2)
      = ∑ j : Fin s, ‖(S j).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sampleMatY_col]
    _ ≤ ∑ _j : Fin s, B_in ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hS j) 2
    _ = (s : ℝ) * B_in ^ 2 := by simp

private lemma frameOp_analysisRow_eq_mulVec {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    FiniteFrame.frameOp ℝ (analysisRow Φ) x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (frameOpMat Φ *ᵥ x.ofLp) := by
  ext k
  rw [FiniteFrame.frameOp_apply]
  have hsum : (∑ i : Fin N, ⟪analysisRow Φ i, x⟫_ℝ • analysisRow Φ i).ofLp k =
      ∑ i : Fin N, ⟪analysisRow Φ i, x⟫_ℝ * Φ i k := by
    simp [analysisRow_def]
  rw [hsum]
  change ∑ i : Fin N, ⟪analysisRow Φ i, x⟫_ℝ * Φ i k = (frameOpMat Φ *ᵥ x.ofLp) k
  rw [frameOpMat_def, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [analysisRow_def, dotProduct, mul_comm]

/-- Spectral and frame-bound properties of an analysis operator `Φ` whose `S`-operator
`frameOpMat Φ = Φᵀ * Φ` is invertible and satisfies `opNorm (frameOpMat Φ) ≤ β`
(Notation `L190` and Remark `\ref{phibound}`, `L328–330`). -/
theorem remark_phibound {N n : ℕ} {β : ℝ} (hn0 : 0 < n) (hβ0 : 0 < β)
    {Φ : Matrix (Fin N) (Fin n) ℝ} (hS : IsUnit (frameOpMat Φ))
    (hβ : opNorm (frameOpMat Φ) ≤ β) :
    ∃ α : ℝ, 0 < α ∧ α ≤ β ∧ IsFrameWithBounds α β Φ ∧
      α ≤ opNorm (frameOpMat Φ) ∧ β⁻¹ ≤ opNorm (frameOpMat Φ)⁻¹ ∧
      opNorm (frameOpMat Φ)⁻¹ ≤ α⁻¹ ∧ opNorm Φ ≤ √β := by
  have hSdet : IsUnit (frameOpMat Φ).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set hsym := (FiniteFrame.isSelfAdjoint_frameOp (𝕜 := ℝ) (analysisRow Φ)).isSymmetric
  set b := hsym.eigenvectorBasis hn
  set ev := hsym.eigenvalues hn
  have hev_pos : ∀ j : Fin n, 0 < ev j := fun j ↦ by
    have hnorm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have heig : FiniteFrame.frameOp ℝ (analysisRow Φ) (b j) = (ev j) • b j :=
      hsym.apply_eigenvectorBasis hn j
    have hre : ev j = ∑ i : Fin N, ‖⟪analysisRow Φ i, b j⟫_ℝ‖ ^ 2 := by
      have h1 := FiniteFrame.re_inner_frameOp_self (𝕜 := ℝ) (analysisRow Φ) (b j)
      rw [heig, inner_smul_left, conj_trivial, RCLike.re_to_real,
        real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at h1
      exact h1
    refine lt_of_le_of_ne (hre ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ ?_
    have hmul0 : frameOpMat Φ *ᵥ (b j).ofLp = 0 := by
      have h2 : (EuclideanSpace.equiv (Fin n) ℝ).symm (frameOpMat Φ *ᵥ (b j).ofLp) = 0 := by
        rw [← frameOp_analysisRow_eq_mulVec, heig, ← h0, zero_smul]
      ext k; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp k) h2
    have hbj0 : (b j).ofLp = 0 := by
      calc (b j).ofLp = ((frameOpMat Φ)⁻¹ * frameOpMat Φ) *ᵥ (b j).ofLp := by
            rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
        _ = (frameOpMat Φ)⁻¹ *ᵥ (frameOpMat Φ *ᵥ (b j).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
    have hbj_zero : b j = 0 := by ext k; exact congrFun hbj0 k
    rw [hbj_zero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hev_le : ∀ j : Fin n, ev j ≤ opNorm (frameOpMat Φ) := fun j ↦ by
    have hnorm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have heig : FiniteFrame.frameOp ℝ (analysisRow Φ) (b j) = (ev j) • b j :=
      hsym.apply_eigenvectorBasis hn j
    have h1 := opNorm_mulVec_le (frameOpMat Φ) (b j)
    rw [← frameOp_analysisRow_eq_mulVec, heig, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hev_pos j), hnorm, mul_one, mul_one] at h1
    exact h1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn0⟩⟩
  set α := Finset.univ.inf' hne ev
  have hα_pos : 0 < α := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hev_pos j
  have hα_le_op : α ≤ opNorm (frameOpMat Φ) :=
    (Finset.inf'_le ev (Finset.mem_univ (⟨0, hn0⟩ : Fin n))).trans (hev_le ⟨0, hn0⟩)
  have hα_le_β : α ≤ β := hα_le_op.trans hβ
  have hFrame : IsFrameWithBounds α β Φ := by
    rw [isFrameWithBounds_iff]
    exact ⟨hα_pos, hα_le_β, (FiniteFrame.hasBounds_iff_eigenvalues hn).mpr ⟨hα_pos, hα_le_β,
      fun j ↦ ⟨Finset.inf'_le ev (Finset.mem_univ j), (hev_le j).trans hβ⟩⟩⟩
  have hinv_lo : β⁻¹ ≤ opNorm (frameOpMat Φ)⁻¹ := by
    let e₀ := b ⟨0, hn0⟩
    have he0_norm : ‖e₀‖ = 1 := b.orthonormal.norm_eq_one ⟨0, hn0⟩
    let w : EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm (frameOpMat Φ *ᵥ e₀.ofLp)
    have hw_le : ‖w‖ ≤ β := by
      have h1 := opNorm_mulVec_le (frameOpMat Φ) e₀
      rw [he0_norm, mul_one] at h1; exact h1.trans hβ
    have hinv_w : (EuclideanSpace.equiv (Fin n) ℝ).symm ((frameOpMat Φ)⁻¹ *ᵥ w.ofLp) = e₀ := by
      ext k
      have hm : (frameOpMat Φ)⁻¹ *ᵥ (frameOpMat Φ *ᵥ e₀.ofLp) = e₀.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
      exact congrFun hm k
    have h1 : 1 ≤ opNorm (frameOpMat Φ)⁻¹ * β :=
      calc (1 : ℝ) = ‖e₀‖ := he0_norm.symm
        _ = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((frameOpMat Φ)⁻¹ *ᵥ w.ofLp)‖ := by rw [hinv_w]
        _ ≤ opNorm (frameOpMat Φ)⁻¹ * ‖w‖ := opNorm_mulVec_le _ _
        _ ≤ opNorm (frameOpMat Φ)⁻¹ * β := mul_le_mul_of_nonneg_left hw_le (opNorm_nonneg _)
    exact (inv_le_iff_one_le_mul₀' hβ0).mpr (by simpa [mul_comm] using h1)
  have hinv_hi : opNorm (frameOpMat Φ)⁻¹ ≤ α⁻¹ := by
    refine opNorm_le_bound _ (inv_nonneg.mpr hα_pos.le) fun y ↦ ?_
    set x : EuclideanSpace ℝ (Fin n) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm ((frameOpMat Φ)⁻¹ *ᵥ y.ofLp)
    have hTx : FiniteFrame.frameOp ℝ (analysisRow Φ) x = y := by
      rw [frameOp_analysisRow_eq_mulVec]; ext k
      have hm : frameOpMat Φ *ᵥ ((frameOpMat Φ)⁻¹ *ᵥ y.ofLp) = y.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]
      exact congrFun hm k
    have hsq : (α * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [mul_pow, ← b.sum_sq_norm_inner_right x, ← b.sum_sq_norm_inner_right y, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hinner : ⟪b j, y⟫_ℝ = ev j * ⟪b j, x⟫_ℝ := by
        have heig : FiniteFrame.frameOp ℝ (analysisRow Φ) (b j) = (ev j) • b j :=
          hsym.apply_eigenvectorBasis hn j
        rw [← hTx, FiniteFrame.inner_frameOp_right, ← FiniteFrame.inner_frameOp_left, heig,
          inner_smul_left, conj_trivial]
      have hαj : α ≤ ev j := Finset.inf'_le ev (Finset.mem_univ j)
      simp only [Real.norm_eq_abs, sq_abs, hinner, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_pos.le hαj 2) (sq_nonneg _)
    have hax : α * ‖x‖ ≤ ‖y‖ :=
      (sq_le_sq₀ (mul_nonneg hα_pos.le (norm_nonneg x)) (norm_nonneg y)).mp hsq
    calc ‖x‖ = α⁻¹ * (α * ‖x‖) := by field_simp [hα_pos.ne']
      _ ≤ α⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr hα_pos.le)
  exact ⟨α, hα_pos, hα_le_β, hFrame, hα_le_op, hinv_lo, hinv_hi,
    opNorm_le_sqrt_of_isFrameWithBounds hFrame⟩

end FrameAndSampleBounds

/-! ### 3. Spectral Estimates for `admmR`, `admmW`, and Unrolling Equivalence -/

section ADMMBlockNorms

private lemma euclidean_mulVec_norm_sq_eq_dotProduct {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 =
      x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∀ i : Fin p,
      ‖((EuclideanSpace.equiv (Fin p) ℝ).symm (M *ᵥ x.ofLp)).ofLp i‖ ^ 2 =
        (M *ᵥ x.ofLp) i * (M *ᵥ x.ofLp) i := fun i ↦ by
    simp [Real.norm_eq_abs, sq]
  simp_rw [h1]
  change (M *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) = x.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma inner_admmR_mulVec {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ x.ofLp)⟫_ℝ =
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp)‖ ^ 2 +
        ρ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ x.ofLp)‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change star (admmR A ρ Φ *ᵥ x.ofLp) ⬝ᵥ x.ofLp = _
  rw [star_trivial, admmR_def, Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct,
    smul_dotProduct, smul_eq_mul, dotProduct_comm _ x.ofLp, dotProduct_comm _ x.ofLp,
    euclidean_mulVec_norm_sq_eq_dotProduct A x, euclidean_mulVec_norm_sq_eq_dotProduct Φ x]

private lemma rho_alpha_norm_sq_le_inner_admmR {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n)) :
    ρ * α * ‖x‖ ^ 2 ≤ ⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ x.ofLp)⟫_ℝ := by
  rw [inner_admmR_mulVec]
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨_, _, hbd⟩
  nlinarith [sq_nonneg ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ x.ofLp)‖, (hbd x).1]

/-- Invertibility of `admmR A ρ Φ = Aᵀ * A + ρ • (Φᵀ * Φ)` for any frame-bounded `Φ` and
`ρ > 0`. -/
theorem isUnit_admmR {m n N : ℕ} {α β ρ : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ : Matrix (Fin N) (Fin n) ℝ} (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) :
    IsUnit (admmR A ρ Φ) := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, _, _⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_zero⟩
  let x : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (by simpa [x] using congrArg (EuclideanSpace.equiv _ _) hx0)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hlo := rho_alpha_norm_sq_le_inner_admmR A hΦ hρ x
  have hzero : (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ x.ofLp) = 0 := by
    change (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ v) = 0
    rw [hv_zero, map_zero]
  rw [hzero, inner_zero_right] at hlo
  linarith [mul_pos (mul_pos hρ hα) hx_pos]

/-- Spectral-norm inverse bound `opNorm (admmR A ρ Φ)⁻¹ ≤ qConst α ρ` for any frame-bounded `Φ`
and `ρ > 0` (repaired Proposition `\ref{boundedoutput}`). -/
theorem opNorm_admmR_inv_le {m n N : ℕ} {α β ρ : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ : Matrix (Fin N) (Fin n) ℝ} (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) :
    opNorm (admmR A ρ Φ)⁻¹ ≤ qConst α ρ := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, _, _⟩
  have hRdet : IsUnit (admmR A ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ hρ)
  have hq0 : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  refine opNorm_le_bound _ hq0 fun y ↦ ?_
  set x : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm ((admmR A ρ Φ)⁻¹ *ᵥ y.ofLp)
  have hRx : (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ x.ofLp) = y := by
    ext i
    have hmul : admmR A ρ Φ *ᵥ ((admmR A ρ Φ)⁻¹ *ᵥ y.ofLp) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
    exact congrFun hmul i
  have hlo := rho_alpha_norm_sq_le_inner_admmR A hΦ hρ x
  rw [hRx] at hlo
  have hle : ρ * α * ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := hlo.trans (real_inner_le_norm x y)
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; exact mul_nonneg hq0 (norm_nonneg y)
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hstep : ρ * α * ‖x‖ ≤ ‖y‖ := by nlinarith
    rw [qConst_def]
    have hρα : 0 < ρ * α := mul_pos hρ hα
    calc ‖x‖ = (ρ * α)⁻¹ * (ρ * α * ‖x‖) := by field_simp [hρα.ne']
      _ ≤ (ρ * α)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hρα.le)

private lemma admmR_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) : (admmR A ρ Φ)ᵀ = admmR A ρ Φ := by
  rw [admmR_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

private lemma admmR_inv_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) : ((admmR A ρ Φ)⁻¹)ᵀ = (admmR A ρ Φ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, admmR_transpose]

private lemma admmW_transpose {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) : (admmW A ρ Φ)ᵀ = admmW A ρ Φ := by
  rw [admmW_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, admmR_inv_transpose, Matrix.mul_assoc]

/-- Spectral-norm bound `opNorm (Φ * (admmR A ρ Φ)⁻¹) ≤ √(qConst α ρ / ρ)` for frame-bounded `Φ`
and `ρ > 0`. -/
theorem opNorm_phi_mul_admmR_inv_le {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) :
    opNorm (Φ * (admmR A ρ Φ)⁻¹) ≤ √(qConst α ρ / ρ) := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, _, _⟩
  have hRdet : IsUnit (admmR A ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ hρ)
  have hq_nonneg : 0 ≤ qConst α ρ := by rw [qConst_def]; exact inv_nonneg.mpr (mul_pos hρ hα).le
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  set u : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm ((admmR A ρ Φ)⁻¹ *ᵥ y.ofLp)
  have hΦu : (Φ * (admmR A ρ Φ)⁻¹) *ᵥ y.ofLp = Φ *ᵥ u.ofLp := by
    rw [← Matrix.mulVec_mulVec]; rfl
  rw [hΦu]
  have hRu : (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ u.ofLp) = y := by
    ext i
    have hmul : admmR A ρ Φ *ᵥ ((admmR A ρ Φ)⁻¹ *ᵥ y.ofLp) = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
    exact congrFun hmul i
  have hinner := inner_admmR_mulVec A ρ Φ u
  rw [hRu] at hinner
  have hu_le : ‖u‖ ≤ qConst α ρ * ‖y‖ :=
    (opNorm_mulVec_le (admmR A ρ Φ)⁻¹ y).trans
      (mul_le_mul_of_nonneg_right (opNorm_admmR_inv_le A hΦ hρ) (norm_nonneg y))
  have hρΦ_le : ρ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ u.ofLp)‖ ^ 2 ≤
      qConst α ρ * ‖y‖ ^ 2 := by
    have h1 : ρ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ u.ofLp)‖ ^ 2 ≤ ⟪u, y⟫_ℝ := by
      linarith [sq_nonneg ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp)‖]
    have h3 : ‖u‖ * ‖y‖ ≤ qConst α ρ * ‖y‖ ^ 2 := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hu_le (norm_nonneg y)).trans_eq (by ring)
    exact h1.trans ((real_inner_le_norm u y).trans h3)
  have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ u.ofLp)‖ ^ 2 ≤
      (√(qConst α ρ / ρ) * ‖y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hq_nonneg hρ.le), div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))).mp hsq

/-- Spectral-norm bound `opNorm ((admmR A ρ Φ)⁻¹ * Φᵀ) ≤ √(qConst α ρ / ρ)` for frame-bounded `Φ`
and `ρ > 0`. -/
theorem opNorm_admmR_inv_mul_phi_transpose_le {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) :
    opNorm ((admmR A ρ Φ)⁻¹ * Φᵀ) ≤ √(qConst α ρ / ρ) := by
  have hT : ((admmR A ρ Φ)⁻¹ * Φᵀ)ᵀ = Φ * (admmR A ρ Φ)⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, admmR_inv_transpose]
  rw [← opNorm_transpose, hT]
  exact opNorm_phi_mul_admmR_inv_le A hΦ hρ

private lemma admmW_mulVec_norm_sq_le_inner {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)‖ ^ 2 ≤
      ⟪z, (EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)⟫_ℝ := by
  have hRdet : IsUnit (admmR A ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ hρ)
  set u : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm ((admmR A ρ Φ)⁻¹ *ᵥ (Φᵀ *ᵥ z.ofLp))
  have hWz : admmW A ρ Φ *ᵥ z.ofLp = ρ • (Φ *ᵥ u.ofLp) := by
    rw [admmW_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
  have hRu : admmR A ρ Φ *ᵥ u.ofLp = Φᵀ *ᵥ z.ofLp := by
    change admmR A ρ Φ *ᵥ ((admmR A ρ Φ)⁻¹ *ᵥ (Φᵀ *ᵥ z.ofLp)) = Φᵀ *ᵥ z.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
  have hlhs : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)‖ ^ 2 =
      ρ * (ρ * ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (Φ *ᵥ u.ofLp)‖ ^ 2) := by
    rw [hWz, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]; ring
  have hrhs : ⟪z, (EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)⟫_ℝ =
      ρ * ⟪u, (EuclideanSpace.equiv (Fin n) ℝ).symm (admmR A ρ Φ *ᵥ u.ofLp)⟫_ℝ := by
    rw [hWz, map_smul, inner_smul_right]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change star (Φ *ᵥ u.ofLp) ⬝ᵥ z.ofLp = star (admmR A ρ Φ *ᵥ u.ofLp) ⬝ᵥ u.ofLp
    rw [star_trivial, star_trivial, hRu, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [hlhs, hrhs, inner_admmR_mulVec]
  nlinarith [sq_nonneg ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp)‖]

private lemma admmW_mulVec_norm_le {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)‖ ≤ ‖z‖ := by
  have h3 := (admmW_mulVec_norm_sq_le_inner A hΦ hρ z).trans (real_inner_le_norm z _)
  set w := ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ z.ofLp)‖
  by_cases hw : w = 0
  · rw [hw]; exact norm_nonneg z
  · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)]

/-- Contraction bound `opNorm (admmW A ρ Φ) ≤ 1` for frame-bounded `Φ` and `ρ > 0`. -/
theorem opNorm_admmW_le_one {m n N : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) :
    opNorm (admmW A ρ Φ) ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simpa only [one_mul] using admmW_mulVec_norm_le A hΦ hρ z

private lemma inner_admmW_comm {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ρ : ℝ)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, (EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ y.ofLp)⟫_ℝ =
      ⟪y, (EuclideanSpace.equiv (Fin N) ℝ).symm (admmW A ρ Φ *ᵥ x.ofLp)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change star (admmW A ρ Φ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = star (admmW A ρ Φ *ᵥ x.ofLp) ⬝ᵥ y.ofLp
  rw [star_trivial, star_trivial, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, admmW_transpose, dotProduct_comm]

private lemma frobNorm_sq_eq_blocks {N s : ℕ} (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm V ^ 2 = frobNorm V.toRows₁ ^ 2 + frobNorm V.toRows₂ ^ 2 := by
  conv_lhs => rw [← Matrix.fromRows_toRows V]
  exact frobNorm_fromRows_sq _ _

/-- Frobenius norm of `[X ; 0]` equals `frobNorm X`. -/
theorem frobNorm_fromRows_zero_right {N s : ℕ} (X : Matrix (Fin N) (Fin s) ℝ) :
    frobNorm (Matrix.fromRows X (0 : Matrix (Fin N) (Fin s) ℝ)) = frobNorm X := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg X)).mp ?_
  rw [frobNorm_fromRows_sq, frobNorm_zero]; ring

/-- Frobenius norm of `[-X ; X]` equals `√2 * frobNorm X`. -/
theorem frobNorm_fromRows_neg_self {N s : ℕ} (X : Matrix (Fin N) (Fin s) ℝ) :
    frobNorm (Matrix.fromRows (-X) X) = √2 * frobNorm X := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg X))).mp ?_
  rw [frobNorm_fromRows_sq, frobNorm_neg, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private lemma fromCols_mul_eq {p N s : ℕ} (M₁ M₂ : Matrix (Fin p) (Fin N) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    Matrix.fromCols M₁ M₂ * V = M₁ * V.toRows₁ + M₂ * V.toRows₂ := by
  conv_lhs => rw [← Matrix.fromRows_toRows V]
  exact Matrix.fromCols_mul_fromRows M₁ M₂ V.toRows₁ V.toRows₂

/-- Action of `admmIPrime N = [I ; 0]` by left multiplication. -/
theorem admmIPrime_mul {N s : ℕ} (X : Matrix (Fin N) (Fin s) ℝ) :
    admmIPrime N * X = Matrix.fromRows X (0 : Matrix (Fin N) (Fin s) ℝ) := by
  rw [admmIPrime_def, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]

/-- Action of `admmIDoublePrime N = [-I ; I]` by left multiplication. -/
theorem admmIDoublePrime_mul {N s : ℕ} (X : Matrix (Fin N) (Fin s) ℝ) :
    admmIDoublePrime N * X = Matrix.fromRows (-X) X := by
  rw [admmIDoublePrime_def, Matrix.fromRows_mul, Matrix.neg_mul, Matrix.one_mul]

/-- First-layer ADMM unrolling equivalence (Section `analcs`, Eqs. (6)–(8), (19), (22)):
starting from `z⁰ = 0` and `u⁰ = 0`, the first ADMM iterate
`x₁ = (admmR A ρ Φ)⁻¹ * (Aᵀ * Y)`, `z₁ = matSoftThreshold (lam / ρ) (Φ * x₁)`,
`u₁ = Φ * x₁ - z₁` solves the normal equation `admmR A ρ Φ * x₁ = Aᵀ * Y` and satisfies
`admmLayer1 A ρ lam Φ Y = Matrix.fromRows u₁ z₁` and `admmAffineMap A ρ Φ Y 0 = x₁`. -/
theorem admm_unrolling_layer1 {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    let x₁ := (admmR A ρ Φ)⁻¹ * (Aᵀ * Y)
    let z₁ := matSoftThreshold (lam / ρ) (Φ * x₁)
    let u₁ := Φ * x₁ - z₁
    admmR A ρ Φ * x₁ = Aᵀ * Y ∧
      admmLayer1 A ρ lam Φ Y = Matrix.fromRows u₁ z₁ ∧
      admmAffineMap A ρ Φ Y 0 = x₁ := by
  have hRdet : IsUnit (admmR A ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ hρ)
  dsimp only
  have hx1 : (admmR A ρ Φ)⁻¹ * (Aᵀ * Y) = admmTau A ρ Φ Y := by
    rw [admmTau_def, Matrix.mul_assoc]
  have hΦx1 : Φ * ((admmR A ρ Φ)⁻¹ * (Aᵀ * Y)) = admmB A ρ Φ Y := by rw [hx1, admmB_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
  · rw [hΦx1, admmLayer1_def, admmIPrime_mul, admmIDoublePrime_mul]
    ext (i | i) j <;> simp [sub_eq_add_neg]
  · rw [admmAffineMap_def, Matrix.mul_zero, zero_add, hx1]

/-- Subsequent-layer ADMM unrolling equivalence (Section `analcs`, Eqs. (6)–(9), (20), (22)):
for `v = Matrix.fromRows u z`, the next ADMM iterate
`x_next = (admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u)))`,
`z_next = matSoftThreshold (lam / ρ) (Φ * x_next - u)`,
`u_next = u + Φ * x_next - z_next` solves
`admmR A ρ Φ * x_next = Aᵀ * Y + ρ • (Φᵀ * (z - u))` and satisfies
`x_next = admmAffineMap A ρ Φ Y v` and
`admmLayerStep A ρ lam Φ Y v = Matrix.fromRows u_next z_next`. -/
theorem admm_unrolling_step {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (Y : Matrix (Fin m) (Fin s) ℝ)
    (u z : Matrix (Fin N) (Fin s) ℝ) :
    let v := Matrix.fromRows u z
    let x_next := (admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u)))
    let z_next := matSoftThreshold (lam / ρ) (Φ * x_next - u)
    let u_next := u + Φ * x_next - z_next
    admmR A ρ Φ * x_next = Aᵀ * Y + ρ • (Φᵀ * (z - u)) ∧
      x_next = admmAffineMap A ρ Φ Y v ∧
      admmLayerStep A ρ lam Φ Y v = Matrix.fromRows u_next z_next := by
  have hRdet : IsUnit (admmR A ρ Φ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_admmR A hΦ hρ)
  dsimp only
  have hx : (admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u))) =
      admmAffineMap A ρ Φ Y (Matrix.fromRows u z) := by
    rw [admmAffineMap_def, admmCPhi_def, Matrix.fromCols_mul_fromRows, admmTau_def]
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
      smul_sub, Matrix.mul_assoc]
    abel
  have hΦx : Φ * ((admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u)))) =
      admmB A ρ Φ Y + admmW A ρ Φ * (z - u) := by
    rw [admmB_def, admmTau_def, admmW_def]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have htheta : Φ * ((admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u)))) - u =
      admmTheta A ρ Φ * Matrix.fromRows u z + admmB A ρ Φ Y := by
    rw [hΦx, admmTheta_def, Matrix.fromCols_mul_fromRows, Matrix.sub_mul, Matrix.neg_mul,
      Matrix.one_mul, Matrix.mul_sub]
    abel
  have hlambda : u + Φ * ((admmR A ρ Φ)⁻¹ * (Aᵀ * Y + ρ • (Φᵀ * (z - u)))) =
      admmLambda A ρ Φ * Matrix.fromRows u z + admmB A ρ Φ Y := by
    rw [hΦx, admmLambda_def, Matrix.fromCols_mul_fromRows, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub]
    abel
  refine ⟨?_, hx, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul]
  · rw [admmLayerStep_def, admmThetaTilde_def, Matrix.fromRows_mul, Matrix.zero_mul,
      admmIPrime_mul, admmIDoublePrime_mul, htheta, hlambda]
    ext (i | i) j <;> simp [sub_eq_add_neg, add_assoc]

/-! ### 4. Bounded Intermediate-Decoder Outputs (Proposition `boundedoutput`) -/

/-- Contraction bound `frobNorm (admmLambda A ρ Φ * V) ≤ frobNorm V` for frame-bounded `Φ` and
`ρ > 0`. -/
theorem frobNorm_admmLambda_mul_le {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (admmLambda A ρ Φ * V) ≤ frobNorm V := by
  rw [admmLambda_def, fromCols_mul_eq]
  have hmat : (1 - admmW A ρ Φ) * V.toRows₁ + admmW A ρ Φ * V.toRows₂ =
      V.toRows₁ + admmW A ρ Φ * (V.toRows₂ - V.toRows₁) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; abel
  rw [hmat]
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg V)).mp ?_
  rw [frobNorm_sq_eq_blocks, frobNorm_sq_eq_sum_col_norm_sq, frobNorm_sq_eq_sum_col_norm_sq,
    frobNorm_sq_eq_sum_col_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let x : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ V.toRows₁ i j)
  let y : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i ↦ V.toRows₂ i j)
  let W : Matrix (Fin N) (Fin N) ℝ := admmW A ρ Φ
  let Wd : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ (y - x).ofLp)
  have hcol : (EuclideanSpace.equiv (Fin N) ℝ).symm
      (fun i ↦ (V.toRows₁ + W * (V.toRows₂ - V.toRows₁)) i j) = x + Wd := by
    ext i
    change V.toRows₁ i j + (W * (V.toRows₂ - V.toRows₁)) i j =
      V.toRows₁ i j + (W *ᵥ (y - x).ofLp) i
    simp [x, y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, norm_add_sq_real]
  have hWd_sq : ‖Wd‖ ^ 2 ≤ ⟪y - x, Wd⟫_ℝ := admmW_mulVec_norm_sq_le_inner A hΦ hρ (y - x)
  have hinner_expand : 2 * ⟪x, Wd⟫_ℝ + ⟪y - x, Wd⟫_ℝ =
      ⟪y, (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ y.ofLp)⟫_ℝ -
        ⟪x, (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ x.ofLp)⟫_ℝ := by
    have hWd_eq : Wd = (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ y.ofLp) -
        (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ x.ofLp) := by
      ext i; simp [Wd, Matrix.mulVec_sub]
    rw [hWd_eq, inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [inner_admmW_comm A ρ Φ x y]
  have hWx_nonneg : 0 ≤ ⟪x, (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ x.ofLp)⟫_ℝ :=
    (sq_nonneg _).trans (admmW_mulVec_norm_sq_le_inner A hΦ hρ x)
  have hWy_le : ⟪y, (EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ y.ofLp)⟫_ℝ ≤ ‖y‖ ^ 2 := by
    nlinarith [real_inner_le_norm y ((EuclideanSpace.equiv (Fin N) ℝ).symm (W *ᵥ y.ofLp)),
      admmW_mulVec_norm_le A hΦ hρ y, norm_nonneg y]
  linarith

/-- Frobenius-norm bound `frobNorm (admmTheta A ρ Φ * V) ≤ (5 / 2) * frobNorm V` for frame-bounded
`Φ` and `ρ > 0`. -/
theorem frobNorm_admmTheta_mul_le {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (admmTheta A ρ Φ * V) ≤ (5 / 2 : ℝ) * frobNorm V := by
  rw [admmTheta_def, fromCols_mul_eq]
  have hdecomp : (-1 - admmW A ρ Φ) * V.toRows₁ + admmW A ρ Φ * V.toRows₂ =
      -V.toRows₁ + admmW A ρ Φ * (V.toRows₂ - V.toRows₁) := by
    rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_sub]; abel
  rw [hdecomp]
  have h1 : frobNorm (-V.toRows₁ + admmW A ρ Φ * (V.toRows₂ - V.toRows₁)) ≤
      frobNorm V.toRows₁ + frobNorm (admmW A ρ Φ * (V.toRows₂ - V.toRows₁)) := by
    simpa only [frobNorm_neg] using frobNorm_add_le (-V.toRows₁) _
  have h2 : frobNorm (admmW A ρ Φ * (V.toRows₂ - V.toRows₁)) ≤
      frobNorm V.toRows₂ + frobNorm V.toRows₁ := by
    calc frobNorm (admmW A ρ Φ * (V.toRows₂ - V.toRows₁))
        ≤ opNorm (admmW A ρ Φ) * frobNorm (V.toRows₂ - V.toRows₁) :=
          frobNorm_mul_le_opNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm (V.toRows₂ - V.toRows₁) :=
          mul_le_mul_of_nonneg_right (opNorm_admmW_le_one A hΦ hρ) (frobNorm_nonneg _)
      _ = frobNorm (V.toRows₂ - V.toRows₁) := one_mul _
      _ ≤ frobNorm V.toRows₂ + frobNorm V.toRows₁ := frobNorm_sub_le _ _
  have h3 : 2 * frobNorm V.toRows₁ + frobNorm V.toRows₂ ≤ (5 / 2 : ℝ) * frobNorm V := by
    refine (sq_le_sq₀ (by linarith [frobNorm_nonneg V.toRows₁, frobNorm_nonneg V.toRows₂])
      (mul_nonneg (by norm_num) (frobNorm_nonneg V))).mp ?_
    rw [mul_pow, frobNorm_sq_eq_blocks]
    nlinarith [sq_nonneg (frobNorm V.toRows₁ - 2 * frobNorm V.toRows₂),
      sq_nonneg (frobNorm V.toRows₁), sq_nonneg (frobNorm V.toRows₂)]
  linarith

/-- Frobenius-norm bound on `[-M | M] * V` in terms of `opNorm M` and `frobNorm V`. -/
theorem frobNorm_fromCols_neg_self_mul_le {p N s : ℕ} (M : Matrix (Fin p) (Fin N) ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (Matrix.fromCols (-M) M * V) ≤ √2 * opNorm M * frobNorm V := by
  rw [fromCols_mul_eq]
  have hdecomp : (-M) * V.toRows₁ + M * V.toRows₂ = M * (V.toRows₂ - V.toRows₁) := by
    rw [Matrix.neg_mul, Matrix.mul_sub]; abel
  rw [hdecomp]
  have h1 := frobNorm_mul_le_opNorm_mul_frobNorm M (V.toRows₂ - V.toRows₁)
  have h2 : frobNorm (V.toRows₂ - V.toRows₁) ≤ √2 * frobNorm V := by
    refine (frobNorm_sub_le V.toRows₂ V.toRows₁).trans ?_
    refine (sq_le_sq₀ (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg 2) (frobNorm_nonneg V))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), frobNorm_sq_eq_blocks]
    nlinarith [sq_nonneg (frobNorm V.toRows₂ - frobNorm V.toRows₁)]
  calc frobNorm (M * (V.toRows₂ - V.toRows₁))
      ≤ opNorm M * frobNorm (V.toRows₂ - V.toRows₁) := h1
    _ ≤ opNorm M * (√2 * frobNorm V) := mul_le_mul_of_nonneg_left h2 (opNorm_nonneg M)
    _ = √2 * opNorm M * frobNorm V := by ring

private lemma frobNorm_matSoftThreshold_le {p q : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (X : Matrix (Fin p) (Fin q) ℝ) :
    frobNorm (matSoftThreshold τ X) ≤ frobNorm X := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg X)).mp ?_
  rw [frobNorm_sq, frobNorm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [matSoftThreshold_apply]
  exact sq_le_sq.mpr (Real.abs_softThreshold_le_abs hτ (X i j))

private lemma frobNorm_admmLayer1_le {m n N s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmLayer1 A ρ lam Φ Y) ≤ frobNorm (admmB A ρ Φ Y) := by
  have hτ : 0 ≤ lam / ρ := div_nonneg hlam.le hρ.le
  rw [admmLayer1_def, admmIPrime_mul, admmIDoublePrime_mul]
  have hadd : Matrix.fromRows (admmB A ρ Φ Y) (0 : Matrix (Fin N) (Fin s) ℝ) +
      Matrix.fromRows (-matSoftThreshold (lam / ρ) (admmB A ρ Φ Y))
        (matSoftThreshold (lam / ρ) (admmB A ρ Φ Y)) =
      Matrix.fromRows (admmB A ρ Φ Y - matSoftThreshold (lam / ρ) (admmB A ρ Φ Y))
        (matSoftThreshold (lam / ρ) (admmB A ρ Φ Y)) := by
    ext (i | i) j <;> simp [sub_eq_add_neg]
  rw [hadd]
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [frobNorm_fromRows_sq, frobNorm_sq, frobNorm_sq, frobNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, matSoftThreshold_apply]
  have h := Real.firmly_nonexpansive_softThreshold hτ (admmB A ρ Φ Y i j) 0
  rw [Real.softThreshold_zero_right_of_nonneg hτ, sub_zero, sub_zero, sub_zero] at h
  linarith

private lemma frobNorm_admmB_le_tight {m n N s : ℕ} {α β ρ : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmB A ρ Φ Y) ≤ √(qConst α ρ / ρ) * opNorm A * frobNorm Y := by
  rw [admmB_def, admmTau_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  calc frobNorm (Φ * (admmR A ρ Φ)⁻¹ * Aᵀ * Y)
      ≤ opNorm (Φ * (admmR A ρ Φ)⁻¹ * Aᵀ) * frobNorm Y :=
        frobNorm_mul_le_opNorm_mul_frobNorm _ _
    _ ≤ opNorm (Φ * (admmR A ρ Φ)⁻¹) * opNorm Aᵀ * frobNorm Y :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (frobNorm_nonneg Y)
    _ = opNorm (Φ * (admmR A ρ Φ)⁻¹) * opNorm A * frobNorm Y := by rw [opNorm_transpose]
    _ ≤ √(qConst α ρ / ρ) * opNorm A * frobNorm Y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (opNorm_phi_mul_admmR_inv_le A hΦ hρ) (opNorm_nonneg A))
          (frobNorm_nonneg Y)

/-- Comparison `√(qConst α ρ / ρ) ≤ qConst α ρ * √β` for `0 < α ≤ β` and `0 < ρ`. -/
theorem sqrt_q_div_rho_le_q_sqrt_beta {α β ρ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) :
    √(qConst α ρ / ρ) ≤ qConst α ρ * √β := by
  rw [qConst_def]
  have hβ : 0 ≤ β := hα.le.trans hαβ
  have hq0 : 0 ≤ (ρ * α)⁻¹ := inv_nonneg.mpr (mul_pos hρ hα).le
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hq0 (Real.sqrt_nonneg β))).mp ?_
  rw [Real.sq_sqrt (div_nonneg hq0 hρ.le), mul_pow, Real.sq_sqrt hβ]
  have h1 : (ρ * α)⁻¹ / ρ = α / (ρ * α) ^ 2 := by field_simp [hρ.ne', hα.ne']
  have h2 : (ρ * α)⁻¹ ^ 2 * β = β / (ρ * α) ^ 2 := by ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hαβ (sq_nonneg _)

private lemma sqrt_two_le_three_halves : √(2 : ℝ) ≤ 3 / 2 := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp ?_
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma frobNorm_admmLayerStep_le {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (hlam : 0 < lam)
    (Y : Matrix (Fin m) (Fin s) ℝ) (V : Matrix (Fin N ⊕ Fin N) (Fin s) ℝ) :
    frobNorm (admmLayerStep A ρ lam Φ Y V) ≤
      (19 / 4 : ℝ) * frobNorm V + (5 / 2 : ℝ) * frobNorm (admmB A ρ Φ Y) := by
  have hτ : 0 ≤ lam / ρ := div_nonneg hlam.le hρ.le
  rw [admmLayerStep_def, admmThetaTilde_def, Matrix.fromRows_mul, Matrix.zero_mul,
    admmIPrime_mul, admmIDoublePrime_mul]
  have htri1 := frobNorm_add_le
    (Matrix.fromRows (admmLambda A ρ Φ * V) (0 : Matrix (Fin N) (Fin s) ℝ) +
      Matrix.fromRows (admmB A ρ Φ Y) (0 : Matrix (Fin N) (Fin s) ℝ))
    (Matrix.fromRows (-matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y))
      (matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y)))
  have htri2 := frobNorm_add_le
    (Matrix.fromRows (admmLambda A ρ Φ * V) (0 : Matrix (Fin N) (Fin s) ℝ))
    (Matrix.fromRows (admmB A ρ Φ Y) (0 : Matrix (Fin N) (Fin s) ℝ))
  rw [frobNorm_fromRows_zero_right, frobNorm_fromRows_zero_right] at htri2
  rw [frobNorm_fromRows_neg_self] at htri1
  have hsoft : frobNorm (matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y)) ≤
      (5 / 2 : ℝ) * frobNorm V + frobNorm (admmB A ρ Φ Y) := by
    calc frobNorm (matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y))
        ≤ frobNorm (admmTheta A ρ Φ * V + admmB A ρ Φ Y) := frobNorm_matSoftThreshold_le hτ _
      _ ≤ frobNorm (admmTheta A ρ Φ * V) + frobNorm (admmB A ρ Φ Y) := frobNorm_add_le _ _
      _ ≤ (5 / 2 : ℝ) * frobNorm V + frobNorm (admmB A ρ Φ Y) :=
          add_le_add_left (frobNorm_admmTheta_mul_le A hΦ hρ V) _
  nlinarith [frobNorm_admmLambda_mul_le A hΦ hρ V, sqrt_two_le_three_halves,
    frobNorm_nonneg (matSoftThreshold (lam / ρ) (admmTheta A ρ Φ * V + admmB A ρ Φ Y)),
    frobNorm_nonneg V, frobNorm_nonneg (admmB A ρ Φ Y)]

/-- Lower bound `9 ≤ gConst α β ρ` for valid frame bounds `0 < α ≤ β` and `0 < ρ`. -/
theorem gConst_ge_nine {α β ρ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hρ : 0 < ρ) :
    9 ≤ gConst α β ρ := by
  rw [gConst_def, qConst_def]
  have h1 : β * (ρ * α)⁻¹ * ρ = β / α := by field_simp [hρ.ne', hα.ne']
  linarith [(one_le_div hα).mpr hαβ]

/-- Sharpened Frobenius-norm bound on `admmIntermediateDecoder A ρ lam Φ k Y` in terms of
`√(qConst α ρ / ρ)` and `gConst α β ρ` for `1 ≤ k`. -/
theorem frobNorm_admmIntermediateDecoder_le_tight {m n N s : ℕ} {α β ρ lam : ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {Φ : Matrix (Fin N) (Fin n) ℝ}
    (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (hlam : 0 < lam)
    (Y : Matrix (Fin m) (Fin s) ℝ) :
    ∀ k : ℕ, 1 ≤ k →
      frobNorm (admmIntermediateDecoder A ρ lam Φ k Y) ≤
        (5 / 2 : ℝ) * √(qConst α ρ / ρ) * opNorm A * frobNorm Y *
          ∑ i ∈ Finset.range k, gConst α β ρ ^ i := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, hαβ, _⟩
  have hG9 : 9 ≤ gConst α β ρ := gConst_ge_nine hα hαβ hρ
  have hB : frobNorm (admmB A ρ Φ Y) ≤ √(qConst α ρ / ρ) * opNorm A * frobNorm Y :=
    frobNorm_admmB_le_tight A hΦ hρ Y
  have hC0 : 0 ≤ √(qConst α ρ / ρ) * opNorm A * frobNorm Y :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg A)) (frobNorm_nonneg Y)
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [admmIntermediateDecoder_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      exact (frobNorm_admmLayer1_le A hρ hlam Φ Y).trans (by linarith)
    | succ k' =>
      rw [admmIntermediateDecoder_succ_succ]
      have hih := ih (Nat.succ_le_succ (Nat.zero_le k'))
      have hstep := frobNorm_admmLayerStep_le A hΦ hρ hlam Y
        (admmIntermediateDecoder A ρ lam Φ (k' + 1) Y)
      have hsum_step : ∑ i ∈ Finset.range (k' + 2), gConst α β ρ ^ i =
          1 + gConst α β ρ * ∑ i ∈ Finset.range (k' + 1), gConst α β ρ ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [pow_succ']; ring
      have hS0 : 0 ≤ ∑ i ∈ Finset.range (k' + 1), gConst α β ρ ^ i :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
      rw [hsum_step]
      nlinarith [frobNorm_nonneg (admmIntermediateDecoder A ρ lam Φ (k' + 1) Y)]

/-- Frobenius-norm bound on `k`-layer intermediate decoder outputs `admmIntermediateDecoder` for
`1 ≤ k` (Proposition `\ref{boundedoutput}`, Eq. (42)). -/
theorem prop_boundedoutput {m n N s : ℕ} {α β ρ lam : ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Φ : Matrix (Fin N) (Fin n) ℝ} (hΦ : IsFrameWithBounds α β Φ) (hρ : 0 < ρ) (hlam : 0 < lam)
    (k : ℕ) (hk : 1 ≤ k) (Y : Matrix (Fin m) (Fin s) ℝ) :
    frobNorm (admmIntermediateDecoder A ρ lam Φ k Y) ≤
      3 * opNorm A * frobNorm Y * qConst α ρ * √β *
        ∑ i ∈ Finset.range k, 3 ^ i * (1 + 2 * qConst α ρ * ρ * β) ^ i := by
  rcases isFrameWithBounds_iff_mulVec.mp hΦ with ⟨hα, hαβ, _⟩
  have htight := frobNorm_admmIntermediateDecoder_le_tight A hΦ hρ hlam Y k hk
  have hsq := sqrt_q_div_rho_le_q_sqrt_beta hα hαβ hρ
  have hsum_eq : (∑ i ∈ Finset.range k, gConst α β ρ ^ i) =
      ∑ i ∈ Finset.range k, 3 ^ i * (1 + 2 * qConst α ρ * ρ * β) ^ i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [gConst_def, ← mul_pow]; congr 1; ring
  rw [hsum_eq] at htight
  set S := ∑ i ∈ Finset.range k, 3 ^ i * (1 + 2 * qConst α ρ * ρ * β) ^ i
  have hS0 : 0 ≤ S := by
    rw [← hsum_eq]
    have hG9 := gConst_ge_nine hα hαβ hρ
    exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by linarith) _
  have hAY0 : 0 ≤ opNorm A * frobNorm Y * S :=
    mul_nonneg (mul_nonneg (opNorm_nonneg A) (frobNorm_nonneg Y)) hS0
  have hqβ0 : 0 ≤ qConst α ρ * √β := by
    rw [qConst_def]; exact mul_nonneg (inv_nonneg.mpr (mul_pos hρ hα).le) (Real.sqrt_nonneg β)
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 / 2)) hAY0
  have h2 := mul_le_mul_of_nonneg_right (by norm_num : (5 / 2 : ℝ) ≤ 3) (mul_nonneg hqβ0 hAY0)
  linarith

end ADMMBlockNorms

end Papers.arxiv_2303_05582
