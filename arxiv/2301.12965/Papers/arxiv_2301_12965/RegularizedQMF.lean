module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2301_12965.Reformulation

import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Regularized Quadratic Matrix Factorization, Lemma 1, and Proposition 2

Regularized quadratic matrix factorization (RQMF), Lemma 1 positive definiteness of the
regularized Gram matrix, closed-form ridge optimality, Proposition 2 reconstruction-error
superiority over linear matrix factorization, and existence of global minimizers for Zhai, Chen,
and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `rqmfGram`, `lemma_1`, `rqmfGram_quad_decomp_lower_bound`: regularized Gram matrix
  `T(Φ) T(Φ)ᵀ + λ J Jᵀ`, Lemma 1 (positive definiteness of the Gram matrix and
  `Jᵀ (T(Φ) T(Φ)ᵀ + λ J Jᵀ)⁻¹ J`), and the quantitative `A₁ + A₂ + A₃` spectral lower bound.
* `argMin_rqmfLoss_phi_iff`, `weighted_ridge_sub_opt`, `rqmfLoss_sub_rqmfBestR`,
  `rqmfBestR_unique_min`: separability of `Φ`-minimization and closed-form unique ridge
  optimality `\eqref{equ:41}`.
* `proposition_2`, `exists_rqmf_global_min`, `qmfLoss_linearFactor_sub_opt`,
  `exists_lmf_global_min`: RQMF memorization superiority over linear matrix factorization
  (Proposition 2) and existence of global minimizers over the compact Stiefel-centered set `G`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:3}` (Lemma `\ref{lma:1}`,
  Proposition `\ref{prop:7}`, `\eqref{equ:39}`, `\eqref{equ:40}`, and `\eqref{equ:41}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix

/-! ### 1. Regularized Gram Matrix and Lemma 1 -/

/-- Regularized Gram matrix `M(Φ, λ) = T(Φ) T(Φ)ᵀ + λ J Jᵀ`. -/
def rqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    Matrix (FeatureIdx d) (FeatureIdx d) ℝ :=
  liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ)

/-- Definitional expansion of `rqmfGram`. -/
theorem rqmfGram_def {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    rqmfGram Φ lam = liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ) := by rfl

/-- Closed-form ridge update written in terms of `rqmfGram`. -/
theorem rqmfBestR_eq_mul_rqmfGram_inv {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    rqmfBestR X lam Φ = X * (liftT Φ)ᵀ * (rqmfGram Φ lam)⁻¹ := by
  rw [rqmfBestR_def, rqmfGram_def]

/-- Symmetry of `rqmfGram Φ lam`. -/
theorem isSymm_rqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    (rqmfGram Φ lam).IsSymm := by
  rw [rqmfGram_def, IsSymm, transpose_add, transpose_mul, transpose_transpose,
    transpose_smul, transpose_mul, transpose_transpose]

/-- Hermitian property of `rqmfGram Φ lam`. -/
theorem isHermitian_rqmfGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    (rqmfGram Φ lam).IsHermitian :=
  isSymm_rqmfGram Φ lam

/-- Continuity of `Φ ↦ rqmfGram Φ lam` for fixed regularization parameter `lam`. -/
theorem continuous_rqmfGram_arg (d m : ℕ) (lam : ℝ) :
    Continuous (fun Φ : Matrix (Fin d) (Fin m) ℝ ↦ rqmfGram Φ lam) := by
  have h : (fun Φ : Matrix (Fin d) (Fin m) ℝ ↦ rqmfGram Φ lam) =
      fun Φ ↦ liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ) :=
    funext fun Φ ↦ rqmfGram_def Φ lam
  rw [h]
  exact ((continuous_liftT d m).matrix_mul (continuous_liftT d m).matrix_transpose).add
    continuous_const

/-- Continuity of `lam ↦ rqmfGram Φ lam` for fixed feature matrix `Φ`. -/
theorem continuous_rqmfGram_lam {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (fun lam : ℝ ↦ rqmfGram Φ lam) := by
  have h : (fun lam : ℝ ↦ rqmfGram Φ lam) =
      fun lam ↦ liftT Φ * (liftT Φ)ᵀ + lam • (regJ d * (regJ d)ᵀ) :=
    funext fun lam ↦ rqmfGram_def Φ lam
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Quadratic form of `rqmfGram Φ lam`. -/
theorem dotProduct_rqmfGram_mulVec {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ)
    (w : FeatureIdx d → ℝ) :
    w ⬝ᵥ (rqmfGram Φ lam *ᵥ w) =
      vecL2NormSq ((liftT Φ)ᵀ *ᵥ w) + lam * vecL2NormSq ((regJ d)ᵀ *ᵥ w) := by
  rw [rqmfGram_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : w ⬝ᵥ ((liftT Φ * (liftT Φ)ᵀ) *ᵥ w) = vecL2NormSq ((liftT Φ)ᵀ *ᵥ w) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← vecL2NormSq_eq_dotProduct]
  have h2 : w ⬝ᵥ ((regJ d * (regJ d)ᵀ) *ᵥ w) = vecL2NormSq ((regJ d)ᵀ *ᵥ w) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← vecL2NormSq_eq_dotProduct]
  rw [h1, h2]

/-- Positive semidefiniteness of `rqmfGram Φ lam` for `0 ≤ lam`. -/
theorem rqmfGram_posSemidef {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : (rqmfGram Φ lam).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_rqmfGram Φ lam) fun w ↦ ?_
  rw [star_trivial, dotProduct_rqmfGram_mulVec]
  exact add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hlam (vecL2NormSq_nonneg _))

/-- If `0 < d` and `Φ` satisfies `Φ Φᵀ = I_d`, then `0 < m`. -/
theorem pos_of_isFeasiblePhi_of_pos {d m : ℕ} (hd : 0 < d) {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  rw [isFeasiblePhi_iff] at hΦ
  have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hΦ.1
  simp [Matrix.mul_apply] at h00

private lemma rqmfGram_ker_eq_zero {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) {w : FeatureIdx d → ℝ}
    (hw : w ⬝ᵥ (rqmfGram Φ lam *ᵥ w) = 0) : w = 0 := by
  rw [dotProduct_rqmfGram_mulVec] at hw
  have h1 : vecL2NormSq ((liftT Φ)ᵀ *ᵥ w) = 0 := by
    have ha := vecL2NormSq_nonneg ((liftT Φ)ᵀ *ᵥ w)
    have hb := mul_nonneg hlam.le (vecL2NormSq_nonneg ((regJ d)ᵀ *ᵥ w))
    linarith
  have h2 : lam * vecL2NormSq ((regJ d)ᵀ *ᵥ w) = 0 := by linarith
  have hJ : (regJ d)ᵀ *ᵥ w = 0 := by
    rw [← vecL2NormSq_eq_zero_iff]
    exact (mul_eq_zero.mp h2).resolve_left hlam.ne'
  have hT : (liftT Φ)ᵀ *ᵥ w = 0 := (vecL2NormSq_eq_zero_iff _).mp h1
  have hw_quad : ∀ ij : QuadIdx d, w (Sum.inr (Sum.inr ij)) = 0 := fun ij ↦ by
    have h := congrFun hJ ij
    rwa [transpose_regJ_mulVec] at h
  let w_lin : Fin d → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
  have hcol : ∀ col : Fin m, w (Sum.inl 0) + (Φᵀ *ᵥ w_lin) col = 0 := by
    intro col
    have hc := congrFun hT col
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      liftT_inl, one_mul, liftT_inr_inl, liftT_inr_inr, Pi.zero_apply] at hc
    have hquad0 : (∑ ij : QuadIdx d, Psi Φ ij col * w (Sum.inr (Sum.inr ij))) = 0 :=
      Finset.sum_eq_zero fun ij _ ↦ by rw [hw_quad ij, mul_zero]
    rw [hquad0, add_zero] at hc
    simpa [w_lin, mulVec, dotProduct, transpose_apply] using hc
  have hvec : w (Sum.inl 0) • (fun _ : Fin m ↦ (1 : ℝ)) + Φᵀ *ᵥ w_lin = 0 := by
    ext col; simpa [smul_eq_mul, mul_one] using hcol col
  have hΦv := congrArg (Φ *ᵥ ·) hvec
  rw [mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_zero] at hΦv
  rw [isFeasiblePhi_iff] at hΦ
  rw [hΦ.2, smul_zero, zero_add, hΦ.1, one_mulVec] at hΦv
  have hlin0 : ∀ i : Fin d, w (Sum.inr (Sum.inl i)) = 0 := fun i ↦ congrFun hΦv i
  have h0 : w (Sum.inl 0) = 0 := by
    have hc := hcol ⟨0, hm⟩
    have hzero : (Φᵀ *ᵥ w_lin) ⟨0, hm⟩ = 0 := by
      rw [show w_lin = 0 from funext hlin0, mulVec_zero]; rfl
    linarith
  ext idx
  rcases idx with i | i | ij
  · rw [Fin.eq_zero i]; exact h0
  · exact hlin0 i
  · exact hw_quad ij

/-- Positive definiteness of `rqmfGram Φ lam` under feasibility, `0 < m`, and `0 < lam`. -/
theorem rqmfGram_posDef {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ)
    (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) : (rqmfGram Φ lam).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_rqmfGram Φ lam) fun w hw ↦ ?_
  rw [star_trivial]
  exact lt_of_le_of_ne (by
    rw [dotProduct_rqmfGram_mulVec]
    exact add_nonneg (vecL2NormSq_nonneg _) (mul_nonneg hlam.le (vecL2NormSq_nonneg _)))
    (fun h ↦ hw (rqmfGram_ker_eq_zero hΦ hm hlam h.symm))

/-- Positive definiteness of `rqmfGram Φ lam` when `0 < d`, without an explicit `0 < m`
binder. -/
theorem rqmfGram_posDef_of_pos_dim {d m : ℕ} (hd : 0 < d) {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) {lam : ℝ} (hlam : 0 < lam) : (rqmfGram Φ lam).PosDef :=
  rqmfGram_posDef hΦ (pos_of_isFeasiblePhi_of_pos hd hΦ) hlam

private lemma vecL2NormSq_transpose_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) :
    vecL2NormSq (Aᵀ *ᵥ u) ≤ frobNormSq A * vecL2NormSq u := by
  rw [vecL2NormSq_def, frobNormSq_def, vecL2NormSq_def, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj : (Aᵀ *ᵥ u) j = ∑ i : ι, A i j * u i := by simp [mulVec, dotProduct]
  simpa [hj] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i ↦ A i j) u

/-- Quantitative `A₁ + A₂ + A₃` spectral lower bound (Lemma `\ref{lma:1}`): for
`β = λ / max (2 ‖Ψ(Φ)‖_F^2) 1`, the quadratic form satisfies
`min (β / (1 + β)) (λ / 2) ‖w‖_2^2 ≤ wᵀ (T(Φ) T(Φ)ᵀ + λ J Jᵀ) w`. -/
theorem rqmfGram_quad_decomp_lower_bound {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (w : FeatureIdx d → ℝ) :
    let beta := lam / max (2 * frobNormSq (Psi Φ)) 1
    min (beta / (1 + beta)) (lam / 2) * vecL2NormSq w ≤ w ⬝ᵥ (rqmfGram Φ lam *ᵥ w) := by
  intro beta
  have hmax : (1 : ℝ) ≤ max (2 * frobNormSq (Psi Φ)) 1 := le_max_right _ _
  have hbeta : 0 < beta := div_pos hlam (lt_of_lt_of_le zero_lt_one hmax)
  have h1b : 0 < 1 + beta := by linarith
  let v0 : Fin m → ℝ := fun _ ↦ w (Sum.inl 0)
  let vlin : Fin m → ℝ := Φᵀ *ᵥ fun i ↦ w (Sum.inr (Sum.inl i))
  let vquad : Fin m → ℝ := (Psi Φ)ᵀ *ᵥ fun ij ↦ w (Sum.inr (Sum.inr ij))
  have hT : (liftT Φ)ᵀ *ᵥ w = v0 + vlin + vquad := by
    ext col
    simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
      liftT_inl, one_mul, liftT_inr_inl, liftT_inr_inr, Pi.add_apply, v0, vlin, vquad]
    ring
  have hv0_lin : v0 ⬝ᵥ vlin = 0 := by
    rw [isFeasiblePhi_iff] at hΦ
    simp only [dotProduct, v0, vlin, mulVec, transpose_apply]
    have hstep1 :
        (∑ col : Fin m, w (Sum.inl 0) * ∑ i : Fin d, Φ i col * w (Sum.inr (Sum.inl i))) =
        w (Sum.inl 0) * ∑ i : Fin d, w (Sum.inr (Sum.inl i)) * ∑ col : Fin m, Φ i col := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun col _ ↦ by ring
    have hsum : ∀ i : Fin d, ∑ col : Fin m, Φ i col = 0 := fun i ↦ by
      simpa [mulVec, dotProduct] using congrFun hΦ.2 i
    simp [hstep1, hsum]
  have hvlin_sq : vecL2NormSq vlin = ∑ i : Fin d, w (Sum.inr (Sum.inl i)) ^ 2 := by
    rw [vecL2NormSq_eq_dotProduct]
    have hv : vlin ⬝ᵥ vlin =
        (fun i ↦ w (Sum.inr (Sum.inl i))) ⬝ᵥ ((Φ * Φᵀ) *ᵥ fun i ↦ w (Sum.inr (Sum.inl i))) := by
      dsimp only [vlin]
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, ← mulVec_mulVec]
    rw [isFeasiblePhi_iff] at hΦ
    rw [hv, hΦ.1, one_mulVec, ← vecL2NormSq_eq_dotProduct, vecL2NormSq_def]
  have hv0_sq : vecL2NormSq v0 = (m : ℝ) * w (Sum.inl 0) ^ 2 := by
    simp [vecL2NormSq_def, v0]
  have hA2 : 0 ≤ vecL2NormSq ((1 / Real.sqrt (1 + beta)) • (v0 + vlin) +
      Real.sqrt (1 + beta) • vquad) := vecL2NormSq_nonneg _
  have hs1 : (1 / Real.sqrt (1 + beta)) ^ 2 = 1 / (1 + beta) := by
    rw [div_pow, one_pow, Real.sq_sqrt h1b.le]
  have hs2 : Real.sqrt (1 + beta) ^ 2 = 1 + beta := Real.sq_sqrt h1b.le
  have hcross : (1 / Real.sqrt (1 + beta)) * Real.sqrt (1 + beta) = 1 := by
    rw [one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr h1b)]
  have hsplit : vecL2NormSq (v0 + vlin + vquad) =
      (beta / (1 + beta)) * vecL2NormSq (v0 + vlin) +
      vecL2NormSq ((1 / Real.sqrt (1 + beta)) • (v0 + vlin) + Real.sqrt (1 + beta) • vquad) -
      beta * vecL2NormSq vquad := by
    simp only [vecL2NormSq_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    have hlin : beta / (1 + beta) * (v0 col + vlin col) ^ 2 +
        (1 / Real.sqrt (1 + beta) * (v0 col + vlin col) +
          Real.sqrt (1 + beta) * vquad col) ^ 2 -
        beta * vquad col ^ 2 =
        (beta / (1 + beta) + (1 / Real.sqrt (1 + beta)) ^ 2) * (v0 col + vlin col) ^ 2 +
        2 * ((1 / Real.sqrt (1 + beta)) * Real.sqrt (1 + beta)) *
          (v0 col + vlin col) * vquad col +
        (Real.sqrt (1 + beta) ^ 2 - beta) * vquad col ^ 2 := by ring
    have hcoef : beta / (1 + beta) + 1 / (1 + beta) = 1 := by field_simp [h1b.ne']; ring
    rw [hlin, hs1, hs2, hcross, hcoef]
    ring
  have hv0lin_sum : vecL2NormSq (v0 + vlin) = vecL2NormSq v0 + vecL2NormSq vlin := by
    rw [vecL2NormSq_eq_dotProduct, dotProduct_add, add_dotProduct, add_dotProduct,
      hv0_lin, dotProduct_comm vlin v0, hv0_lin, add_zero, zero_add,
      ← vecL2NormSq_eq_dotProduct, ← vecL2NormSq_eq_dotProduct]
  have hA3 : 0 ≤ (lam / 2) * vecL2NormSq ((regJ d)ᵀ *ᵥ w) - beta * vecL2NormSq vquad := by
    have hJ : vquad = (Psi Φ)ᵀ *ᵥ ((regJ d)ᵀ *ᵥ w) := by
      ext col; simp [vquad, transpose_regJ_mulVec]
    have hbd : vecL2NormSq vquad ≤ frobNormSq (Psi Φ) * vecL2NormSq ((regJ d)ᵀ *ᵥ w) :=
      hJ ▸ vecL2NormSq_transpose_mulVec_le (Psi Φ) _
    have hbf : beta * frobNormSq (Psi Φ) ≤ lam / 2 := by
      have h2f : 2 * frobNormSq (Psi Φ) ≤ max (2 * frobNormSq (Psi Φ)) 1 := le_max_left _ _
      rw [show beta = lam / max (2 * frobNormSq (Psi Φ)) 1 by rfl, div_mul_eq_mul_div,
        div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one hmax) zero_lt_two]
      nlinarith [hlam.le]
    nlinarith [vecL2NormSq_nonneg ((regJ d)ᵀ *ᵥ w)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hA1 : min (beta / (1 + beta)) (lam / 2) * vecL2NormSq w ≤
      (beta / (1 + beta)) * (vecL2NormSq v0 + vecL2NormSq vlin) +
      (lam / 2) * vecL2NormSq ((regJ d)ᵀ *ᵥ w) := by
    have hw_eq : vecL2NormSq w =
        w (Sum.inl 0) ^ 2 + (∑ i : Fin d, w (Sum.inr (Sum.inl i)) ^ 2) +
        vecL2NormSq ((regJ d)ᵀ *ᵥ w) := by
      simp only [vecL2NormSq_def, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_regJ_mulVec]
      ring
    have hm_le : w (Sum.inl 0) ^ 2 ≤ vecL2NormSq v0 :=
      hv0_sq ▸ le_mul_of_one_le_left (sq_nonneg _) hm1
    have hc1 : min (beta / (1 + beta)) (lam / 2) ≤ beta / (1 + beta) := min_le_left _ _
    have hc2 : min (beta / (1 + beta)) (lam / 2) ≤ lam / 2 := min_le_right _ _
    have hc0 : 0 ≤ min (beta / (1 + beta)) (lam / 2) :=
      le_min (div_pos hbeta h1b).le (half_pos hlam).le
    rw [hw_eq, hvlin_sq]
    nlinarith [sq_nonneg (w (Sum.inl 0)),
      Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦
        sq_nonneg (w (Sum.inr (Sum.inl i)))),
      vecL2NormSq_nonneg ((regJ d)ᵀ *ᵥ w)]
  rw [dotProduct_rqmfGram_mulVec, hT, hsplit, hv0lin_sum]
  linarith

/-- If `M` is positive definite on `FeatureIdx d`, then `Jᵀ M⁻¹ J` is positive definite. -/
theorem regJ_transpose_mul_inv_mul_regJ_posDef {d : ℕ}
    {M : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} (hM : M.PosDef) :
    ((regJ d)ᵀ * M⁻¹ * regJ d).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hM.inv.conjTranspose_mul_mul_same (injective_mulVec_regJ d)

/-- **Lemma 1**: if `Φ Φᵀ = I_d`, `Φ 1_m = 0`, `0 < m`, and `λ > 0`, then
`T(Φ) T(Φ)ᵀ + λ J Jᵀ` and `Jᵀ (T(Φ) T(Φ)ᵀ + λ J Jᵀ)⁻¹ J` are both positive definite. -/
theorem lemma_1 {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) :
    (rqmfGram Φ lam).PosDef ∧ ((regJ d)ᵀ * (rqmfGram Φ lam)⁻¹ * regJ d).PosDef :=
  let hM := rqmfGram_posDef hΦ hm hlam
  ⟨hM, regJ_transpose_mul_inv_mul_regJ_posDef hM⟩

/-- Invertibility of `rqmfGram Φ lam` for feasible `Φ`, `0 < m`, and `0 < lam`. -/
theorem isUnit_rqmfGram_of_isFeasiblePhi {d m : ℕ} {Φ : Matrix (Fin d) (Fin m) ℝ}
    (hΦ : IsFeasiblePhi Φ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (rqmfGram Φ lam) :=
  (rqmfGram_posDef hΦ hm hlam).isUnit

/-! ### 2. Closed-Form Ridge Minimizer and Separability -/

/-- Separability: minimizing `rqmfLoss X lam R ·` is equivalent to minimizing `qmfLoss X R ·`. -/
theorem argMin_rqmfLoss_phi_iff {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φtilde : Matrix (Fin d) (Fin m) ℝ) :
    (∀ Ψ' : Matrix (Fin d) (Fin m) ℝ,
      rqmfLoss X lam R Φtilde ≤ rqmfLoss X lam R Ψ') ↔
      ∀ Ψ' : Matrix (Fin d) (Fin m) ℝ, qmfLoss X R Φtilde ≤ qmfLoss X R Ψ' := by
  simp only [rqmfLoss_def, add_le_add_iff_right]

/-- Row-wise quadratic-form decomposition of the matrix trace `(Y * P * Yᵀ).trace`. -/
theorem trace_mul_mat_mul_transpose_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Matrix ι κ ℝ) (P : Matrix κ κ ℝ) :
    (Y * P * Yᵀ).trace = ∑ k : ι, Y k ⬝ᵥ (P *ᵥ Y k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `(Y * P * Yᵀ).trace` when `P` is positive definite. -/
theorem trace_mul_posDef_mul_transpose_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Matrix ι κ ℝ) {P : Matrix κ κ ℝ} (hP : P.PosDef) :
    0 ≤ (Y * P * Yᵀ).trace := by
  rw [trace_mul_mat_mul_transpose_eq]
  exact Finset.sum_nonneg fun k _ ↦ by simpa using hP.posSemidef.dotProduct_mulVec_nonneg (Y k)

/-- Strict positivity of `(Y * P * Yᵀ).trace` for positive definite `P` iff `Y ≠ 0`. -/
theorem trace_mul_posDef_mul_transpose_pos_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Matrix ι κ ℝ) {P : Matrix κ κ ℝ} (hP : P.PosDef) :
    0 < (Y * P * Yᵀ).trace ↔ Y ≠ 0 := by
  constructor
  · rintro h rfl
    simp at h
  · intro hY
    rw [trace_mul_mat_mul_transpose_eq]
    have hrow : ∃ k : ι, Y k ≠ 0 := by
      by_contra h
      push Not at h
      exact hY (Matrix.ext fun k j ↦ congrFun (h k) j)
    rcases hrow with ⟨k₀, hk₀⟩
    have hpos : 0 < Y k₀ ⬝ᵥ (P *ᵥ Y k₀) := by simpa using hP.dotProduct_mulVec_pos hk₀
    have hle := Finset.single_le_sum (f := fun k : ι ↦ Y k ⬝ᵥ (P *ᵥ Y k))
      (fun k _ ↦ by simpa using hP.posSemidef.dotProduct_mulVec_nonneg (Y k))
      (Finset.mem_univ k₀)
    exact lt_of_lt_of_le hpos hle

/-- Exact quadratic completion identity for weighted matrix ridge regression around the
closed-form minimizer `R₀ = X W Tᵀ (T W Tᵀ + λ J Jᵀ)⁻¹`. -/
theorem weighted_ridge_sub_opt {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (T : Matrix (FeatureIdx d) (Fin m) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsSymm)
    (lam : ℝ) (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (hunit : IsUnit (T * W * Tᵀ + lam • (regJ d * (regJ d)ᵀ))) :
    let M := T * W * Tᵀ + lam • (regJ d * (regJ d)ᵀ)
    let R0 := X * W * Tᵀ * M⁻¹
    (((X - R * T) * W * (X - R * T)ᵀ).trace + lam * frobNormSq (R * regJ d)) -
      (((X - R0 * T) * W * (X - R0 * T)ᵀ).trace + lam * frobNormSq (R0 * regJ d)) =
      ((R - R0) * M * (R - R0)ᵀ).trace := by
  intro M R0
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hM_inv : M⁻¹ * M = 1 := nonsing_inv_mul M hMdet
  have hM_symm : M.IsSymm := by
    simp only [M, IsSymm, transpose_add, transpose_mul, transpose_smul, transpose_transpose,
      hW.eq, Matrix.mul_assoc]
  have hR0M : R0 * M = X * W * Tᵀ := by
    simp only [R0, Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  have hMR0T : M * R0ᵀ = T * W * Xᵀ := by
    have h := congrArg Matrix.transpose hR0M
    simpa [Matrix.transpose_mul, hM_symm.eq, hW.eq, Matrix.mul_assoc] using h
  have hcross1 : ∀ A : Matrix (Fin D) (FeatureIdx d) ℝ,
      (A * T * W * Xᵀ).trace = (A * M * R0ᵀ).trace := fun A ↦ by
    rw [Matrix.mul_assoc A T W, Matrix.mul_assoc A (T * W) Xᵀ, ← hMR0T]
    simp [Matrix.mul_assoc]
  have hcross2 : ∀ A : Matrix (Fin D) (FeatureIdx d) ℝ,
      (X * W * Tᵀ * Aᵀ).trace = (R0 * M * Aᵀ).trace := fun A ↦ by
    rw [← hR0M]
  have hquad : ∀ A : Matrix (Fin D) (FeatureIdx d) ℝ,
      ((X - A * T) * W * (X - A * T)ᵀ).trace + lam * frobNormSq (A * regJ d) =
        (X * W * Xᵀ).trace - (R0 * M * Aᵀ).trace - (A * M * R0ᵀ).trace +
          (A * M * Aᵀ).trace := by
    intro A
    rw [frobNormSq_eq_trace_mul_transpose]
    have h1 : (A * T * W * (A * T)ᵀ).trace + lam * (A * regJ d * (A * regJ d)ᵀ).trace =
        (A * M * Aᵀ).trace := by
      simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : (X * W * (A * T)ᵀ).trace = (R0 * M * Aᵀ).trace := by
      simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hcross2 A
    have h3 : (A * T * W * Xᵀ).trace = (A * M * R0ᵀ).trace := hcross1 A
    have hexp : ((X - A * T) * W * (X - A * T)ᵀ).trace =
        (X * W * Xᵀ).trace - (A * T * W * Xᵀ).trace -
          (X * W * (A * T)ᵀ).trace + (A * T * W * (A * T)ᵀ).trace := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.trace_sub]
      ring
    rw [hexp, h2, h3]
    linarith [h1]
  rw [hquad R, hquad R0]
  have hRHS : ((R - R0) * M * (R - R0)ᵀ).trace =
      (R * M * Rᵀ).trace - (R0 * M * Rᵀ).trace - (R * M * R0ᵀ).trace +
        (R0 * M * R0ᵀ).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.trace_sub]
    ring
  rw [hRHS]
  ring

/-- Exact quadratic completion identity for `\eqref{equ:41}` around `rqmfBestR`. -/
theorem rqmfLoss_sub_rqmfBestR {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (hunit : IsUnit (rqmfGram Φ lam)) :
    rqmfLoss X lam R Φ - rqmfLoss X lam (rqmfBestR X lam Φ) Φ =
      ((R - rqmfBestR X lam Φ) * rqmfGram Φ lam * (R - rqmfBestR X lam Φ)ᵀ).trace := by
  have h := weighted_ridge_sub_opt X (liftT Φ) (1 : Matrix (Fin m) (Fin m) ℝ) isSymm_one lam R
    (by simpa [rqmfGram_def] using hunit)
  simpa [rqmfLoss_def, qmfLoss_def, frobNormSq_eq_trace_mul_transpose, rqmfGram_def,
    rqmfBestR_def] using h

/-- Closed-form optimality `\eqref{equ:41}`: `rqmfBestR X lam Φ` minimizes `R ↦ rqmfLoss X lam R Φ`
whenever `rqmfGram Φ lam` is positive definite. -/
theorem rqmfBestR_le {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (hM : (rqmfGram Φ lam).PosDef) :
    rqmfLoss X lam (rqmfBestR X lam Φ) Φ ≤ rqmfLoss X lam R Φ := by
  have hdiff := rqmfLoss_sub_rqmfBestR X lam R Φ hM.isUnit
  have hnn := trace_mul_posDef_mul_transpose_nonneg (R - rqmfBestR X lam Φ) hM
  linarith

/-- Uniqueness of the closed-form ridge minimizer `\eqref{equ:41}`. -/
theorem rqmfBestR_unique_min {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ)
    (hM : (rqmfGram Φ lam).PosDef) :
    rqmfLoss X lam R Φ = rqmfLoss X lam (rqmfBestR X lam Φ) Φ ↔ R = rqmfBestR X lam Φ := by
  have hdiff := rqmfLoss_sub_rqmfBestR X lam R Φ hM.isUnit
  constructor
  · intro heq
    by_contra hne
    have hpos := (trace_mul_posDef_mul_transpose_pos_iff (R - rqmfBestR X lam Φ) hM).mpr
      (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl; rfl

/-! ### 3. Proposition 2 and Existence of Global Minimizers -/

/-- On the linear-factor subspace `Ω`, `rqmfLoss` coincides with `qmfLoss`. -/
theorem rqmfLoss_of_isLinearFactor {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    {R' : Matrix (Fin D) (FeatureIdx d) ℝ} (hR' : IsLinearFactor R')
    (Φ' : Matrix (Fin d) (Fin m) ℝ) :
    rqmfLoss X lam R' Φ' = qmfLoss X R' Φ' := by
  rw [rqmfLoss_def, (isLinearFactor_iff_mul_regJ R').mp hR', frobNormSq_zero, mul_zero, add_zero]

/-- **Proposition 2**: for any `λ ≥ 0`, any feasible minimizer `(R*, Φ*)` of
the RQMF objective achieves at most the reconstruction error of any feasible linear factor
`(R', Φ')` (in particular, the solution of linear matrix factorization). -/
theorem proposition_2 {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {RStar : Matrix (Fin D) (FeatureIdx d) ℝ} {ΦStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : ∀ (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ),
      IsFeasiblePhi Φ → rqmfLoss X lam RStar ΦStar ≤ rqmfLoss X lam R Φ)
    {R' : Matrix (Fin D) (FeatureIdx d) ℝ} {Φ' : Matrix (Fin d) (Fin m) ℝ}
    (hR' : IsLinearFactor R') (hΦ' : IsFeasiblePhi Φ') :
    qmfLoss X RStar ΦStar ≤ qmfLoss X R' Φ' := by
  have hreg : 0 ≤ lam * frobNormSq (RStar * regJ d) := mul_nonneg hlam (frobNormSq_nonneg _)
  calc
    qmfLoss X RStar ΦStar ≤ qmfLoss X RStar ΦStar + lam * frobNormSq (RStar * regJ d) := by
      linarith
    _ = rqmfLoss X lam RStar ΦStar := (rqmfLoss_def X lam RStar ΦStar).symm
    _ ≤ rqmfLoss X lam R' Φ' := hmin R' Φ' hΦ'
    _ = qmfLoss X R' Φ' := rqmfLoss_of_isLinearFactor X lam hR' Φ'

/-- Unconstrained-minimizer form of Proposition 2. -/
theorem proposition_2_unconstrained {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {RStar : Matrix (Fin D) (FeatureIdx d) ℝ} {ΦStar : Matrix (Fin d) (Fin m) ℝ}
    (hmin : ∀ (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ),
      rqmfLoss X lam RStar ΦStar ≤ rqmfLoss X lam R Φ)
    {R' : Matrix (Fin D) (FeatureIdx d) ℝ} {Φ' : Matrix (Fin d) (Fin m) ℝ}
    (hR' : IsLinearFactor R') :
    qmfLoss X RStar ΦStar ≤ qmfLoss X R' Φ' := by
  have hreg : 0 ≤ lam * frobNormSq (RStar * regJ d) := mul_nonneg hlam (frobNormSq_nonneg _)
  calc
    qmfLoss X RStar ΦStar ≤ rqmfLoss X lam RStar ΦStar := by rw [rqmfLoss_def]; linarith
    _ ≤ rqmfLoss X lam R' Φ' := hmin R' Φ'
    _ = qmfLoss X R' Φ' := rqmfLoss_of_isLinearFactor X lam hR' Φ'

/-- Existence of a global RQMF minimizer over `ℝ^{D × (2+3d+d^2)/2} × G` whenever `G` is
nonempty, `0 < m`, and `0 < lam`. -/
theorem exists_rqmf_global_min {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (hne : ∃ Φ₀ : Matrix (Fin d) (Fin m) ℝ, IsFeasiblePhi Φ₀) :
    ∃ (RStar : Matrix (Fin D) (FeatureIdx d) ℝ) (ΦStar : Matrix (Fin d) (Fin m) ℝ),
      IsFeasiblePhi ΦStar ∧
        ∀ (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ),
          IsFeasiblePhi Φ → rqmfLoss X lam RStar ΦStar ≤ rqmfLoss X lam R Φ := by
  let G : Set (Matrix (Fin d) (Fin m) ℝ) := {Φ | IsFeasiblePhi Φ}
  let F : Matrix (Fin d) (Fin m) ℝ → ℝ := fun Φ ↦ rqmfLoss X lam (rqmfBestR X lam Φ) Φ
  have hcontR : ∀ Φ ∈ G, ContinuousAt (fun Ψ ↦ rqmfBestR X lam Ψ) Φ := by
    intro Φ hΦ
    have hM := rqmfGram_posDef hΦ hm hlam
    have hinv_at : ContinuousAt (Inv.inv : Matrix (FeatureIdx d) (FeatureIdx d) ℝ → _)
        (rqmfGram Φ lam) :=
      continuousAt_matrix_inv (rqmfGram Φ lam)
        (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM.det_pos.ne')
    have hinv : ContinuousAt (fun Ψ ↦ (rqmfGram Ψ lam)⁻¹) Φ :=
      ContinuousAt.comp (f := fun Ψ ↦ rqmfGram Ψ lam) hinv_at
        (continuous_rqmfGram_arg d m lam).continuousAt
    have hT : ContinuousAt (fun Ψ ↦ X * (liftT Ψ)ᵀ) Φ :=
      (continuous_const.matrix_mul (continuous_liftT d m).matrix_transpose).continuousAt
    have hmul : ContinuousAt (fun Ψ ↦ X * (liftT Ψ)ᵀ * (rqmfGram Ψ lam)⁻¹) Φ :=
      (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hT.prodMk hinv)
    simpa [rqmfBestR_eq_mul_rqmfGram_inv] using hmul
  have hcontF : ContinuousOn F G := by
    intro Φ hΦ
    have hpair : ContinuousAt (fun Ψ ↦ (rqmfBestR X lam Ψ, Ψ)) Φ :=
      (hcontR Φ hΦ).prodMk continuousAt_id
    have hq : ContinuousAt (fun Ψ ↦ qmfLoss X (rqmfBestR X lam Ψ) Ψ) Φ :=
      (continuous_qmfLoss X).continuousAt.comp hpair
    have hreg : ContinuousAt (fun Ψ ↦ lam * frobNormSq (rqmfBestR X lam Ψ * regJ d)) Φ :=
      continuousAt_const.mul
        (continuous_frobNormSq.continuousAt.comp
          ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
            ((hcontR Φ hΦ).prodMk continuousAt_const)))
    have hsum : ContinuousAt F Φ := by
      have hF : F = fun Ψ ↦ qmfLoss X (rqmfBestR X lam Ψ) Ψ +
          lam * frobNormSq (rqmfBestR X lam Ψ * regJ d) :=
        funext fun Ψ ↦ rqmfLoss_def X lam (rqmfBestR X lam Ψ) Ψ
      rw [hF]
      exact hq.add hreg
    exact hsum.continuousWithinAt
  obtain ⟨ΦStar, hΦStar, hminF⟩ := (isCompact_isFeasiblePhi d m).exists_isMinOn hne hcontF
  refine ⟨rqmfBestR X lam ΦStar, ΦStar, hΦStar, fun R Φ hΦ ↦ ?_⟩
  exact (hminF hΦ).trans (rqmfBestR_le X lam R Φ (rqmfGram_posDef hΦ hm hlam))

/-- Exact quadratic completion for linear matrix factorization with fixed feasible `Φ`. -/
theorem qmfLoss_linearFactor_sub_opt {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ) :
    let c_opt := (m : ℝ)⁻¹ • (X *ᵥ fun _ ↦ 1)
    let A_opt := X * Φᵀ
    qmfLoss X (packR c A 0) Φ - qmfLoss X (packR c_opt A_opt 0) Φ =
      (m : ℝ) * vecL2NormSq (c - c_opt) + frobNormSq (A - A_opt) := by
  intro c_opt A_opt
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [isFeasiblePhi_iff] at hΦ
  let E : Matrix (Fin D) (Fin m) ℝ := X - Matrix.replicateCol (Fin m) c_opt - A_opt * Φ
  let u : Fin D → ℝ := c - c_opt
  let B : Matrix (Fin D) (Fin d) ℝ := A - A_opt
  let Δ : Matrix (Fin D) (Fin m) ℝ := Matrix.replicateCol (Fin m) u + B * Φ
  have hE_ones : E *ᵥ (fun _ ↦ 1) = 0 := by
    ext k
    have hA : ((A_opt * Φ) *ᵥ fun _ ↦ (1 : ℝ)) k = 0 := by
      rw [← mulVec_mulVec, hΦ.2, mulVec_zero]; rfl
    have hrep : (Matrix.replicateCol (Fin m) c_opt *ᵥ fun _ ↦ (1 : ℝ)) k =
        (X *ᵥ fun _ ↦ 1) k := by
      simp [c_opt, mulVec, dotProduct, hm0]
    simp only [E, sub_mulVec, Pi.sub_apply, Pi.zero_apply, hA, hrep, sub_self]
  have hE_rep : ∀ v : Fin D → ℝ, E * (Matrix.replicateCol (Fin m) v)ᵀ = 0 := fun v ↦ by
    ext k l
    have hk := congrFun hE_ones k
    simpa [Matrix.mul_apply, mulVec, dotProduct, ← Finset.sum_mul] using
      congrArg (· * v l) hk
  have hrep_Phi : ∀ v : Fin D → ℝ, Matrix.replicateCol (Fin m) v * Φᵀ = 0 := fun v ↦ by
    ext k i
    have hi := congrFun hΦ.2 i
    simpa [Matrix.mul_apply, mulVec, dotProduct, ← Finset.mul_sum] using
      congrArg (v k * ·) hi
  have hE_Phi : E * Φᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.sub_mul, hrep_Phi c_opt, sub_zero, Matrix.mul_assoc, hΦ.1,
      Matrix.mul_one, sub_self]
  have hEΔ : E * Δᵀ = 0 := by
    simp only [Δ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, hE_rep u, zero_add,
      ← Matrix.mul_assoc, hE_Phi, Matrix.zero_mul]
  have hΔ_rep : (Matrix.replicateCol (Fin m) u * (B * Φ)ᵀ) = 0 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hrep_Phi u, Matrix.zero_mul]
  have hΔ_sq : (Δ * Δᵀ).trace = (m : ℝ) * vecL2NormSq u + frobNormSq B := by
    have h1 : (Matrix.replicateCol (Fin m) u * (Matrix.replicateCol (Fin m) u)ᵀ).trace =
        (m : ℝ) * vecL2NormSq u := by
      simp [Matrix.trace, Matrix.mul_apply, vecL2NormSq_def, sq, Finset.mul_sum]
    have h2 : (B * Φ * (B * Φ)ᵀ).trace = frobNormSq B := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc B Φ, ← Matrix.mul_assoc Φ Φᵀ, hΦ.1,
        Matrix.one_mul, ← frobNormSq_eq_trace_mul_transpose]
    have h3 : (B * Φ * (Matrix.replicateCol (Fin m) u)ᵀ).trace = 0 := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hΔ_rep,
        Matrix.trace_zero]
    have hΔmul : Δ * Δᵀ =
        Matrix.replicateCol (Fin m) u * (Matrix.replicateCol (Fin m) u)ᵀ +
        Matrix.replicateCol (Fin m) u * (B * Φ)ᵀ +
        B * Φ * (Matrix.replicateCol (Fin m) u)ᵀ +
        B * Φ * (B * Φ)ᵀ := by
      simp only [Δ, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hΔmul, hΔ_rep, add_zero, Matrix.trace_add, Matrix.trace_add, h1, h2, h3, add_zero]
  have hX1 : X - packR c A 0 * liftT Φ = E - Δ := by
    rw [packR_mul_liftT, Matrix.zero_mul, add_zero]
    ext k j
    simp only [E, Δ, u, B, Matrix.sub_apply, Matrix.add_apply, Matrix.replicateCol_apply,
      Pi.sub_apply, Matrix.sub_mul]
    ring
  have hX2 : X - packR c_opt A_opt 0 * liftT Φ = E := by
    rw [packR_mul_liftT, Matrix.zero_mul, add_zero]
    ext k j
    simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.replicateCol_apply]
    ring
  rw [qmfLoss_def, qmfLoss_def, hX1, hX2, frobNormSq_eq_trace_mul_transpose,
    frobNormSq_eq_trace_mul_transpose]
  have hΔE : (Δ * Eᵀ).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hEΔ,
      Matrix.trace_zero]
  have hsub : ((E - Δ) * (E - Δ)ᵀ).trace = (E * Eᵀ).trace + (Δ * Δᵀ).trace := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.trace_sub,
      hEΔ, hΔE, Matrix.trace_zero]
    ring
  rw [hsub, hΔ_sq]
  ring

/-- Existence of a global linear matrix factorization (LMF) minimizer over `Ω × G`. -/
theorem exists_lmf_global_min {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (lam : ℝ)
    (hm : 0 < m) (hne : ∃ Φ₀ : Matrix (Fin d) (Fin m) ℝ, IsFeasiblePhi Φ₀) :
    ∃ (R' : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ' : Matrix (Fin d) (Fin m) ℝ),
      IsLinearFactor R' ∧ IsFeasiblePhi Φ' ∧
        ∀ (R : Matrix (Fin D) (FeatureIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ),
          IsLinearFactor R → IsFeasiblePhi Φ →
            rqmfLoss X lam R' Φ' ≤ rqmfLoss X lam R Φ := by
  let c_opt : Fin D → ℝ := (m : ℝ)⁻¹ • (X *ᵥ fun _ ↦ 1)
  let F : Matrix (Fin d) (Fin m) ℝ → ℝ := fun Φ ↦ qmfLoss X (packR c_opt (X * Φᵀ) 0) Φ
  have hcontF : Continuous F := by
    have hpack : Continuous (fun Φ : Matrix (Fin d) (Fin m) ℝ ↦ packR c_opt (X * Φᵀ) 0) := by
      refine continuous_matrix fun k idx ↦ ?_
      rcases idx with i | i | ij
      · simp_rw [packR_inl]; exact continuous_const
      · simp_rw [packR_inr_inl]
        exact (continuous_apply_apply k i).comp
          (continuous_const.matrix_mul continuous_id.matrix_transpose)
      · simp_rw [packR_inr_inr]; exact continuous_const
    exact (continuous_qmfLoss X).comp (hpack.prodMk continuous_id)
  obtain ⟨Φ', hΦ', hminF⟩ :=
    (isCompact_isFeasiblePhi d m).exists_isMinOn hne hcontF.continuousOn
  let R' := packR c_opt (X * Φ'ᵀ) 0
  have hR' : IsLinearFactor R' := by rw [isLinearFactor_iff, unpackQ_packR]
  refine ⟨R', Φ', hR', hΦ', fun R Φ hR hΦ ↦ ?_⟩
  rw [rqmfLoss_of_isLinearFactor X lam hR' Φ', rqmfLoss_of_isLinearFactor X lam hR Φ]
  have hR_eq : R = packR (unpackC R) (unpackA R) 0 := by
    conv_lhs => rw [← packR_unpack R]
    rw [(isLinearFactor_iff R).mp hR]
  rw [hR_eq]
  have hopt := qmfLoss_linearFactor_sub_opt X hΦ hm (unpackC R) (unpackA R)
  have hge : 0 ≤ (m : ℝ) * vecL2NormSq (unpackC R - c_opt) + frobNormSq (unpackA R - X * Φᵀ) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg m) (vecL2NormSq_nonneg _)) (frobNormSq_nonneg _)
  exact (hminF hΦ).trans (by linarith)

end Papers.arxiv_2301_12965
