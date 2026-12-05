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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_12965.RegularizedQMF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosDef

/-!
# Adaptive Ridge Tuning, Sensitivity Derivatives, and Proposition 3

Parametric ridge resolvent calculus, first and second derivatives of `s(λ)`, zero-locus
invariance, strict convexity and `O(1 / λ^2)` asymptotic decay of `s'(λ)`, unique adaptive
tuning root existence for `δ ∈ (0, -s'(λ_0))`, specialization to RQMF (Proposition 3), singular
`λ = 0` counterexample to the literal Proposition 3 statement, and an
explicit curved non-vacuity witness for Zhai, Chen, and Sun, *Quadratic Matrix Factorization with
Applications to Manifold Learning* (`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `genGram`, `genSensitivity`: parametric ridge Gram matrix `G₀ + λ J Jᵀ` and sensitivity
  `‖A (G₀ + λ J Jᵀ)⁻¹ J‖_F^2`, shared by RQMF and kernel-RQMF.
* `hasDerivAt_genGram_inv_entry`, `hasDerivAt_genSensitivity`, `hasDerivAt_deriv_genSensitivity`:
  matrix resolvent differentiation and exact first and second derivatives `s'(λ)` and `s''(λ)`.
* `genSensitivity_pos_iff_of_isUnit`, `strictMonoOn_deriv_genSensitivity_Ioi`,
  `tendsto_deriv_genSensitivity_atTop`, `existsUnique_tuning_param_of_genGram`: zero-locus
  invariance, strict monotonicity of `s'`, `O(1 / λ^2)` decay, and unique root of `s'(λ) = -δ`.
* `proposition_3`, `proposition_3_of_pos_dim`, `proposition_3_of_posDef`,
  `proposition_3_of_zero_posDef`, `erratum_prop2_singular_zero_counterexample`,
  `existsUnique_tuning_param_of_pos`, `existsUnique_tuning_param_of_zero_posDef`,
  `tuning_nonvacuity_witness`: RQMF Proposition 3 on the `λ > 0` and `PosDef`
  loci (including `λ = 0` when `T(Φ) T(Φ)ᵀ ≻ 0`), singular `λ = 0` counterexample, `λ = 0`
  adaptive tuning root corollary, and explicit concrete non-vacuity witness.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:3.1}` (Proposition `\ref{prop:2}`,
  adaptive root `s'^{-1}(-δ)` for `δ < -s'(0)`).

## Formalization Notes

* In `manuscript.tex:1487-1489`, Proposition 3 omits the positive-definiteness
  / invertibility condition on `T(Φ) T(Φ)ᵀ` at `λ = 0` (even when `0 < d`, `0 < m`, and `λ ≥ 0`,
  `T(Φ) T(Φ)ᵀ` is singular whenever `d + 1 ≤ m < (2 + 3d + d^2) / 2`).
  `erratum_prop2_singular_zero_counterexample` exhibits a concrete `D = 1, d = 2, m = 4` feasible
  matrix where `rqmfGram Φ 0` is singular (`¬ IsUnit`, `¬ PosDef`) while `sensitivity X Φ lam`
  is strictly positive for `λ > 0`, so `\eqref{equ:41}` is undefined at `λ = 0`, while
  `proposition_3_of_posDef` and `proposition_3_of_zero_posDef` prove Proposition 3 verbatim on the
  full positive-definite locus including `λ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix Filter Topology

/-! ### 1. General Parametric Ridge Resolvent and Sensitivity -/

/-- General parametric ridge Gram matrix `G₀ + λ J Jᵀ`. -/
def genGram {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) :
    Matrix (FeatureIdx d) (FeatureIdx d) ℝ :=
  G₀ + lam • (regJ d * (regJ d)ᵀ)

/-- Definitional expansion of `genGram`. -/
theorem genGram_def {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) :
    genGram G₀ lam = G₀ + lam • (regJ d * (regJ d)ᵀ) := by rfl

/-- Specialization `rqmfGram Φ lam = genGram (T(Φ) T(Φ)ᵀ) lam`. -/
theorem rqmfGram_eq_genGram {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    rqmfGram Φ lam = genGram (liftT Φ * (liftT Φ)ᵀ) lam := by
  rw [rqmfGram_def, genGram_def]

/-- Symmetry of `genGram G₀ lam` when `G₀` is symmetric. -/
theorem isSymm_genGram {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hG₀ : G₀.IsSymm) (lam : ℝ) : (genGram G₀ lam).IsSymm := by
  rw [genGram_def, IsSymm, transpose_add, hG₀.eq, transpose_smul, transpose_mul,
    transpose_transpose]

/-- Symmetry of `G₀` recovered from symmetry of `genGram G₀ lam`. -/
theorem isSymm_of_isSymm_genGram {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    {lam : ℝ} (hM : (genGram G₀ lam).IsSymm) : G₀.IsSymm := by
  have h := hM.eq
  rw [genGram_def, transpose_add, transpose_smul, transpose_mul, transpose_transpose] at h
  exact add_right_cancel h

/-- Hermitian property of `genGram G₀ lam` when `G₀` is symmetric. -/
theorem isHermitian_genGram {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hG₀ : G₀.IsSymm) (lam : ℝ) : (genGram G₀ lam).IsHermitian :=
  isSymm_genGram hG₀ lam

/-- Continuity of `lam ↦ genGram G₀ lam`. -/
theorem continuous_genGram {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) :
    Continuous (genGram G₀) := by
  rw [show genGram G₀ = fun lam ↦ G₀ + lam • (regJ d * (regJ d)ᵀ) from funext (genGram_def G₀)]
  exact continuous_const.add (continuous_id.smul continuous_const)

/-- Quadratic form of `genGram G₀ lam`. -/
theorem dotProduct_genGram_mulVec {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ)
    (lam : ℝ) (w : FeatureIdx d → ℝ) :
    w ⬝ᵥ (genGram G₀ lam *ᵥ w) = w ⬝ᵥ (G₀ *ᵥ w) + lam * vecL2NormSq ((regJ d)ᵀ *ᵥ w) := by
  rw [genGram_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
    show w ⬝ᵥ ((regJ d * (regJ d)ᵀ) *ᵥ w) = vecL2NormSq ((regJ d)ᵀ *ᵥ w) by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← vecL2NormSq_eq_dotProduct]]

/-- Positive semidefiniteness of `genGram G₀ lam` for `G₀.PosSemidef` and `0 ≤ lam`. -/
theorem genGram_posSemidef {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hG₀ : G₀.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam) : (genGram G₀ lam).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_genGram hG₀.isHermitian lam)
    fun w ↦ ?_
  rw [star_trivial, dotProduct_genGram_mulVec]
  exact add_nonneg (by simpa using hG₀.dotProduct_mulVec_nonneg w)
    (mul_nonneg hlam (vecL2NormSq_nonneg _))

/-- Monotonicity of positive definiteness of `genGram G₀ lam` in `lam`. -/
theorem genGram_posDef_of_posDef_of_le {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    {lam₁ lam₂ : ℝ} (hM₁ : (genGram G₀ lam₁).PosDef) (hle : lam₁ ≤ lam₂) :
    (genGram G₀ lam₂).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_genGram (isSymm_of_isSymm_genGram hM₁.isHermitian) lam₂) fun w hw ↦ ?_
  have h1 : 0 < w ⬝ᵥ (genGram G₀ lam₁ *ᵥ w) := by simpa using hM₁.dotProduct_mulVec_pos hw
  rw [star_trivial, dotProduct_genGram_mulVec]; rw [dotProduct_genGram_mulVec] at h1
  nlinarith [vecL2NormSq_nonneg ((regJ d)ᵀ *ᵥ w)]

/-- Positive definiteness of `genGram G₀ lam` when `G₀.PosDef` and `0 ≤ lam`. -/
theorem genGram_posDef_of_posDef {d : ℕ} {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hG₀ : G₀.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) : (genGram G₀ lam).PosDef :=
  genGram_posDef_of_posDef_of_le (by simpa [genGram_def] using hG₀) hlam

/-- The invertible locus `{λ | IsUnit (genGram G₀ λ)}` is open. -/
theorem isOpen_setOf_isUnit_genGram {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) :
    IsOpen {lam : ℝ | IsUnit (genGram G₀ lam)} := by
  rw [show {lam : ℝ | IsUnit (genGram G₀ lam)} =
      (fun lam ↦ (genGram G₀ lam).det) ⁻¹' {x : ℝ | x ≠ 0} by
    ext lam; simp [Matrix.isUnit_iff_isUnit_det]]
  exact isOpen_ne.preimage (continuous_genGram G₀).matrix_det

/-- The positive-definite locus `{λ | (genGram G₀ λ).PosDef}` is open. -/
theorem isOpen_setOf_posDef_genGram {d : ℕ} (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) :
    IsOpen {lam : ℝ | (genGram G₀ lam).PosDef} := by
  by_cases hG₀ : G₀.IsSymm
  · rw [show {lam : ℝ | (genGram G₀ lam).PosDef} =
        genGram G₀ ⁻¹' {M : Matrix (FeatureIdx d) (FeatureIdx d) ℝ |
          ∀ x : FeatureIdx d → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} by
      ext lam; simp only [Set.mem_ofPred_eq, Set.mem_preimage, RCLike.re_to_real, star_trivial]
      exact ⟨fun h x hx ↦ by simpa using h.dotProduct_mulVec_pos hx,
        fun h ↦ PosDef.of_dotProduct_mulVec_pos (isHermitian_genGram hG₀ lam)
          fun x hx ↦ by simpa using h x hx⟩]
    exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := FeatureIdx d) (𝕜 := ℝ)).preimage
      (continuous_genGram G₀)
  · rw [show {lam : ℝ | (genGram G₀ lam).PosDef} = ∅ from Set.eq_empty_of_forall_notMem
      fun _ h ↦ hG₀ (isSymm_of_isSymm_genGram h.isHermitian)]
    exact isOpen_empty

/-- General parametric sensitivity `s(λ) = ‖A (G₀ + λ J Jᵀ)⁻¹ J‖_F^2`. -/
def genSensitivity {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) : ℝ :=
  frobNormSq (A * (genGram G₀ lam)⁻¹ * regJ d)

/-- Definitional expansion of `genSensitivity`. -/
theorem genSensitivity_def {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) :
    genSensitivity A G₀ lam = frobNormSq (A * (genGram G₀ lam)⁻¹ * regJ d) := by rfl

/-- Nonnegativity of `genSensitivity`. -/
theorem genSensitivity_nonneg {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) :
    0 ≤ genSensitivity A G₀ lam := frobNormSq_nonneg _

/-- Specialization of `genSensitivity` to standard RQMF `sensitivity`. -/
theorem sensitivity_eq_genSensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (lam : ℝ) :
    sensitivity X Φ lam = genSensitivity (X * (liftT Φ)ᵀ) (liftT Φ * (liftT Φ)ᵀ) lam := by
  rw [sensitivity_def, rqmfBestR_eq_mul_rqmfGram_inv, rqmfGram_eq_genGram, genSensitivity_def]

/-- Trace expression `genSensitivity A G₀ λ = (Y(λ) Y(λ)ᵀ).trace`. -/
theorem genSensitivity_eq_trace {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) (lam : ℝ) :
    genSensitivity A G₀ lam =
      ((A * (genGram G₀ lam)⁻¹ * regJ d) * (A * (genGram G₀ lam)⁻¹ * regJ d)ᵀ).trace := by
  rw [genSensitivity_def, frobNormSq_eq_trace_mul_transpose]

private lemma inv_sub_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₀ : Matrix ι ι ℝ} (h1 : IsUnit M₁) (h0 : IsUnit M₀) :
    M₁⁻¹ - M₀⁻¹ = -(M₁⁻¹ * (M₁ - M₀) * M₀⁻¹) := by
  have h1d := (Matrix.isUnit_iff_isUnit_det M₁).mp h1
  have h0d := (Matrix.isUnit_iff_isUnit_det M₀).mp h0
  rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ h1d, Matrix.one_mul,
    Matrix.mul_assoc M₁⁻¹ M₀ M₀⁻¹, mul_nonsing_inv _ h0d, Matrix.mul_one, neg_sub]

/-- Entrywise derivative of the parametric ridge resolvent `(genGram G₀ λ)⁻¹`. -/
theorem hasDerivAt_genGram_inv_entry {d : ℕ}
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) {lam₀ : ℝ}
    (hM₀ : IsUnit (genGram G₀ lam₀)) (i j : FeatureIdx d) :
    HasDerivAt (fun lam ↦ (genGram G₀ lam)⁻¹ i j)
      ((-(genGram G₀ lam₀)⁻¹ * (regJ d * (regJ d)ᵀ) * (genGram G₀ lam₀)⁻¹) i j) lam₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_eq : slope (fun lam ↦ (genGram G₀ lam)⁻¹ i j) lam₀ =ᶠ[𝓝[≠] lam₀]
      fun lam ↦ (-(genGram G₀ lam)⁻¹ * (regJ d * (regJ d)ᵀ) * (genGram G₀ lam₀)⁻¹) i j := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_setOf_isUnit_genGram G₀).mem_nhds hM₀), self_mem_nhdsWithin] with lam hM hne
    have hinv := inv_sub_inv_eq hM hM₀
    rw [show genGram G₀ lam - genGram G₀ lam₀ = (lam - lam₀) • (regJ d * (regJ d)ᵀ) by
      rw [genGram_def, genGram_def, sub_smul]; abel,
      Matrix.mul_smul, Matrix.smul_mul, ← neg_smul] at hinv
    rw [slope_def_field, show (genGram G₀ lam)⁻¹ i j - (genGram G₀ lam₀)⁻¹ i j =
        (-(lam - lam₀) • ((genGram G₀ lam)⁻¹ * (regJ d * (regJ d)ᵀ) *
          (genGram G₀ lam₀)⁻¹)) i j from congrFun (congrFun hinv i) j,
      Matrix.smul_apply, smul_eq_mul, neg_mul, neg_div,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne), Matrix.neg_mul, Matrix.neg_mul,
      Matrix.neg_apply]
  have hinv_at := continuousAt_matrix_inv (genGram G₀ lam₀) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hM₀).ne_zero)
  have hcont_mat : Continuous (fun M : Matrix (FeatureIdx d) (FeatureIdx d) ℝ ↦
      (-M * (regJ d * (regJ d)ᵀ) * (genGram G₀ lam₀)⁻¹) i j) :=
    (continuous_apply_apply i j).comp
      ((continuous_id.neg.matrix_mul continuous_const).matrix_mul continuous_const)
  exact ((hcont_mat.continuousAt.comp (hinv_at.comp (continuous_genGram G₀).continuousAt)).tendsto
    |>.mono_left nhdsWithin_le_nhds).congr' hslope_eq.symm

/-- Entrywise derivative of `λ ↦ (B * (genGram G₀ λ)⁻¹ * C) i j`. -/
theorem hasDerivAt_mul_genGram_inv_mul_entry {ι κ : Type*} {d : ℕ}
    (B : Matrix ι (FeatureIdx d) ℝ) (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ)
    (C : Matrix (FeatureIdx d) κ ℝ) {lam₀ : ℝ} (hM₀ : IsUnit (genGram G₀ lam₀))
    (i : ι) (j : κ) :
    HasDerivAt (fun lam ↦ (B * (genGram G₀ lam)⁻¹ * C) i j)
      ((-(B * (genGram G₀ lam₀)⁻¹ * regJ d) *
        ((regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * C)) i j) lam₀ := by
  rw [show (fun lam ↦ (B * (genGram G₀ lam)⁻¹ * C) i j) =
      fun lam ↦ ∑ a : FeatureIdx d, ∑ b : FeatureIdx d,
        B i a * (genGram G₀ lam)⁻¹ a b * C b j by
    ext lam; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]]
  refine (HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
    ((hasDerivAt_genGram_inv_entry G₀ hM₀ a b).const_mul (B i a)).mul_const (C b j)).congr_deriv ?_
  rw [show -(B * (genGram G₀ lam₀)⁻¹ * regJ d) * ((regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * C) =
      B * (-(genGram G₀ lam₀)⁻¹ * (regJ d * (regJ d)ᵀ) * (genGram G₀ lam₀)⁻¹) * C by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]]
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- First derivative formula for `genSensitivity A G₀`:
`s'(λ_0) = -2 * tr(Y(λ_0) P(λ_0) Y(λ_0)ᵀ)`. -/
theorem hasDerivAt_genSensitivity {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    let Y := A * (genGram G₀ lam₀)⁻¹ * regJ d
    let P := (regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d
    HasDerivAt (genSensitivity A G₀) (-2 * (Y * P * Yᵀ).trace) lam₀ := by
  intro Y P
  rw [show genSensitivity A G₀ = fun lam ↦ ∑ k : Fin D, ∑ q : QuadIdx d,
      (A * (genGram G₀ lam)⁻¹ * regJ d) k q ^ 2 by ext lam; rw [genSensitivity_def, frobNormSq_def]]
  have hsq : ∀ (k : Fin D) (q : QuadIdx d),
      HasDerivAt (fun lam ↦ (A * (genGram G₀ lam)⁻¹ * regJ d) k q ^ 2)
        (2 * Y k q * (-(Y * P)) k q) lam₀ := fun k q ↦
    ((hasDerivAt_mul_genGram_inv_mul_entry A G₀ (regJ d) hM₀.isUnit k q).pow 2).congr_deriv
      (by simp only [Y, P, Nat.cast_ofNat, Matrix.neg_mul]; ring)
  refine (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun q _ ↦ hsq k q).congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
    Matrix.neg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Exact first derivative `deriv (genSensitivity A G₀) λ_0` when `(genGram G₀ λ_0).PosDef`. -/
theorem deriv_genSensitivity_eq {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    let Y := A * (genGram G₀ lam₀)⁻¹ * regJ d
    let P := (regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d
    deriv (genSensitivity A G₀) lam₀ = -2 * (Y * P * Yᵀ).trace :=
  (hasDerivAt_genSensitivity A hM₀).deriv

private lemma isSymm_regJ_mul_inv_mul_regJ {d : ℕ}
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam : ℝ}
    (hM : (genGram G₀ lam).PosDef) :
    ((regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d).IsSymm := by
  have hsymm : (genGram G₀ lam).IsSymm := hM.isHermitian
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hsymm.eq, Matrix.mul_assoc]

private lemma row_deriv_triple_sum_eq {d : ℕ} (y : QuadIdx d → ℝ)
    {P : Matrix (QuadIdx d) (QuadIdx d) ℝ} (hP : P.IsSymm) :
    (∑ q : QuadIdx d, ∑ r : QuadIdx d,
      ((-(y ᵥ* P) r * P r q + y r * -(P * P) r q) * y q + y r * P r q * -(y ᵥ* P) q)) =
      -3 * (y ⬝ᵥ ((P * P) *ᵥ y)) := by
  let z : QuadIdx d → ℝ := P *ᵥ y
  have hz : y ᵥ* P = z := by rw [← mulVec_transpose, hP.eq]
  have hyPz : y ⬝ᵥ ((P * P) *ᵥ y) = z ⬝ᵥ z := by
    rw [← mulVec_mulVec y P P, dotProduct_mulVec, ← mulVec_transpose, hP.eq]
  have h1 : (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(z r * P r q * y q)) = -(z ⬝ᵥ z) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib, z, dotProduct, mulVec, Finset.mul_sum,
      mul_assoc]
  have h2 : (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(y r * (P * P) r q * y q)) = -(z ⬝ᵥ z) := by
    rw [Finset.sum_comm, ← hyPz]; simp only [Finset.sum_neg_distrib, dotProduct, mulVec,
      Finset.mul_sum, mul_assoc]
  have h3 : (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(y r * P r q * z q)) = -(z ⬝ᵥ z) := by
    simp only [Finset.sum_neg_distrib, neg_inj, z, dotProduct, mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [hP.apply q r]; ring
  rw [hz, hyPz, show (∑ q : QuadIdx d, ∑ r : QuadIdx d,
      ((-(z r) * P r q + y r * -(P * P) r q) * y q + y r * P r q * -(z q))) =
      (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(z r * P r q * y q)) +
      (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(y r * (P * P) r q * y q)) +
      (∑ q : QuadIdx d, ∑ r : QuadIdx d, -(y r * P r q * z q)) by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring, h1, h2, h3]
  ring

/-- Second derivative formula for `genSensitivity A G₀`:
`s''(λ_0) = 6 * tr(Y(λ_0) P(λ_0)^2 Y(λ_0)ᵀ) = 6 * ‖Y(λ_0) P(λ_0)‖_F^2`. -/
theorem hasDerivAt_deriv_genSensitivity {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    let Y := A * (genGram G₀ lam₀)⁻¹ * regJ d
    let P := (regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d
    HasDerivAt (deriv (genSensitivity A G₀)) (6 * (Y * (P * P) * Yᵀ).trace) lam₀ := by
  intro Y P
  have hev : deriv (genSensitivity A G₀) =ᶠ[𝓝 lam₀] fun lam ↦
      -2 * ∑ k : Fin D, ∑ q : QuadIdx d, ∑ r : QuadIdx d,
        (A * (genGram G₀ lam)⁻¹ * regJ d) k r *
          ((regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d) r q *
          (A * (genGram G₀ lam)⁻¹ * regJ d) k q := by
    filter_upwards [(isOpen_setOf_posDef_genGram G₀).mem_nhds hM₀] with lam hM
    rw [deriv_genSensitivity_eq A hM]; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  have hY : ∀ k r, HasDerivAt (fun lam ↦ (A * (genGram G₀ lam)⁻¹ * regJ d) k r)
      ((-(Y * P)) k r) lam₀ := fun k r ↦
    (hasDerivAt_mul_genGram_inv_mul_entry A G₀ (regJ d) hM₀.isUnit k r).congr_deriv
      (by simp only [Y, P, Matrix.neg_mul])
  have hP : ∀ r q, HasDerivAt (fun lam ↦ ((regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d) r q)
      ((-(P * P)) r q) lam₀ := fun r q ↦
    (hasDerivAt_mul_genGram_inv_mul_entry (regJ d)ᵀ G₀ (regJ d) hM₀.isUnit r q).congr_deriv
      (by simp only [P, Matrix.neg_mul])
  refine (((HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun q _ ↦
    HasDerivAt.fun_sum fun r _ ↦ ((hY k r).fun_mul (hP r q)).fun_mul (hY k q)).const_mul
      (-2 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hrow : ∀ k : Fin D, (∑ q : QuadIdx d, ∑ r : QuadIdx d,
      (((-(Y * P)) k r * P r q + Y k r * (-(P * P)) r q) * Y k q +
        Y k r * P r q * (-(Y * P)) k q)) = -3 * (Y k ⬝ᵥ ((P * P) *ᵥ Y k)) := fun k ↦ by
    have hYP : ∀ s, (Y * P) k s = (Y k ᵥ* P) s := fun _ ↦ rfl
    simp_rw [Matrix.neg_apply, hYP]
    exact row_deriv_triple_sum_eq (Y k) (isSymm_regJ_mul_inv_mul_regJ hM₀)
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k, ← Finset.mul_sum, ← trace_mul_mat_mul_transpose_eq]
  ring

/-- Frobenius-norm form of the second derivative `s''(λ_0) = 6 ‖Y(λ_0) P(λ_0)‖_F^2`. -/
theorem deriv_deriv_genSensitivity_eq_frobNormSq {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    let Y := A * (genGram G₀ lam₀)⁻¹ * regJ d
    let P := (regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d
    deriv (deriv (genSensitivity A G₀)) lam₀ = 6 * frobNormSq (Y * P) := by
  intro Y P
  rw [(hasDerivAt_deriv_genSensitivity A hM₀).deriv, frobNormSq_eq_trace_mul_transpose,
    transpose_mul Y P, (isSymm_regJ_mul_inv_mul_regJ hM₀).eq]
  simp only [Y, P, Matrix.mul_assoc]

/-- Nonpositivity of `s'(λ_0)` whenever `(genGram G₀ λ_0).PosDef`. -/
theorem deriv_genSensitivity_nonpos {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    deriv (genSensitivity A G₀) lam₀ ≤ 0 := by
  rw [deriv_genSensitivity_eq A hM₀]
  linarith [trace_mul_posDef_mul_transpose_nonneg (A * (genGram G₀ lam₀)⁻¹ * regJ d)
    (regJ_transpose_mul_inv_mul_regJ_posDef hM₀)]

/-- Nonnegativity of `s''(λ_0)` whenever `(genGram G₀ λ_0).PosDef`. -/
theorem deriv_deriv_genSensitivity_nonneg {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) :
    0 ≤ deriv (deriv (genSensitivity A G₀)) lam₀ := by
  rw [deriv_deriv_genSensitivity_eq_frobNormSq A hM₀]
  exact mul_nonneg (by norm_num) (frobNormSq_nonneg _)

/-- Strict negativity `s'(λ_0) < 0` when `(genGram G₀ λ_0).PosDef` and `0 < s(λ_0)`. -/
theorem deriv_genSensitivity_neg_of_pos {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) (hs : 0 < genSensitivity A G₀ lam₀) :
    deriv (genSensitivity A G₀) lam₀ < 0 := by
  rw [deriv_genSensitivity_eq A hM₀]
  linarith [(trace_mul_posDef_mul_transpose_pos_iff (A * (genGram G₀ lam₀)⁻¹ * regJ d)
    (regJ_transpose_mul_inv_mul_regJ_posDef hM₀)).mpr ((frobNormSq_pos_iff _).mp hs)]

/-- Strict positivity `s''(λ_0) > 0` when `(genGram G₀ λ_0).PosDef` and `0 < s(λ_0)`. -/
theorem deriv_deriv_genSensitivity_pos_of_pos {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₀ : ℝ}
    (hM₀ : (genGram G₀ lam₀).PosDef) (hs : 0 < genSensitivity A G₀ lam₀) :
    0 < deriv (deriv (genSensitivity A G₀)) lam₀ := by
  rw [deriv_deriv_genSensitivity_eq_frobNormSq A hM₀]
  have hP := regJ_transpose_mul_inv_mul_regJ_posDef hM₀
  have hYP : (A * (genGram G₀ lam₀)⁻¹ * regJ d) *
      ((regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d) ≠ 0 := fun h0 ↦ by
    have hPdet := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
    have h := congrArg (· * ((regJ d)ᵀ * (genGram G₀ lam₀)⁻¹ * regJ d)⁻¹) h0
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hPdet, Matrix.mul_one, Matrix.zero_mul] at h
    exact (frobNormSq_pos_iff _).mp hs h
  exact mul_pos (by norm_num) ((frobNormSq_pos_iff _).mpr hYP)

/-- Algebraic resolvent relation `Y(λ₂) = Y(λ₁) * (I + (λ₁ - λ₂) P(λ₂))`. -/
theorem genResp_eq_mul_one_add_smul {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) {lam₁ lam₂ : ℝ}
    (h1 : IsUnit (genGram G₀ lam₁)) (h2 : IsUnit (genGram G₀ lam₂)) :
    A * (genGram G₀ lam₂)⁻¹ * regJ d =
      (A * (genGram G₀ lam₁)⁻¹ * regJ d) *
        (1 + (lam₁ - lam₂) • ((regJ d)ᵀ * (genGram G₀ lam₂)⁻¹ * regJ d)) := by
  have hinv : (genGram G₀ lam₂)⁻¹ - (genGram G₀ lam₁)⁻¹ =
      (lam₁ - lam₂) • ((genGram G₀ lam₁)⁻¹ * (regJ d * (regJ d)ᵀ) * (genGram G₀ lam₂)⁻¹) := by
    rw [← neg_sub (genGram G₀ lam₁)⁻¹ (genGram G₀ lam₂)⁻¹, inv_sub_inv_eq h1 h2, neg_neg,
      show genGram G₀ lam₁ - genGram G₀ lam₂ = (lam₁ - lam₂) • (regJ d * (regJ d)ᵀ) by
        rw [genGram_def, genGram_def, sub_smul]; abel, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  refine eq_add_of_sub_eq' ?_
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hinv, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Zero-locus invariance: `s(λ₁) > 0 ↔ s(λ₂) > 0` across any invertible parameters. -/
theorem genSensitivity_pos_iff_of_isUnit {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    (G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ) {lam₁ lam₂ : ℝ}
    (h1 : IsUnit (genGram G₀ lam₁)) (h2 : IsUnit (genGram G₀ lam₂)) :
    0 < genSensitivity A G₀ lam₁ ↔ 0 < genSensitivity A G₀ lam₂ := by
  simp only [genSensitivity_def, frobNormSq_pos_iff]
  refine ⟨fun hne h0 ↦ hne ?_, fun hne h0 ↦ hne ?_⟩
  · have h := genResp_eq_mul_one_add_smul A G₀ h2 h1; rwa [h0, Matrix.zero_mul] at h
  · have h := genResp_eq_mul_one_add_smul A G₀ h1 h2; rwa [h0, Matrix.zero_mul] at h

/-- Positivity propagation `0 < s(λ₁) → 0 < s(λ₂)` on the positive-definite locus. -/
theorem genSensitivity_pos_of_posDef {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam₁ lam₂ : ℝ}
    (h1 : (genGram G₀ lam₁).PosDef) (h2 : (genGram G₀ lam₂).PosDef)
    (hs : 0 < genSensitivity A G₀ lam₁) : 0 < genSensitivity A G₀ lam₂ :=
  (genSensitivity_pos_iff_of_isUnit A G₀ h1.isUnit h2.isUnit).mp hs

/-- Strict monotonicity of `s'` on `(λ_lo, +∞)` when `genGram` is positive definite and `s > 0`
at some point above `λ_lo`. -/
theorem strictMonoOn_deriv_genSensitivity_Ioi {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam_lo : ℝ}
    (hM : ∀ lam > lam_lo, (genGram G₀ lam).PosDef)
    (hpos : ∃ lam₁ > lam_lo, 0 < genSensitivity A G₀ lam₁) :
    StrictMonoOn (deriv (genSensitivity A G₀)) (Set.Ioi lam_lo) := by
  rcases hpos with ⟨lam₁, hlam₁, hs₁⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioi lam_lo) (fun lam hlam ↦
    (hasDerivAt_deriv_genSensitivity A (hM lam hlam)).continuousAt.continuousWithinAt)
    fun lam hlam ↦ ?_
  rw [interior_Ioi] at hlam
  exact deriv_deriv_genSensitivity_pos_of_pos A (hM lam hlam)
    (genSensitivity_pos_of_posDef A (hM lam₁ hlam₁) (hM lam hlam) hs₁)

/-- Strict monotonicity of `s'` on `[λ_lo, +∞)` when `(genGram G₀ λ_lo).PosDef` and
`0 < s(λ_lo)`. -/
theorem strictMonoOn_deriv_genSensitivity_Ici {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} {lam_lo : ℝ}
    (hM₀ : (genGram G₀ lam_lo).PosDef) (hs₀ : 0 < genSensitivity A G₀ lam_lo) :
    StrictMonoOn (deriv (genSensitivity A G₀)) (Set.Ici lam_lo) := by
  have hM : ∀ lam ∈ Set.Ici lam_lo, (genGram G₀ lam).PosDef :=
    fun _ hlam ↦ genGram_posDef_of_posDef_of_le hM₀ hlam
  refine strictMonoOn_of_deriv_pos (convex_Ici lam_lo) (fun lam hlam ↦
    (hasDerivAt_deriv_genSensitivity A (hM lam hlam)).continuousAt.continuousWithinAt)
    fun lam hlam ↦ ?_
  rw [interior_Ici] at hlam
  exact deriv_deriv_genSensitivity_pos_of_pos A (hM lam (le_of_lt hlam))
    (genSensitivity_pos_of_posDef A hM₀ (hM lam (le_of_lt hlam)) hs₀)

/-- Frobenius-Cauchy-Schwarz inequality `‖B u‖_2^2 ≤ ‖B‖_F^2 ‖u‖_2^2`. -/
theorem vecL2NormSq_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℝ) (u : κ → ℝ) :
    vecL2NormSq (B *ᵥ u) ≤ frobNormSq B * vecL2NormSq u := by
  rw [vecL2NormSq_def, frobNormSq_def, vecL2NormSq_def, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) u

/-- Range domination bound `‖(B Eᵀ) w‖_2^2 ≤ ‖B‖_F^2 (wᵀ E Eᵀ w)` for any factor matrices `B, E`. -/
theorem exists_bound_vecL2NormSq_mul_transpose {D d κ : ℕ}
    (B : Matrix (Fin D) (Fin κ) ℝ) (E : Matrix (FeatureIdx d) (Fin κ) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : FeatureIdx d → ℝ, vecL2NormSq ((B * Eᵀ) *ᵥ w) ≤ C * (w ⬝ᵥ ((E * Eᵀ) *ᵥ w)) := by
  refine ⟨frobNormSq B, frobNormSq_nonneg B, fun w ↦ ?_⟩
  rw [← mulVec_mulVec w B Eᵀ, ← mulVec_mulVec w E Eᵀ, dotProduct_mulVec, ← mulVec_transpose,
    ← vecL2NormSq_eq_dotProduct]
  exact vecL2NormSq_mulVec_le B (Eᵀ *ᵥ w)

private lemma resolvent_quad_bound {d : ℕ}
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} (hpsd : G₀.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (hM : (genGram G₀ lam).PosDef) (u : QuadIdx d → ℝ) :
    let v := (genGram G₀ lam)⁻¹ *ᵥ (regJ d *ᵥ u)
    u ⬝ᵥ (((regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d) *ᵥ u) ≤ vecL2NormSq u / lam ∧
    v ⬝ᵥ (G₀ *ᵥ v) ≤ vecL2NormSq u / (4 * lam) := by
  intro v
  have hMv : genGram G₀ lam *ᵥ v = regJ d *ᵥ u := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
      one_mulVec]
  have hdot_eq : u ⬝ᵥ (((regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d) *ᵥ u) =
      u ⬝ᵥ ((regJ d)ᵀ *ᵥ v) := by
    dsimp only [v]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hPeq : u ⬝ᵥ ((regJ d)ᵀ *ᵥ v) = v ⬝ᵥ (G₀ *ᵥ v) + lam * vecL2NormSq ((regJ d)ᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, ← hMv, dotProduct_comm,
      dotProduct_genGram_mulVec]
  have hcs_sq : (u ⬝ᵥ ((regJ d)ᵀ *ᵥ v)) ^ 2 ≤
      vecL2NormSq ((regJ d)ᵀ *ᵥ v) * vecL2NormSq u := by
    simpa [dotProduct, vecL2NormSq_def, mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (QuadIdx d))
        (fun ij ↦ ((regJ d)ᵀ *ᵥ v) ij) u
  let a := Real.sqrt (vecL2NormSq ((regJ d)ᵀ *ᵥ v)); let r := Real.sqrt (vecL2NormSq u)
  have ha2 : a ^ 2 = vecL2NormSq ((regJ d)ᵀ *ᵥ v) := Real.sq_sqrt (vecL2NormSq_nonneg _)
  have hr2 : r ^ 2 = vecL2NormSq u := Real.sq_sqrt (vecL2NormSq_nonneg _)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _; have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hb0 : 0 ≤ v ⬝ᵥ (G₀ *ᵥ v) := by simpa using hpsd.dotProduct_mulVec_nonneg v
  rw [← ha2] at hPeq
  have hlhs_le : u ⬝ᵥ ((regJ d)ᵀ *ᵥ v) ≤ a * r := by
    have hsq : (u ⬝ᵥ ((regJ d)ᵀ *ᵥ v)) ^ 2 ≤ (a * r) ^ 2 := by rw [mul_pow, ha2, hr2]; exact hcs_sq
    nlinarith [mul_nonneg ha0 hr0]
  have hla : lam * a ≤ r := by
    by_cases ha : a = 0
    · rw [ha, mul_zero]; exact hr0
    · have := lt_of_le_of_ne ha0 (Ne.symm ha); nlinarith
  exact ⟨by rw [hdot_eq, le_div_iff₀ hlam, mul_comm, ← hr2]; nlinarith,
    by rw [le_div_iff₀ (by positivity), mul_comm, ← hr2]; nlinarith [sq_nonneg (2 * lam * a - r)]⟩

/-- Quantitative `O(1 / λ)` sensitivity bound and `O(1 / λ^2)` derivative decay bound. -/
theorem abs_deriv_genSensitivity_le {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} (hpsd : G₀.PosSemidef)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ w : FeatureIdx d → ℝ, vecL2NormSq (A *ᵥ w) ≤ C * (w ⬝ᵥ (G₀ *ᵥ w)))
    {lam : ℝ} (hlam : 0 < lam) (hM : (genGram G₀ lam).PosDef) :
    genSensitivity A G₀ lam ≤ (Fintype.card (QuadIdx d) : ℝ) * C / (4 * lam) ∧
    |deriv (genSensitivity A G₀) lam| ≤ (Fintype.card (QuadIdx d) : ℝ) * C / (2 * lam ^ 2) := by
  let Y := A * (genGram G₀ lam)⁻¹ * regJ d
  let P := (regJ d)ᵀ * (genGram G₀ lam)⁻¹ * regJ d
  have hs_le : genSensitivity A G₀ lam ≤ (Fintype.card (QuadIdx d) : ℝ) * C / (4 * lam) := by
    rw [show genSensitivity A G₀ lam =
        ∑ q : QuadIdx d, vecL2NormSq (Y *ᵥ Pi.single q (1 : ℝ)) by
      rw [genSensitivity_def, frobNormSq_def, Finset.sum_comm]
      simp only [mulVec_single_one, col_apply, vecL2NormSq_def]; dsimp only [Y]]
    refine (Finset.sum_le_sum (g := fun _ ↦ C / (4 * lam)) fun q _ ↦ ?_).trans_eq (by
      simp [Finset.sum_const, nsmul_eq_mul]; ring)
    let u : QuadIdx d → ℝ := Pi.single q (1 : ℝ)
    let v : FeatureIdx d → ℝ := (genGram G₀ lam)⁻¹ *ᵥ (regJ d *ᵥ u)
    have hqbd := (resolvent_quad_bound hpsd hlam hM u).2
    rw [show vecL2NormSq u = 1 by simp [u, vecL2NormSq_def, Pi.single_apply]] at hqbd
    rw [show Y *ᵥ u = A *ᵥ v by simp only [Y, v, Matrix.mul_assoc, ← mulVec_mulVec]]
    exact (hbound v).trans ((mul_le_mul_of_nonneg_left hqbd hC).trans_eq (mul_one_div C (4 * lam)))
  have htr_le : (Y * P * Yᵀ).trace ≤ genSensitivity A G₀ lam / lam := by
    rw [trace_mul_mat_mul_transpose_eq]
    refine (Finset.sum_le_sum fun k _ ↦ (resolvent_quad_bound hpsd hlam hM (Y k)).1).trans_eq ?_
    rw [← Finset.sum_div, genSensitivity_def, frobNormSq_def]; simp_rw [vecL2NormSq_def]; rfl
  refine ⟨hs_le, ?_⟩
  rw [show |deriv (genSensitivity A G₀) lam| = 2 * (Y * P * Yᵀ).trace by
    rw [abs_of_nonpos (deriv_genSensitivity_nonpos A hM), deriv_genSensitivity_eq A hM]; ring]
  calc 2 * (Y * P * Yᵀ).trace
      ≤ 2 * (genSensitivity A G₀ lam / lam) := mul_le_mul_of_nonneg_left htr_le (by norm_num)
    _ ≤ 2 * (((Fintype.card (QuadIdx d) : ℝ) * C / (4 * lam)) / lam) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs_le hlam.le) (by norm_num)
    _ = (Fintype.card (QuadIdx d) : ℝ) * C / (2 * lam ^ 2) := by field_simp [hlam.ne']; ring

/-- Asymptotic decay `s'(λ) → 0` as `λ → +∞`. -/
theorem tendsto_deriv_genSensitivity_atTop {D d : ℕ} (A : Matrix (Fin D) (FeatureIdx d) ℝ)
    {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ} (hpsd : G₀.PosSemidef)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : FeatureIdx d → ℝ, vecL2NormSq (A *ᵥ w) ≤ C * (w ⬝ᵥ (G₀ *ᵥ w)))
    (hM : ∀ᶠ lam in atTop, (genGram G₀ lam).PosDef) :
    Tendsto (deriv (genSensitivity A G₀)) atTop (𝓝 0) := by
  rcases hbound with ⟨C, hC, hbd⟩
  have h_upper : Tendsto (fun lam : ℝ ↦ (Fintype.card (QuadIdx d) : ℝ) * C / (2 * lam ^ 2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h_upper.neg)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hM, eventually_gt_atTop (0 : ℝ)] with lam hMlam hlam
    linarith [(abs_le.mp (abs_deriv_genSensitivity_le A hpsd hC hbd hlam hMlam).2).1]
  · filter_upwards [hM] with lam hMlam; exact deriv_genSensitivity_nonpos A hMlam

/-- Unique adaptive tuning root `s'(λ) = -δ` in `(λ₁, +∞)`. -/
theorem existsUnique_tuning_param_of_genGram_gt {D d : ℕ}
    (A : Matrix (Fin D) (FeatureIdx d) ℝ) {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hpsd : G₀.PosSemidef)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : FeatureIdx d → ℝ, vecL2NormSq (A *ᵥ w) ≤ C * (w ⬝ᵥ (G₀ *ᵥ w)))
    {lam₁ : ℝ} (hM : ∀ lam ≥ lam₁, (genGram G₀ lam).PosDef)
    (hs : 0 < genSensitivity A G₀ lam₁)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo 0 (-deriv (genSensitivity A G₀) lam₁)) :
    ∃! lam ∈ Set.Ioi lam₁, deriv (genSensitivity A G₀) lam = -delta := by
  have htend := tendsto_deriv_genSensitivity_atTop A hpsd hbound
    (by filter_upwards [eventually_ge_atTop lam₁] with lam hlam; exact hM lam hlam)
  obtain ⟨lam₂, hlam₂⟩ := ((htend.eventually (Ioi_mem_nhds
    (show -delta < 0 by linarith [hdelta.1]))).and (eventually_gt_atTop lam₁)).exists
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hlam₂.2.le
    (fun lam hlam ↦ (hasDerivAt_deriv_genSensitivity A (hM lam hlam.1)).continuousAt
      |>.continuousWithinAt) ⟨by linarith [hdelta.2], le_of_lt hlam₂.1⟩
  have hmono := strictMonoOn_deriv_genSensitivity_Ici A (hM lam₁ le_rfl) hs
  exact ⟨lam, ⟨lt_of_le_of_ne hlam_mem.1 (fun h ↦ by subst h; linarith [hdelta.2]), hlam_eq⟩,
    fun lam' ⟨hlam'_gt, hlam'_eq⟩ ↦
      hmono.injOn (le_of_lt hlam'_gt) hlam_mem.1 (hlam'_eq.trans hlam_eq.symm)⟩

/-- Unique adaptive tuning root `s'(λ) = -δ` in `(λ_lo, +∞)` given a reference point `λ₁ > λ_lo`. -/
theorem existsUnique_tuning_param_of_genGram {D d : ℕ}
    (A : Matrix (Fin D) (FeatureIdx d) ℝ) {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hpsd : G₀.PosSemidef)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : FeatureIdx d → ℝ, vecL2NormSq (A *ᵥ w) ≤ C * (w ⬝ᵥ (G₀ *ᵥ w)))
    {lam_lo lam₁ : ℝ} (hM : ∀ lam > lam_lo, (genGram G₀ lam).PosDef)
    (hlam₁ : lam_lo < lam₁) (hs : 0 < genSensitivity A G₀ lam₁)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo 0 (-deriv (genSensitivity A G₀) lam₁)) :
    ∃! lam ∈ Set.Ioi lam_lo, deriv (genSensitivity A G₀) lam = -delta := by
  obtain ⟨lam, ⟨hlam_gt, hlam_eq⟩, _⟩ := existsUnique_tuning_param_of_genGram_gt A hpsd hbound
    (fun lam hlam ↦ hM lam (lt_of_lt_of_le hlam₁ hlam)) hs hdelta
  have hmono := strictMonoOn_deriv_genSensitivity_Ioi A hM ⟨lam₁, hlam₁, hs⟩
  exact ⟨lam, ⟨lt_trans hlam₁ hlam_gt, hlam_eq⟩, fun lam' ⟨hlam'_gt, hlam'_eq⟩ ↦
    hmono.injOn hlam'_gt (lt_trans hlam₁ hlam_gt) (hlam'_eq.trans hlam_eq.symm)⟩

/-- Unique adaptive tuning root `s'(λ) = -δ` in `(λ_lo, +∞)` when `(genGram G₀ λ_lo).PosDef`. -/
theorem existsUnique_tuning_param_of_genGram_posDef {D d : ℕ}
    (A : Matrix (Fin D) (FeatureIdx d) ℝ) {G₀ : Matrix (FeatureIdx d) (FeatureIdx d) ℝ}
    (hpsd : G₀.PosSemidef)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : FeatureIdx d → ℝ, vecL2NormSq (A *ᵥ w) ≤ C * (w ⬝ᵥ (G₀ *ᵥ w)))
    {lam_lo : ℝ} (hM₀ : (genGram G₀ lam_lo).PosDef) (hs : 0 < genSensitivity A G₀ lam_lo)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo 0 (-deriv (genSensitivity A G₀) lam_lo)) :
    ∃! lam ∈ Set.Ioi lam_lo, deriv (genSensitivity A G₀) lam = -delta :=
  existsUnique_tuning_param_of_genGram_gt A hpsd hbound
    (fun _ hlam ↦ genGram_posDef_of_posDef_of_le hM₀ hlam) hs hdelta

/-! ### 2. Specialization to RQMF (`proposition_3`, and `λ = 0` Root Corollary) -/

private lemma rqmf_genGram_posSemidef {d m : ℕ} (Φ : Matrix (Fin d) (Fin m) ℝ) :
    (liftT Φ * (liftT Φ)ᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (liftT Φ)

private lemma rqmf_sensitivity_eq {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) :
    sensitivity X Φ = genSensitivity (X * (liftT Φ)ᵀ) (liftT Φ * (liftT Φ)ᵀ) :=
  funext fun lam ↦ sensitivity_eq_genSensitivity X Φ lam

/-- Sharp positive-definite locus version of **Proposition 3**: whenever
`M(Φ, λ) = T(Φ) T(Φ)ᵀ + λ J Jᵀ` is positive definite (covering both `λ > 0` for feasible `Φ`
with `m > 0` and `λ = 0` when `T(Φ) T(Φ)ᵀ ≻ 0`), `s'(λ) ≤ 0` and `s''(λ) ≥ 0`, and strictly
`s'(λ) < 0` and `s''(λ) > 0` whenever `s(λ) > 0`. -/
theorem proposition_3_of_posDef {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} {lam : ℝ} (hM : (rqmfGram Φ lam).PosDef) :
    deriv (sensitivity X Φ) lam ≤ 0 ∧ 0 ≤ deriv (deriv (sensitivity X Φ)) lam ∧
    (0 < sensitivity X Φ lam →
      deriv (sensitivity X Φ) lam < 0 ∧ 0 < deriv (deriv (sensitivity X Φ)) lam) := by
  have hM' : (genGram (liftT Φ * (liftT Φ)ᵀ) lam).PosDef := by
    rwa [← rqmfGram_eq_genGram]
  rw [rqmf_sensitivity_eq]
  exact ⟨deriv_genSensitivity_nonpos _ hM', deriv_deriv_genSensitivity_nonneg _ hM', fun hs ↦
    ⟨deriv_genSensitivity_neg_of_pos _ hM' hs, deriv_deriv_genSensitivity_pos_of_pos _ hM' hs⟩⟩

/-- **Proposition 3**: for fixed feasible `Φ`, `0 < m`, and `λ > 0`, the
sensitivity function `s(λ) = ‖R̃(λ) J‖_F^2` satisfies `s'(λ) ≤ 0` and `s''(λ) ≥ 0`, and
strictly `s'(λ) < 0` and `s''(λ) > 0` whenever `s(λ) > 0`. -/
theorem proposition_3 {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) :
    deriv (sensitivity X Φ) lam ≤ 0 ∧ 0 ≤ deriv (deriv (sensitivity X Φ)) lam ∧
    (0 < sensitivity X Φ lam →
      deriv (sensitivity X Φ) lam < 0 ∧ 0 < deriv (deriv (sensitivity X Φ)) lam) :=
  proposition_3_of_posDef X (rqmfGram_posDef hΦ hm hlam)

/-- Dimension-positive variant of Proposition 3, replacing `0 < m` with
`0 < d`. -/
theorem proposition_3_of_pos_dim {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ) (hd : 0 < d)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (sensitivity X Φ) lam ≤ 0 ∧ 0 ≤ deriv (deriv (sensitivity X Φ)) lam ∧
    (0 < sensitivity X Φ lam →
      deriv (sensitivity X Φ) lam < 0 ∧ 0 < deriv (deriv (sensitivity X Φ)) lam) :=
  proposition_3 X hΦ (pos_of_isFeasiblePhi_of_pos hd hΦ) hlam

/-- Nonnegative-`λ` specialization of Proposition 3 covering `λ = 0` and all
`λ ≥ 0` whenever the unregularized Gram matrix `T(Φ) T(Φ)ᵀ` is positive definite. -/
theorem proposition_3_of_zero_posDef {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hM0 : (rqmfGram Φ 0).PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    deriv (sensitivity X Φ) lam ≤ 0 ∧ 0 ≤ deriv (deriv (sensitivity X Φ)) lam ∧
    (0 < sensitivity X Φ lam →
      deriv (sensitivity X Φ) lam < 0 ∧ 0 < deriv (deriv (sensitivity X Φ)) lam) :=
  proposition_3_of_posDef X (by
    rw [rqmfGram_eq_genGram]
    exact genGram_posDef_of_posDef_of_le (by rwa [← rqmfGram_eq_genGram]) hlam)

/-- Strict monotonicity of `s'` on `(0, +∞)` when `0 < s(λ₀)` at some `λ₀ > 0`. -/
theorem strictMonoOn_deriv_sensitivity {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hs : 0 < sensitivity X Φ lam₀) :
    StrictMonoOn (deriv (sensitivity X Φ)) (Set.Ioi 0) := by
  rw [rqmf_sensitivity_eq] at hs ⊢
  exact strictMonoOn_deriv_genSensitivity_Ioi _
    (fun lam hlam ↦ by rw [← rqmfGram_eq_genGram]; exact rqmfGram_posDef hΦ hm hlam)
    ⟨lam₀, hlam₀, hs⟩

/-- Asymptotic decay `s'(λ) → 0` as `λ → +∞` for feasible `Φ` with `0 < m`. -/
theorem tendsto_deriv_sensitivity_atTop {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m) :
    Tendsto (deriv (sensitivity X Φ)) atTop (𝓝 0) := by
  rw [rqmf_sensitivity_eq]
  exact tendsto_deriv_genSensitivity_atTop _ (rqmf_genGram_posSemidef Φ)
    (exists_bound_vecL2NormSq_mul_transpose X (liftT Φ)) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [← rqmfGram_eq_genGram]; exact rqmfGram_posDef hΦ hm hlam)

/-- Existence and uniqueness of the adaptive tuning parameter `λ = s'^{-1}(-δ) > 0` given a
positive sensitivity witness at `λ₀ > 0`. -/
theorem existsUnique_tuning_param_of_pos {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hs : 0 < sensitivity X Φ lam₀)
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo 0 (-deriv (sensitivity X Φ) lam₀)) :
    ∃! lam ∈ Set.Ioi 0, deriv (sensitivity X Φ) lam = -delta := by
  rw [rqmf_sensitivity_eq] at hs hdelta ⊢
  exact existsUnique_tuning_param_of_genGram _ (rqmf_genGram_posSemidef Φ)
    (exists_bound_vecL2NormSq_mul_transpose X (liftT Φ))
    (fun lam hlam ↦ by rw [← rqmfGram_eq_genGram]; exact rqmfGram_posDef hΦ hm hlam)
    hlam₀ hs hdelta

/-- Existence and uniqueness of `λ = s'^{-1}(-δ) > 0` for every `δ ∈ (0, -s'(0))` when the
unregularized Gram matrix `M(Φ, 0) = T(Φ) T(Φ)ᵀ` is positive definite and `s(0) > 0`. -/
theorem existsUnique_tuning_param_of_zero_posDef {D d m : ℕ} (X : Matrix (Fin D) (Fin m) ℝ)
    {Φ : Matrix (Fin d) (Fin m) ℝ} (hΦ : IsFeasiblePhi Φ) (hm : 0 < m)
    (hM0 : (rqmfGram Φ 0).PosDef) (hs : 0 < sensitivity X Φ 0) :
    deriv (sensitivity X Φ) 0 < 0 ∧
    ∀ delta ∈ Set.Ioo 0 (-deriv (sensitivity X Φ) 0),
      ∃! lam ∈ Set.Ioi 0, deriv (sensitivity X Φ) lam = -delta := by
  have hs' : 0 < genSensitivity (X * (liftT Φ)ᵀ) (liftT Φ * (liftT Φ)ᵀ) 0 := by
    rwa [← sensitivity_eq_genSensitivity]
  refine ⟨?_, fun delta hdelta ↦ ?_⟩
  · rw [rqmf_sensitivity_eq]
    exact deriv_genSensitivity_neg_of_pos _ (by rwa [← rqmfGram_eq_genGram]) hs'
  · rw [rqmf_sensitivity_eq] at hdelta ⊢
    refine existsUnique_tuning_param_of_genGram_gt _ (rqmf_genGram_posSemidef Φ)
      (exists_bound_vecL2NormSq_mul_transpose X (liftT Φ)) (fun lam hlam ↦ ?_) hs' hdelta
    rw [← rqmfGram_eq_genGram]
    exact (eq_or_lt_of_le hlam).elim (fun h ↦ h ▸ hM0) (rqmfGram_posDef hΦ hm)

/-- Explicit concrete non-vacuity witness (`D = 2, d = 1, m = 4`) satisfying `IsFeasiblePhi Φ₀`,
`(rqmfGram Φ₀ 0).PosDef`, `0 < sensitivity X Φ₀ 0`, `deriv (sensitivity X Φ₀) 0 < 0`, and
unique root existence for `δ = (-s'(0)) / 2`. -/
theorem tuning_nonvacuity_witness :
    let Φ₀ : Matrix (Fin 1) (Fin 4) ℝ :=
      Matrix.of ![![1 / 10, -(1 / 10), 7 / 10, -(7 / 10)]]
    let R₀ : Matrix (Fin 2) (FeatureIdx 1) ℝ :=
      packR 0 (Matrix.of ![![1], ![0]]) (Matrix.of fun k _ ↦ if k = 0 then 0 else 1)
    let X : Matrix (Fin 2) (Fin 4) ℝ := R₀ * liftT Φ₀
    let delta : ℝ := (-deriv (sensitivity X Φ₀) 0) / 2
    IsFeasiblePhi Φ₀ ∧ (rqmfGram Φ₀ 0).PosDef ∧ 0 < sensitivity X Φ₀ 0 ∧
    deriv (sensitivity X Φ₀) 0 < 0 ∧ delta ∈ Set.Ioo 0 (-deriv (sensitivity X Φ₀) 0) ∧
    ∃! lam ∈ Set.Ioi 0, deriv (sensitivity X Φ₀) lam = -delta := by
  intro Φ₀ R₀ X delta
  have hfeas : IsFeasiblePhi Φ₀ := by
    rw [isFeasiblePhi_iff]; refine ⟨?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_four]; simp [Φ₀, Matrix.transpose_apply]; norm_num
    · ext i; fin_cases i; simp [Φ₀, mulVec, dotProduct, Fin.sum_univ_four]
  have hM0 : (rqmfGram Φ₀ 0).PosDef := by
    rw [rqmfGram_def, zero_smul, add_zero]
    refine (rqmf_genGram_posSemidef Φ₀).posDef_iff_mulVec_injective.mpr fun u v huv ↦ ?_
    let w : FeatureIdx 1 → ℝ := u - v
    have hw0 : (liftT Φ₀)ᵀ *ᵥ w = 0 := by
      have hq := congrArg (dotProduct w) (by rw [mulVec_sub, huv, sub_self] :
        (liftT Φ₀ * (liftT Φ₀)ᵀ) *ᵥ w = 0)
      rw [dotProduct_zero, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at hq
      exact (vecL2NormSq_eq_zero_iff _).mp (by rwa [vecL2NormSq_eq_dotProduct])
    let q0 : QuadIdx 1 := ⟨(0, 0), le_rfl⟩
    have hq_uniq : ∀ q : QuadIdx 1, q = q0 := fun ⟨⟨a, b⟩, _⟩ ↦
      Subtype.ext (Prod.ext (Fin.eq_zero a) (Fin.eq_zero b))
    have hc : ∀ c : Fin 4, w (Sum.inl 0) + Φ₀ 0 c * w (Sum.inr (Sum.inl 0)) +
        (Φ₀ 0 c * Φ₀ 0 c) * w (Sum.inr (Sum.inr q0)) = 0 := fun c ↦ by
      have h := congrFun hw0 c
      simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        liftT_inl, one_mul, liftT_inr_inl, liftT_inr_inr, Pi.zero_apply] at h
      rw [show (∑ q : QuadIdx 1, Psi Φ₀ q c * w (Sum.inr (Sum.inr q))) =
          (Φ₀ 0 c * Φ₀ 0 c) * w (Sum.inr (Sum.inr q0)) by
        rw [Finset.sum_eq_single q0 (fun q _ hq ↦ absurd (hq_uniq q) hq)
          (fun hm ↦ absurd (Finset.mem_univ q0) hm)]; simp [q0, Psi_apply]] at h
      linarith
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
    rw [show Φ₀ 0 0 = 1 / 10 from rfl] at hc0; rw [show Φ₀ 0 1 = -(1 / 10) from rfl] at hc1
    rw [show Φ₀ 0 2 = 7 / 10 from rfl] at hc2
    ext idx; apply sub_eq_zero.mp
    rcases idx with i | i | q
    · rw [Fin.eq_zero i]; change w (Sum.inl 0) = 0; linarith
    · rw [Fin.eq_zero i]; change w (Sum.inr (Sum.inl 0)) = 0; linarith
    · rw [hq_uniq q]; change w (Sum.inr (Sum.inr q0)) = 0; linarith
  have hs0 : 0 < sensitivity X Φ₀ 0 := by
    have hbest : rqmfBestR X 0 Φ₀ = R₀ := by
      rw [rqmfBestR_eq_mul_rqmfGram_inv, show X * (liftT Φ₀)ᵀ * (rqmfGram Φ₀ 0)⁻¹ =
          R₀ * (rqmfGram Φ₀ 0 * (rqmfGram Φ₀ 0)⁻¹) by simp [X, Matrix.mul_assoc, rqmfGram_def],
        mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM0.isUnit), Matrix.mul_one]
    rw [sensitivity_def, hbest, mul_regJ_eq_unpackQ, frobNormSq_pos_iff]
    intro h0; have h1 := congrFun (congrFun h0 1) ⟨(0, 0), le_rfl⟩
    dsimp only [R₀] at h1; rw [unpackQ_packR] at h1; simp at h1
  obtain ⟨hderiv0, huniq⟩ := existsUnique_tuning_param_of_zero_posDef X hfeas (by decide) hM0 hs0
  have hdelta_mem : delta ∈ Set.Ioo 0 (-deriv (sensitivity X Φ₀) 0) :=
    ⟨by dsimp only [delta]; linarith, by dsimp only [delta]; linarith⟩
  exact ⟨hfeas, hM0, hs0, hderiv0, hdelta_mem, huniq delta hdelta_mem⟩

/-- Counterexample showing Proposition 3 requires regularity (`PosDef` /
`IsUnit` of `T(Φ) T(Φ)ᵀ`) at `λ = 0` (`D = 1, d = 2, m = 4`, `IsFeasiblePhi Φ`): `rqmfGram Φ 0` is
singular (`¬ IsUnit`, `¬ PosDef`), so the matrix inverse `(T(Φ) T(Φ)ᵀ)⁻¹` in `\eqref{equ:41}`
does not exist at `λ = 0`, even though `sensitivity X Φ lam = (1 / (1 / 4 + lam)) ^ 2 > 0` for
all `lam > 0`. -/
theorem erratum_prop2_singular_zero_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 4) ℝ) (Φ : Matrix (Fin 2) (Fin 4) ℝ),
      IsFeasiblePhi Φ ∧ ¬ IsUnit (rqmfGram Φ 0) ∧ ¬ (rqmfGram Φ 0).PosDef ∧
      ∀ lam : ℝ, 0 < lam →
        sensitivity X Φ lam = (1 / (1 / 4 + lam)) ^ 2 ∧ 0 < sensitivity X Φ lam := by
  let X₀ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, -1, -1, 1]]
  let Φ₀ : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of ![![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)], ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]]
  let q00 : QuadIdx 2 := ⟨(0, 0), le_rfl⟩
  let q01 : QuadIdx 2 := ⟨(0, 1), by decide⟩
  let q11 : QuadIdx 2 := ⟨(1, 1), le_rfl⟩
  have huniv_q : (Finset.univ : Finset (QuadIdx 2)) = {q00, q01, q11} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b
    · simp [q00]
    · simp [q01]
    · exact absurd hab (by decide)
    · simp [q11]
  have hsum_q : ∀ f : QuadIdx 2 → ℝ, (∑ q : QuadIdx 2, f q) = f q00 + f q01 + f q11 := fun f ↦ by
    rw [huniv_q, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  have hfeas : IsFeasiblePhi Φ₀ := by
    rw [isFeasiblePhi_iff]; refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · ext i; fin_cases i <;> simp [Φ₀, mulVec, dotProduct, Fin.sum_univ_four]
  let v : FeatureIdx 2 → ℝ := fun idx ↦ match idx with
    | Sum.inl _ => -(1 / 4)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr q) => if q = q00 then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 (Sum.inr (Sum.inr q00))
    simp [v] at hv
  have hsum_feat : ∀ f : FeatureIdx 2 → ℝ, (∑ idx : FeatureIdx 2, f idx) =
      f (Sum.inl 0) + f (Sum.inr (Sum.inl 0)) + f (Sum.inr (Sum.inl 1)) +
        f (Sum.inr (Sum.inr q00)) + f (Sum.inr (Sum.inr q01)) + f (Sum.inr (Sum.inr q11)) := by
    intro f
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two, hsum_q]
    ring
  have hTv : (liftT Φ₀)ᵀ *ᵥ v = 0 := by
    ext col; fin_cases col <;>
      simp [mulVec, dotProduct, hsum_feat, Φ₀, v, q00, q01, q11,
        show q01 ≠ q00 by decide, show q11 ≠ q00 by decide] <;> norm_num
  have hMv0 : rqmfGram Φ₀ 0 *ᵥ v = 0 := by
    rw [rqmfGram_def, zero_smul, add_zero, ← mulVec_mulVec, hTv, mulVec_zero]
  have hnot_unit : ¬ IsUnit (rqmfGram Φ₀ 0) := fun hu ↦ hv_ne (by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    calc v = 1 *ᵥ v := (one_mulVec v).symm
      _ = ((rqmfGram Φ₀ 0)⁻¹ * rqmfGram Φ₀ 0) *ᵥ v := by rw [nonsing_inv_mul _ hdet]
      _ = (rqmfGram Φ₀ 0)⁻¹ *ᵥ (rqmfGram Φ₀ 0 *ᵥ v) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMv0, mulVec_zero])
  have hnot_pd : ¬ (rqmfGram Φ₀ 0).PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    rw [star_trivial, hMv0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hXrow : ∀ idx : FeatureIdx 2, (X₀ * (liftT Φ₀)ᵀ) 0 idx =
      if idx = Sum.inr (Sum.inr q01) then 1 else 0 := fun idx ↦ by
    rcases idx with i | i | q
    · rw [Fin.eq_zero i]; simp [X₀, Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases i <;> simp [X₀, Φ₀, Matrix.mul_apply, Fin.sum_univ_four]
    · have hq : q = q00 ∨ q = q01 ∨ q = q11 := by
        have hm : q ∈ ({q00, q01, q11} : Finset (QuadIdx 2)) := huniv_q ▸ Finset.mem_univ q
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hq with rfl | rfl | rfl <;>
        simp [X₀, Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q00, q01, q11,
          show q00 ≠ q01 by decide, show q11 ≠ q01 by decide]; norm_num
  have hGcol : ∀ (lam : ℝ) (idx : FeatureIdx 2),
      rqmfGram Φ₀ lam idx (Sum.inr (Sum.inr q01)) =
        if idx = Sum.inr (Sum.inr q01) then 1 / 4 + lam else 0 := fun lam idx ↦ by
    have hJ : (regJ 2 * (regJ 2)ᵀ) idx (Sum.inr (Sum.inr q01)) =
        if idx = Sum.inr (Sum.inr q01) then 1 else 0 := by
      rcases idx with i | i | q
      · simp [Matrix.mul_apply]
      · simp [Matrix.mul_apply]
      · rw [Matrix.mul_apply, hsum_q]; by_cases h : q = q01
        · subst h; simp [q00, q01, q11, show q01 ≠ q00 by decide, show q01 ≠ q11 by decide]
        · have hne : (Sum.inr (Sum.inr q) : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by
            intro heq; exact h (Sum.inr.inj (Sum.inr.inj heq))
          have hq : q = q00 ∨ q = q11 := by
            have hm : q ∈ ({q00, q01, q11} : Finset (QuadIdx 2)) := huniv_q ▸ Finset.mem_univ q
            simpa [Finset.mem_insert, Finset.mem_singleton, h] using hm
          rcases hq with rfl | rfl <;> simp [hne, q00, q01, q11]
    rw [rqmfGram_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ]
    rcases idx with i | i | q
    · rw [Fin.eq_zero i]; simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q01]
    · fin_cases i <;> simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q01]
    · have hq : q = q00 ∨ q = q01 ∨ q = q11 := by
        have hm : q ∈ ({q00, q01, q11} : Finset (QuadIdx 2)) := huniv_q ▸ Finset.mem_univ q
        simpa [Finset.mem_insert, Finset.mem_singleton] using hm
      rcases hq with rfl | rfl | rfl
      · simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q00, q01, show q00 ≠ q01 by decide]
      · simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q01]; ring
      · simp [Φ₀, Matrix.mul_apply, Fin.sum_univ_four, q01, q11, show q11 ≠ q01 by decide]
  have hs_pos : ∀ lam : ℝ, 0 < lam → sensitivity X₀ Φ₀ lam = (1 / (1 / 4 + lam)) ^ 2 := by
    intro lam hlam
    have hM : (rqmfGram Φ₀ lam).PosDef := rqmfGram_posDef hfeas (by decide) hlam
    have hunit : IsUnit (rqmfGram Φ₀ lam).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    let u : FeatureIdx 2 → ℝ :=
      fun idx ↦ if idx = Sum.inr (Sum.inr q01) then 1 / (1 / 4 + lam) else 0
    have hGu : rqmfGram Φ₀ lam *ᵥ u = (X₀ * (liftT Φ₀)ᵀ) 0 := by
      ext idx
      rw [mulVec, dotProduct, hsum_feat]
      have h00 : (Sum.inr (Sum.inr q00) : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by decide
      have h11 : (Sum.inr (Sum.inr q11) : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by decide
      have hL0 : (Sum.inl 0 : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by decide
      have hR0 : (Sum.inr (Sum.inl 0) : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by decide
      have hR1 : (Sum.inr (Sum.inl 1) : FeatureIdx 2) ≠ Sum.inr (Sum.inr q01) := by decide
      simp only [u, hGcol, hXrow, h00, h11, hL0, hR0, hR1, ite_false, mul_zero, zero_add,
        ite_true, add_zero]
      split_ifs <;> field_simp [show (1 / 4 + lam : ℝ) ≠ 0 by linarith]; ring
    have hrowR : ∀ idx : FeatureIdx 2, rqmfBestR X₀ lam Φ₀ 0 idx = u idx := fun idx ↦ by
      have hsym_inv : ((rqmfGram Φ₀ lam)⁻¹)ᵀ = (rqmfGram Φ₀ lam)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, (isSymm_rqmfGram Φ₀ lam).eq]
      have hmv : rqmfBestR X₀ lam Φ₀ 0 idx =
          ((rqmfGram Φ₀ lam)⁻¹ *ᵥ (X₀ * (liftT Φ₀)ᵀ) 0) idx := by
        rw [rqmfBestR_eq_mul_rqmfGram_inv, Matrix.mul_apply, mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← congrFun (congrFun hsym_inv j) idx, Matrix.transpose_apply, mul_comm]
      rw [hmv, ← hGu, Matrix.mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
    rw [sensitivity_def, mul_regJ_eq_unpackQ, frobNormSq_def, Fin.sum_univ_one, hsum_q]
    simp [unpackQ_apply, hrowR, u, q00, q01, q11, show q00 ≠ q01 by decide,
      show q11 ≠ q01 by decide]
  exact ⟨X₀, Φ₀, hfeas, hnot_unit, hnot_pd, fun lam hlam ↦
    ⟨hs_pos lam hlam, by rw [hs_pos lam hlam]; positivity⟩⟩

end Papers.arxiv_2301_12965
