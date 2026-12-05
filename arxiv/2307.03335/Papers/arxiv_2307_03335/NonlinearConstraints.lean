module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Nozawa, Pierre-Louis Poirion, Akiko
   Takeda, "Randomized subspace gradient method for constrained optimization", arXiv:2307.03335,
   https://arxiv.org/abs/2307.03335, DOI: https://doi.org/10.1287/moor.2024.0664. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03335.LinearConstraints
public import Papers.arxiv_2307_03335.NonlinearAlgebra

/-!
# Nonlinear-Constraint Single-Step Descent and Feasibility Analysis for RSG-NC

Deterministic single-step objective-decrease and nonlinear-constraint feasibility bounds, together
with probabilistic Propositions 6–9 of Section 4.2–4.3 of Nozawa, Poirion, and Takeda
(`arXiv:2307.03335`) for the randomized subspace gradient algorithm RSG-NC.

## Main declarations

* `Papers.arxiv_2307_03335.dec_obj_nc1_of_good`,
  `Papers.arxiv_2307_03335.norm_sq_sketch_dirNC2_le`,
  `Papers.arxiv_2307_03335.dec_obj_nc2_of_good`,
  `Papers.arxiv_2307_03335.feasibility_nc1_of_good`,
  `Papers.arxiv_2307_03335.feasibility_nc2_of_good`.
* `Papers.arxiv_2307_03335.prop_dec_obj_nc1`,
  `Papers.arxiv_2307_03335.prop_dec_obj_nc2_of_minEigenvalue_ge`,
  `Papers.arxiv_2307_03335.prop_dec_obj_nc2`,
  `Papers.arxiv_2307_03335.prop_feasibility_nc1`,
  `Papers.arxiv_2307_03335.prop_feasibility_nc2`.

## Source correspondence

Read against `main.tex` (`arXiv:2307.03335`), Section 4.2–4.3:
* Proposition 6: `dec_obj_nc1_of_good`, `prop_dec_obj_nc1`.
* Proposition 7 and Eq.:
  `norm_sq_sketch_dirNC2_le`, `dec_obj_nc2_of_good`, `prop_dec_obj_nc2_of_minEigenvalue_ge`,
  `prop_dec_obj_nc2`.
* Proposition 8 and Eqs.,,: `feasibility_nc1_of_good`, `prop_feasibility_nc1`.
* Proposition 9 and Eqs.,:
  `feasibility_nc2_of_good`, `prop_feasibility_nc2`.

## Formalization Notes

In `arXiv:2307.03335`, Propositions 6–9 invoke fixed-vector Lemma 1 on
`P_k`-dependent vectors (`R_k M_kᵀ ∇f(x)`, `M_kᵀ G_k y_k`, and minimum eigenvectors of
`G_kᵀ M_k M_kᵀ G_k`). Here `prop_dec_obj_nc1`, `prop_dec_obj_nc2_of_minEigenvalue_ge`,
`prop_dec_obj_nc2`, `prop_feasibility_nc1`, and `prop_feasibility_nc2` establish the sharp bounds
using Gaussian subspace embeddings (`9 ^ d`, `9 ^ |A(x)|`, rate `johnsonConst / 4`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2307_03335

/-! ### 1. Deterministic Single-Step Objective-Decrease and Feasibility Bounds -/

section DeterministicSingleStep

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε₀ : ℝ}
  {x : EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin d) (Fin n) ℝ}

private lemma toLp_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]; simp only [dotProduct, sq]

private lemma lipschitz_step_le {L α : ℝ} {gi : EuclideanSpace ℝ (Fin n) → ℝ}
    (hgi : TauCeti.HasLipschitzGrad L gi (gradient gi)) (v : EuclideanSpace ℝ (Fin n)) :
    gi (x + α • v) ≤ gi x + α * ⟪gradient gi x, v⟫_ℝ + L / 2 * α ^ 2 * ‖v‖ ^ 2 := by
  have h := hgi.apply_le_add_inner_add_div_norm_sq x (x + α • v)
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith

private lemma lipschitz_step_norm_le {Lg α : ℝ} {gi : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα0 : 0 ≤ α) (hgi : TauCeti.HasLipschitzGrad Lg gi (gradient gi))
    (v : EuclideanSpace ℝ (Fin n)) :
    gi (x + α • v) ≤ gi x + ‖gradient gi x‖ * (α * ‖v‖) + (Lg / 2) * (α * ‖v‖) ^ 2 := by
  have h := lipschitz_step_le (x := x) (α := α) hgi v
  have hcs := mul_le_mul_of_nonneg_left (real_inner_le_norm (gradient gi x) v) hα0
  nlinarith

private lemma norm_sq_sketchMatrix_mulVec (P : Matrix (Fin d) (Fin n) ℝ) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ u)‖ ^ 2 =
      (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 := by
  rw [sketchMatrix_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    one_div, inv_pow, ← one_div]

private lemma norm_sq_sketchMatrix_transpose_mulVec (P : Matrix (Fin d) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ v)‖ ^ 2 =
      (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ v)‖ ^ 2 := by
  rw [sketchMatrix_transpose_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, one_div, inv_pow, ← one_div]

private lemma norm_sq_sketchMatrix_le_of_row (hn : 0 < n) {ε : ℝ} {u : Fin d → ℝ}
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ u)‖ ^ 2 ≤ ((1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 u‖ ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [norm_sq_sketchMatrix_mulVec]
  exact (mul_le_mul_of_nonneg_left hrow (by positivity)).trans_eq (by field_simp [hn_real.ne'])

private lemma norm_sq_sketchMatrix_transpose_le_of_jl {ε : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (hjl : ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖v‖ ^ 2) :
    ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ v.ofLp)‖ ^ 2 ≤
      ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_sketchMatrix_transpose_mulVec]
  exact (mul_le_mul_of_nonneg_left hjl (by positivity)).trans_eq (by ring)

private lemma norm_sq_sketch_dirNC1_le_projZ (hn : 0 < n) {ε : ℝ} (h1pe : 0 ≤ 1 + ε)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (2 * (1 + ε) / (n : ℝ)) *
        ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnorm_d1 : ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2 =
      ‖WithLp.toLp 2 (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
    rw [dirNC1_eq_neg_projR, WithLp.toLp_neg, norm_neg]
  have hr_le := (lemma_relationship_Z_R (f := f) hG).2.2.2.2.1
  calc ‖WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2
      ≤ ((1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2 :=
        norm_sq_sketchMatrix_le_of_row hn hrow
    _ ≤ ((1 + ε) / (n : ℝ)) *
          (2 * ‖WithLp.toLp 2
            (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2) := by
        rw [hnorm_d1]
        exact mul_le_mul_of_nonneg_left hr_le (div_nonneg h1pe hn_real.le)
    _ = (2 * (1 + ε) / (n : ℝ)) *
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
        ring

/-- Deterministic single-step objective decrease for the first RSG-NC direction `dirNC1`
(Proposition 6 core). -/
theorem dec_obj_nc1_of_good (hn : 0 < n) {L ε α : ℝ} (hα0 : 0 ≤ α)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2) :
    f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)) ≤
      f x - ((2 / 3 : ℝ) * α - α ^ 2 * L * (1 + ε) / (n : ℝ)) *
        ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨_, hbr_low, _, hz_le_r, _, hinner⟩ := lemma_relationship_Z_R (f := f) hG
  by_cases hd1 : dirNC1 f g ε₀ x P = 0
  · have hr0 : ‖WithLp.toLp 2
        (projR f g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 = 0 := by
      have h0 : ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2 = 0 := by simp [hd1]
      rwa [dirNC1_eq_neg_projR, WithLp.toLp_neg, norm_neg] at h0
    have hz0 : ‖WithLp.toLp 2
        (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 = 0 :=
      le_antisymm (hz_le_r.trans_eq hr0) (sq_nonneg _)
    rw [hd1, Matrix.mulVec_zero, WithLp.toLp_zero, smul_zero, add_zero, hz0, mul_zero, sub_zero]
  · have hd1_pos : 0 < ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hd1 (congrArg WithLp.ofLp h0))
    have h1pe : 0 ≤ 1 + ε := by
      by_contra hneg; push Not at hneg
      linarith [sq_nonneg ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC1 f g ε₀ x P)‖,
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hn_real) hd1_pos]
    have hdesc := lipschitz_step_le (x := x) (α := α) hf
      (WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P))
    have hlin : α * ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)⟫_ℝ ≤
        -((2 / 3 : ℝ) * α) *
          ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 := by
      rw [hinner]; nlinarith
    have hquad := (mul_le_mul_of_nonneg_left (norm_sq_sketch_dirNC1_le_projZ hn h1pe hG hrow)
      (mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (sq_nonneg α))).trans_eq
      (show L / 2 * α ^ 2 * ((2 * (1 + ε) / (n : ℝ)) *
            ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2) =
          (α ^ 2 * L * (1 + ε) / (n : ℝ)) *
            ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 by
        ring)
    linarith

/-- Squared Euclidean norm upper bound for `sketchMatrix P *ᵥ dirNC2`
(Eq. `\label{eq:norm of MMGy}`), reused in both Proposition 7 and Proposition 9. -/
theorem norm_sq_sketch_dirNC2_le (hd : 0 < d) (hn : 0 < n) {ε ε₂ lamStar : ℝ}
    (hε1 : ε < 1) (hlam_pos : 0 < lamStar)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 ≤
      (ε₂ ^ 2 * (d : ℝ) * (1 + ε)) / ((n : ℝ) * (1 - ε) * lamStar) *
        ‖WithLp.toLp 2 (barDir ε₂ (lagrangeMultiplier f g ε₀ x P))‖ ^ 2 := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  set bd := barDir ε₂ (lagrangeMultiplier f g ε₀ x P)
  by_cases hε₂0 : ε₂ = 0
  · have hd2_zero : dirNC2 f g ε₀ ε₂ x P = 0 := by
      rw [dirNC2_def, yParam_def, hε₂0, zero_mul, zero_div, zero_smul, Matrix.mulVec_zero, neg_zero]
    rw [hd2_zero, hε₂0]; simp
  · by_cases hbd : bd = 0
    · have hd2_zero : dirNC2 f g ε₀ ε₂ x P = 0 := by
        rw [dirNC2_def, yParam_def, show barDir ε₂ (lagrangeMultiplier f g ε₀ x P) = 0 from hbd,
          Matrix.mulVec_zero, smul_zero, Matrix.mulVec_zero, neg_zero]
      simp [hbd, hd2_zero]
    · have hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x} := by
        by_contra hempty
        have : IsEmpty {i : Fin m // i ∈ activeSet g ε₀ x} := not_nonempty_iff.mp hempty
        exact hbd (Subsingleton.elim _ _)
      have hq_pos : 0 < bd ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ bd) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hG.inv).2 hbd
      have hd2_pos : 0 < ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 := by
        rw [norm_sq_dirNC2_eq hG]
        have hscale_ne : ε₂ * (d : ℝ) / (n : ℝ) ≠ 0 :=
          div_ne_zero (mul_ne_zero hε₂0 hd_real.ne') hn_real.ne'
        exact mul_pos (sq_pos_of_ne_zero hscale_ne) hq_pos
      have h1pe : 0 ≤ 1 + ε := by
        by_contra hneg; push Not at hneg
        linarith [sq_nonneg ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC2 f g ε₀ ε₂ x P)‖,
          mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hn_real) hd2_pos]
      have hinv_le := inv_anti₀
        (by positivity : 0 < ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar) hmin
      have hquad := (hG.inv_dotProduct_bounds bd).2
      rw [← toLp_norm_sq_eq_dotProduct] at hquad
      have hd2_le : ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 ≤
          (ε₂ ^ 2 * (d : ℝ) / ((1 - ε) * lamStar)) * ‖WithLp.toLp 2 bd‖ ^ 2 := by
        rw [norm_sq_dirNC2_eq hG]
        exact (mul_le_mul_of_nonneg_left
          (hquad.trans (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))) (sq_nonneg _)).trans_eq
          (by field_simp [hd_real.ne', hn_real.ne', h1me.ne', hlam_pos.ne'])
      exact (norm_sq_sketchMatrix_le_of_row hn hrow).trans
        ((mul_le_mul_of_nonneg_left hd2_le (div_nonneg h1pe hn_real.le)).trans_eq
          (by field_simp [hn_real.ne', h1me.ne', hlam_pos.ne']))

/-- Deterministic single-step objective decrease for the second RSG-NC direction `dirNC2`
(Proposition 7 core). -/
theorem dec_obj_nc2_of_good (hd : 0 < d) (hn : 0 < n) {L ε ε₂ lamStar α : ℝ}
    (hε1 : ε < 1) (hε₂ : 0 < ε₂) (hlam_pos : 0 < lamStar) (hα0 : 0 ≤ α)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2)
    (hneg : ∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
      lagrangeMultiplier f g ε₀ x P c < -ε₂) :
    f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)) - f x ≤
      -α * (1 - ((1 + ε) * L * α * ((activeSet g ε₀ x).card : ℝ)) /
          ((1 - ε) * lamStar)) *
        (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  set lam := lagrangeMultiplier f g ε₀ x P
  set bd := barDir ε₂ lam
  have hbd_pos : 0 < ‖WithLp.toLp 2 bd‖ ^ 2 := norm_sq_barDir_pos hε₂ hneg
  have hbd_ne : bd ≠ 0 := fun h0 ↦ by simp [h0] at hbd_pos
  have hq_pos : 0 < bd ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ bd) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hG.inv).2 hbd_ne
  have hd2_pos : 0 < ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 := by
    rw [norm_sq_dirNC2_eq hG]
    exact mul_pos (sq_pos_of_pos (by positivity)) hq_pos
  have h1pe : 0 ≤ 1 + ε := by
    by_contra hlt; push Not at hlt
    linarith [sq_nonneg ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC2 f g ε₀ ε₂ x P)‖,
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt hn_real) hd2_pos]
  have hdesc := lipschitz_step_le (x := x) (α := α) hf
    (WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P))
  have hlin : α * ⟪gradient f x, WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)⟫_ℝ ≤
      -α * (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) := by
    rw [inner_grad_sketch_dirNC2]
    have hdot := dotProduct_lam_barDir_le hε₂ hneg
    have h1 : (ε₂ * (d : ℝ) / (n : ℝ)) * (lam ⬝ᵥ bd) ≤
        -(ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) :=
      (mul_le_mul_of_nonneg_left hdot (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h1 hα0).trans_eq (by ring)
  have hbd_card : ‖WithLp.toLp 2 bd‖ ^ 2 ≤ ((activeSet g ε₀ x).card : ℝ) := by
    simpa only [Fintype.card_coe] using norm_sq_barDir_le_card hε₂ hneg
  have hnorm_v := (norm_sq_sketch_dirNC2_le hd hn hε1 hlam_pos hG hmin hrow).trans
    (mul_le_mul_of_nonneg_left hbd_card
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ε₂) hd_real.le) h1pe) (by positivity)))
  have hquad := (mul_le_mul_of_nonneg_left hnorm_v
    (mul_nonneg (div_nonneg hf.nonneg (by norm_num)) (sq_nonneg α))).trans_eq
    (show L / 2 * α ^ 2 * ((ε₂ ^ 2 * (d : ℝ) * (1 + ε)) / ((n : ℝ) * (1 - ε) * lamStar) *
          ((activeSet g ε₀ x).card : ℝ)) =
        α * (((1 + ε) * L * α * ((activeSet g ε₀ x).card : ℝ)) / ((1 - ε) * lamStar)) *
          (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ))) by
      field_simp [hn_real.ne', h1me.ne', hlam_pos.ne'])
  linarith

private lemma quad_projGradNormVec_le (hd : 0 < d) (hn : 0 < n) {ε Ug lamStar : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hUg_pos : 0 < Ug) (hlam_pos : 0 < lamStar)
    [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}]
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug)
    (hlicq : HasActiveLICQ g ε₀ d x)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hjl_g_act : ∀ i : Fin m, i ∈ activeSet g ε₀ x →
      (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
          ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
          (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2) :
    projGradNormVec g ε₀ x P ⬝ᵥ ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P) ≤
      (d : ℝ) * Ug ^ 2 * (1 + ε) / ((1 - ε) * lamStar) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  set sk := projGradNormVec g ε₀ x P
  have hsk_norm : ‖WithLp.toLp 2 sk‖ ^ 2 ≤
      ((d : ℝ) ^ 2 * (1 + ε) / (n : ℝ) ^ 2) * Ug ^ 2 := by
    have hcard_le : ((activeSet g ε₀ x).card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_of_lt ((hasActiveLICQ_iff ..).mp hlicq).2
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ c : {i : Fin m // i ∈ activeSet g ε₀ x}, ‖WithLp.toLp 2 sk c‖ ^ 2
        ≤ ∑ _c : {i : Fin m // i ∈ activeSet g ε₀ x},
            (((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Ug ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ by
            simp only [Real.norm_eq_abs, sq_abs, sk, projGradNormVec_apply]
            exact (norm_sq_sketchMatrix_transpose_le_of_jl (hjl_g_act c.1 c.2).2).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hUg c.1) 2)
                (by positivity))
      _ = ((activeSet g ε₀ x).card : ℝ) * (((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Ug ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Ug ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((d : ℝ) ^ 2 * (1 + ε) / (n : ℝ) ^ 2) * Ug ^ 2 := by ring
  have hinv_le := inv_anti₀
    (by positivity : 0 < ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar) hmin
  have hquad := (hG.inv_dotProduct_bounds sk).2
  rw [← toLp_norm_sq_eq_dotProduct] at hquad
  exact hquad.trans
    ((mul_le_mul hinv_le hsk_norm (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hd_real.ne', hn_real.ne', h1me.ne', hlam_pos.ne']))

private lemma sq_active_ratio_ge (hd : 0 < d) (hn : 0 < n) {ε Uf lg : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hUf_pos : 0 < Uf) (hlg_pos : 0 < lg)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hlg : ∀ i : Fin m, i ∈ activeSet g ε₀ x → lg ≤ ‖gradient (g i) x‖)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hjl_g_act : ∀ i : Fin m, i ∈ activeSet g ε₀ x →
      (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
          ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
          (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2)
    (hb_pos : 0 < ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖)
    (c : {i : Fin m // i ∈ activeSet g ε₀ x}) :
    ((1 - ε) * lg ^ 2) / ((1 + ε) * Uf ^ 2) ≤
      (projGradNormVec g ε₀ x P c /
        ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖) ^ 2 := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hnum : ((1 - ε) * (d : ℝ) / (n : ℝ) ^ 2) * lg ^ 2 ≤ (projGradNormVec g ε₀ x P c) ^ 2 := by
    rw [projGradNormVec_apply, norm_sq_sketchMatrix_transpose_mulVec]
    calc ((1 - ε) * (d : ℝ) / (n : ℝ) ^ 2) * lg ^ 2
        = (1 / (n : ℝ) ^ 2) * ((1 - ε) * (d : ℝ) * lg ^ 2) := by ring
      _ ≤ (1 / (n : ℝ) ^ 2) * ((1 - ε) * (d : ℝ) * ‖gradient (g c.1) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlg_pos.le (hlg c.1 c.2) 2)
              (by positivity))
            (by positivity)
      _ ≤ (1 / (n : ℝ) ^ 2) * ‖WithLp.toLp 2 (P *ᵥ (gradient (g c.1) x).ofLp)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hjl_g_act c.1 c.2).1 (by positivity)
  have hden : ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf ^ 2 :=
    (norm_sq_sketchMatrix_transpose_le_of_jl hjl_f).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity))
  rw [div_pow]
  calc ((1 - ε) * lg ^ 2) / ((1 + ε) * Uf ^ 2)
      = (((1 - ε) * (d : ℝ) / (n : ℝ) ^ 2) * lg ^ 2) /
          (((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf ^ 2) := by
        field_simp [hd_real.ne', hn_real.ne', h1pe.ne', hUf_pos.ne']
    _ ≤ (projGradNormVec g ε₀ x P c) ^ 2 /
          ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hb_pos) hden

private lemma norm_sq_sketch_dirNC1_le_uf (hn : 0 < n) {ε Uf : ℝ}
    (hε0 : 0 < ε) (hUf : ‖gradient f x‖ ≤ Uf)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2) :
    ‖WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (2 * (d : ℝ) * (1 + ε) ^ 2 / (n : ℝ) ^ 3) * Uf ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have hz_le_b :
      ‖WithLp.toLp 2 (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projZ_mulVec_le f hG) 2
  have hb_le : ‖WithLp.toLp 2 ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      ((1 + ε) * (d : ℝ) / (n : ℝ) ^ 2) * Uf ^ 2 :=
    (norm_sq_sketchMatrix_transpose_le_of_jl hjl_f).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity))
  exact (norm_sq_sketch_dirNC1_le_projZ hn h1pe.le hG hrow).trans
    ((mul_le_mul_of_nonneg_left (hz_le_b.trans hb_le) (by positivity)).trans_eq
      (by field_simp [hn_real.ne']))

private lemma nonactive_step_le_zero {Lg Ug ug gStar scale α : ℝ} {i : Fin m}
    {v : EuclideanSpace ℝ (Fin n)} (hLg : 0 < Lg) (hUg_pos : 0 < Ug) (hug_neg : ug < 0)
    (hgStar : gStar ≤ ug) (hscale : 0 ≤ scale) (hα0 : 0 ≤ α)
    (hgi : TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hval : g i x ≤ ug) (hgnorm : ‖gradient (g i) x‖ ≤ Ug)
    (hv_scale : ‖v‖ ^ 2 * scale ^ 2 ≤ 1)
    (hα_le : α ≤ scale * ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar)))) :
    g i (x + α • v) ≤ 0 := by
  have hv1 : ‖v‖ * scale ≤ 1 :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hscale) zero_le_one).mp
      (by rw [mul_pow, one_pow]; exact hv_scale)
  set zmax := (-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))
  have hzmax_pos : 0 < zmax := div_pos (by linarith)
    (by linarith [Real.sqrt_nonneg (Ug ^ 2 - 2 * Lg * gStar)])
  have hz_le : α * ‖v‖ ≤ zmax := by
    calc α * ‖v‖ ≤ (scale * zmax) * ‖v‖ := mul_le_mul_of_nonneg_right hα_le (norm_nonneg _)
      _ = (‖v‖ * scale) * zmax := by ring
      _ ≤ 1 * zmax := mul_le_mul_of_nonneg_right hv1 hzmax_pos.le
      _ = zmax := one_mul _
  exact (lipschitz_step_norm_le hα0 hgi v).trans
    (nonactive_quadratic_nonpos_of_le hLg hUg_pos hug_neg hgStar hval hgnorm
      (mul_nonneg hα0 (norm_nonneg _)) hz_le)

/-- Deterministic single-step nonlinear-constraint feasibility along `dirNC1`
(Proposition 8 core). -/
theorem feasibility_nc1_of_good (hd : 0 < d) (hn : 0 < n)
    {Lg ε Uf Ug lg ug gStar lamStar α : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg)
    (hug_neg : ug < 0) (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug)
    (hlg : ∀ i : Fin m, i ∈ activeSet g ε₀ x → lg ≤ ‖gradient (g i) x‖)
    (hug : ∀ i : Fin m, i ∉ activeSet g ε₀ x → g i x ≤ ug)
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC1 f g ε₀ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC1 f g ε₀ x P)‖ ^ 2)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hjl_g_act : ∀ i : Fin m, i ∈ activeSet g ε₀ x →
      (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
          ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
          (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ min
      ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
        ((n : ℝ) / Real.sqrt (d : ℝ)))
      ((1 / Uf) * Real.sqrt ((n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2)) *
        ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))))) :
    x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P) ∈ feasibleSet g := by
  set b := (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp
  by_cases hb0 : ‖WithLp.toLp 2 b‖ = 0
  · have hb_zero : b = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hb0)
    have hd1_zero : dirNC1 f g ε₀ x P = 0 := by
      rw [dirNC1_eq_neg_projR, show (sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp = 0 from hb_zero,
        Matrix.mulVec_zero, neg_zero]
    simpa [hd1_zero] using hfeas
  · have hb_pos : 0 < ‖WithLp.toLp 2 b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1pe : 0 < 1 + ε := by linarith
    have h1me : 0 < 1 - ε := sub_pos.mpr hε1
    obtain ⟨hα_act, hα_inact⟩ := le_min_iff.mp hα1
    set v := WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)
    rw [mem_feasibleSet_iff] at hfeas ⊢
    intro i
    by_cases hi : i ∈ activeSet g ε₀ x
    · let c : {j : Fin m // j ∈ activeSet g ε₀ x} := ⟨i, hi⟩
      have hne : Nonempty {j : Fin m // j ∈ activeSet g ε₀ x} := ⟨c⟩
      have hmu_pos : 0 < muParam g ε₀ x P := muParam_pos hG hne
      have hq_pos : 0 < projGradNormVec g ε₀ x P ⬝ᵥ
          ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P) := by
        rw [muParam_def] at hmu_pos
        exact Real.sqrt_pos.mp (pos_of_mul_pos_right (one_div_pos.mp hmu_pos) zero_le_two)
      have hq_le := quad_projGradNormVec_le hd hn hε0 hε1 hUg_pos hlam_pos hUg hlicq hG hmin
        hjl_g_act
      have hmu_sq : ((1 - ε) * lamStar) / (4 * (d : ℝ) * Ug ^ 2 * (1 + ε)) ≤
          (muParam g ε₀ x P) ^ 2 := by
        rw [muParam_def, div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
          Real.sq_sqrt hq_pos.le]
        calc ((1 - ε) * lamStar) / (4 * (d : ℝ) * Ug ^ 2 * (1 + ε))
            = 1 / (4 * ((d : ℝ) * Ug ^ 2 * (1 + ε) / ((1 - ε) * lamStar))) := by
              field_simp [hd_real.ne', hUg_pos.ne', h1pe.ne', h1me.ne', hlam_pos.ne']
          _ ≤ 1 / (4 * (projGradNormVec g ε₀ x P ⬝ᵥ
                ((projectedGram g ε₀ x P)⁻¹ *ᵥ projGradNormVec g ε₀ x P))) :=
              one_div_le_one_div_of_le (by positivity)
                (mul_le_mul_of_nonneg_left hq_le (by norm_num))
      have hrat_sq := sq_active_ratio_ge hd hn hε0 hε1 hUf_pos hlg_pos hUf hlg hjl_f hjl_g_act
        hb_pos c
      have hprod_ge : ((Real.sqrt lamStar * lg * (1 - ε)) / (2 * Uf * Ug * (1 + ε))) *
            (1 / Real.sqrt (d : ℝ)) ≤
          muParam g ε₀ x P * (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖) := by
        have hrhs_nn : 0 ≤ muParam g ε₀ x P *
            (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖) :=
          mul_nonneg hmu_pos.le (div_nonneg (by rw [projGradNormVec_apply]; exact norm_nonneg _)
            hb_pos.le)
        refine (sq_le_sq₀ (by positivity) hrhs_nn).mp ?_
        rw [mul_pow, mul_pow (muParam g ε₀ x P)]
        calc (((Real.sqrt lamStar * lg * (1 - ε)) / (2 * Uf * Ug * (1 + ε))) ^ 2) *
              ((1 / Real.sqrt (d : ℝ)) ^ 2)
            = (((1 - ε) * lamStar) / (4 * (d : ℝ) * Ug ^ 2 * (1 + ε))) *
                (((1 - ε) * lg ^ 2) / ((1 + ε) * Uf ^ 2)) := by
              rw [div_pow, div_pow, one_pow, mul_pow (Real.sqrt lamStar * lg),
                mul_pow (Real.sqrt lamStar), Real.sq_sqrt hlam_pos.le, Real.sq_sqrt hd_real.le]
              field_simp [hd_real.ne', hUf_pos.ne', hUg_pos.ne', h1pe.ne']
              ring
          _ ≤ (muParam g ε₀ x P) ^ 2 * (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖) ^ 2 :=
              mul_le_mul hmu_sq hrat_sq (by positivity) (sq_nonneg _)
      have hstep_coeff : α * Lg * (1 + ε) / (n : ℝ) ≤
          (2 / 3 : ℝ) * (muParam g ε₀ x P *
            (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖)) := by
        calc α * Lg * (1 + ε) / (n : ℝ)
            ≤ (((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
                  ((n : ℝ) / Real.sqrt (d : ℝ))) * Lg * (1 + ε)) / (n : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_act hLg.le) h1pe.le)
                hn_real.le
          _ = (2 / 3 : ℝ) * (((Real.sqrt lamStar * lg * (1 - ε)) / (2 * Uf * Ug * (1 + ε))) *
                (1 / Real.sqrt (d : ℝ))) := by
              have hsq_d : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_real).ne'
              field_simp [hn_real.ne', hsq_d, hUf_pos.ne', hUg_pos.ne', hLg.ne', h1pe.ne']
          _ ≤ (2 / 3 : ℝ) * (muParam g ε₀ x P *
                (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖)) :=
              mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
      have hdesc := lipschitz_step_le (x := x) (α := α) (hg i) v
      have hinner := activeGradMatrix_transpose_sketch_dirNC1 (f := f) hG c
      have hbr_low := (lemma_relationship_Z_R (f := f) hG).2.1
      set z := projZ g ε₀ x P *ᵥ b
      have hlin : α * ⟪gradient (g i) x, v⟫_ℝ ≤
          -α * ((2 / 3 : ℝ) * (muParam g ε₀ x P *
            (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖))) * ‖WithLp.toLp 2 z‖ ^ 2 := by
        rw [show g i = g c.1 from rfl, hinner]
        have h1 : muParam g ε₀ x P * (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖) *
              ((2 / 3 : ℝ) * ‖WithLp.toLp 2 z‖ ^ 2) ≤
            muParam g ε₀ x P * (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖) *
              (b ⬝ᵥ (projR f g ε₀ x P *ᵥ b)) :=
          mul_le_mul_of_nonneg_left hbr_low
            (mul_nonneg hmu_pos.le
              (div_nonneg (by rw [projGradNormVec_apply]; exact norm_nonneg _) hb_pos.le))
        linarith [mul_le_mul_of_nonneg_left h1 hα0]
      have hquad := (mul_le_mul_of_nonneg_left (norm_sq_sketch_dirNC1_le_projZ hn h1pe.le hG hrow)
        (mul_nonneg (div_nonneg hLg.le (by norm_num)) (sq_nonneg α))).trans_eq
        (show Lg / 2 * α ^ 2 * ((2 * (1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2) =
          α * (α * Lg * (1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2 by ring)
      have hstep_z : α * (α * Lg * (1 + ε) / (n : ℝ)) * ‖WithLp.toLp 2 z‖ ^ 2 ≤
          α * ((2 / 3 : ℝ) * (muParam g ε₀ x P *
            (projGradNormVec g ε₀ x P c / ‖WithLp.toLp 2 b‖))) * ‖WithLp.toLp 2 z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_coeff hα0) (sq_nonneg _)
      linarith [hfeas i]
    · have hv_sq := norm_sq_sketch_dirNC1_le_uf hn hε0 hUf hG hrow hjl_f
      refine nonactive_step_le_zero hLg hUg_pos hug_neg hgStar (by positivity) hα0 (hg i)
        (hug i hi) (hUg i) ?_ hα_inact
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right hv_sq (by positivity)).trans_eq
        (by field_simp [hd_real.ne', hn_real.ne', h1pe.ne', hUf_pos.ne'])

private lemma nc2_active_step_bound (hd : 0 < d) (hn : 0 < n)
    {Lg ε ε₂ Uf lamStar α : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂)
    (hUf_pos : 0 < Uf) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hlicq : HasActiveLICQ g ε₀ d x) (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hneg : ∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
      lagrangeMultiplier f g ε₀ x P c < -ε₂)
    (hα_b1 : α ≤ (2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
    (hα_b2 : α ≤ (1 / (Uf * Lg)) *
      Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))
    (c : {j : Fin m // j ∈ activeSet g ε₀ x}) :
    α ≤ ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) *
      (barDir ε₂ (lagrangeMultiplier f g ε₀ x P) c /
        ‖WithLp.toLp 2 (barDir ε₂ (lagrangeMultiplier f g ε₀ x P))‖ ^ 2) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hne : Nonempty {i : Fin m // i ∈ activeSet g ε₀ x} := ⟨c⟩
  have hcard_le : (Fintype.card {i : Fin m // i ∈ activeSet g ε₀ x} : ℝ) ≤ (d : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast le_of_lt ((hasActiveLICQ_iff ..).mp hlicq).2
  set lam := lagrangeMultiplier f g ε₀ x P
  set bd := barDir ε₂ lam
  have hcard_pos : 0 < (Fintype.card {i : Fin m // i ∈ activeSet g ε₀ x} : ℝ) :=
    (norm_sq_barDir_pos hε₂ hneg).trans_le (norm_sq_barDir_le_card hε₂ hneg)
  rcases barDir_div_norm_sq_ge hε₂ hneg c with hdiv1 | hdiv2
  · have hd_inv : 1 / (d : ℝ) ≤ bd c / ‖WithLp.toLp 2 bd‖ ^ 2 :=
      (one_div_le_one_div_of_le hcard_pos hcard_le).trans hdiv1
    calc α ≤ (2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)) := hα_b1
      _ = ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) * (1 / (d : ℝ)) := by
          field_simp [hε₂.ne', h1pe.ne', hLg.ne', hd_real.ne']
      _ ≤ ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) * (bd c / ‖WithLp.toLp 2 bd‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hd_inv (by positivity)
  · obtain ⟨c₀, hc₀⟩ := hneg
    have hl1_pos : 0 < ∑ j : {j : Fin m // j ∈ activeSet g ε₀ x}, |lam j| :=
      lt_of_lt_of_le (by linarith [le_abs_self (-lam c₀), abs_neg (lam c₀)])
        (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c₀))
    have hnum_f := (norm_sq_sketchMatrix_transpose_le_of_jl hjl_f).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hUf 2) (by positivity))
    have hlam_sq : ‖WithLp.toLp 2 lam‖ ^ 2 ≤ ((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2 :=
      (norm_sq_lagrangeMultiplier_le f hG).trans
        ((div_le_div₀ (by positivity) hnum_f (by positivity) hmin).trans_eq
          (by field_simp [hd_real.ne', hn_real.ne', h1me.ne', hlam_pos.ne']))
    have hl1_sq :
        (∑ j, |lam j|) ^ 2 ≤ (d : ℝ) * (((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2) := by
      have hcs := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (sum_abs_le_sqrt_card_mul_norm lam) 2
      rw [mul_pow, Real.sq_sqrt hcard_pos.le] at hcs
      exact hcs.trans (mul_le_mul hcard_le hlam_sq (sq_nonneg _) hd_real.le)
    have hb2_le : (1 / (Uf * Lg)) *
          Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)) ≤
        ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) *
          (ε₂ / (2 * (Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) * ∑ j, |lam j|)) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      have hsimp_rhs : (((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) *
            (ε₂ / (2 * (Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) *
              ∑ j, |lam j|))) ^ 2 =
          ((1 - ε) ^ 2 * lamStar ^ 2) /
            ((1 + ε) ^ 2 * Lg ^ 2 *
              ((Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) ^ 2 *
                (∑ j, |lam j|) ^ 2)) := by
        field_simp [hε₂.ne', h1pe.ne', hLg.ne', hcard_pos.ne', hl1_pos.ne']
      have hden_le : (Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) ^ 2 *
            (∑ j, |lam j|) ^ 2 ≤
          (d : ℝ) ^ 3 * (((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2) := by
        calc (Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) ^ 2 * (∑ j, |lam j|) ^ 2
            ≤ (d : ℝ) ^ 2 * ((d : ℝ) * (((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2)) :=
              mul_le_mul (pow_le_pow_left₀ hcard_pos.le hcard_le 2) hl1_sq
                (sq_nonneg _) (by positivity)
          _ = (d : ℝ) ^ 3 * (((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2) := by ring
      rw [mul_pow, Real.sq_sqrt (by positivity), hsimp_rhs]
      calc (1 / (Uf * Lg)) ^ 2 * (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3))
          = ((1 - ε) ^ 2 * lamStar ^ 2) /
              ((1 + ε) ^ 2 * Lg ^ 2 *
                ((d : ℝ) ^ 3 * (((1 + ε) / ((1 - ε) * lamStar)) * Uf ^ 2))) := by
            field_simp [hd_real.ne', h1pe.ne', h1me.ne', hUf_pos.ne', hLg.ne', hlam_pos.ne']
        _ ≤ ((1 - ε) ^ 2 * lamStar ^ 2) /
              ((1 + ε) ^ 2 * Lg ^ 2 *
                ((Fintype.card {j : Fin m // j ∈ activeSet g ε₀ x} : ℝ) ^ 2 *
                  (∑ j, |lam j|) ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hden_le (by positivity))
    exact hα_b2.trans (hb2_le.trans (mul_le_mul_of_nonneg_left hdiv2 (by positivity)))

/-- Deterministic single-step nonlinear-constraint feasibility along `dirNC2`
(Proposition 9 core). -/
theorem feasibility_nc2_of_good (hd : 0 < d) (hn : 0 < n)
    {Lg ε ε₂ Uf Ug ug gStar lamStar α : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂)
    (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hug_neg : ug < 0)
    (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug)
    (hug : ∀ i : Fin m, i ∉ activeSet g ε₀ x → g i x ≤ ug)
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hG : (projectedGram g ε₀ x P).PosDef)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
        (projectedGram_isHermitian g ε₀ x P).minEigenvalue)
    (hrow : ‖WithLp.toLp 2 (Pᵀ *ᵥ dirNC2 f g ε₀ ε₂ x P)‖ ^ 2 ≤
      (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 (dirNC2 f g ε₀ ε₂ x P)‖ ^ 2)
    (hjl_f : ‖WithLp.toLp 2 (P *ᵥ (gradient f x).ofLp)‖ ^ 2 ≤
      (1 + ε) * (d : ℝ) * ‖gradient f x‖ ^ 2)
    (hneg : ∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
      lagrangeMultiplier f g ε₀ x P c < -ε₂)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ min
      ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
      (min
        ((1 / (Uf * Lg)) *
          Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))
        (Real.sqrt ((1 - ε) * lamStar / (1 + ε)) * (Real.sqrt (n : ℝ) / ((d : ℝ) * ε₂)) *
          ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar)))))) :
    x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) ∈ feasibleSet g := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1pe : 0 < 1 + ε := by linarith
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  have hcard_le : (Fintype.card {i : Fin m // i ∈ activeSet g ε₀ x} : ℝ) ≤ (d : ℝ) := by
    rw [Fintype.card_coe]; exact_mod_cast le_of_lt ((hasActiveLICQ_iff ..).mp hlicq).2
  obtain ⟨hα_b1, hα_rest⟩ := le_min_iff.mp hα1
  obtain ⟨hα_b2, hα_b3⟩ := le_min_iff.mp hα_rest
  set bd := barDir ε₂ (lagrangeMultiplier f g ε₀ x P)
  set v := WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)
  have hbd_pos : 0 < ‖WithLp.toLp 2 bd‖ ^ 2 := norm_sq_barDir_pos hε₂ hneg
  have hbd_card : ‖WithLp.toLp 2 bd‖ ^ 2 ≤
      (Fintype.card {i : Fin m // i ∈ activeSet g ε₀ x} : ℝ) := norm_sq_barDir_le_card hε₂ hneg
  have hv_sq := norm_sq_sketch_dirNC2_le hd hn hε1 hlam_pos hG hmin hrow
  rw [mem_feasibleSet_iff] at hfeas ⊢
  intro i
  by_cases hi : i ∈ activeSet g ε₀ x
  · let c : {j : Fin m // j ∈ activeSet g ε₀ x} := ⟨i, hi⟩
    have hα_act := nc2_active_step_bound hd hn hLg hε0 hε1 hε₂ hUf_pos hlam_pos hUf hlicq hG hmin
      hjl_f hneg hα_b1 hα_b2 c
    have hdesc := lipschitz_step_le (x := x) (α := α) (hg i) v
    have hact := activeGradMatrix_transpose_mulVec_apply g ε₀ x v c
    rw [show v.ofLp = sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P from rfl,
      activeGradMatrix_transpose_sketch_dirNC2 hG, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul] at hact
    have hinner : ⟪gradient (g i) x, v⟫_ℝ = -(ε₂ * (d : ℝ) / (n : ℝ)) * bd c := by
      rw [show g i = g c.1 from rfl, ← hact]; ring
    have hbd_norm_ne : ‖WithLp.toLp 2 bd‖ ≠ 0 := fun h0 ↦ by simp [h0] at hbd_pos
    have hquad_term : (Lg / 2) * α * ((ε₂ * (1 + ε)) / ((1 - ε) * lamStar)) *
          ‖WithLp.toLp 2 bd‖ ^ 2 ≤ bd c := by
      calc (Lg / 2) * α * ((ε₂ * (1 + ε)) / ((1 - ε) * lamStar)) * ‖WithLp.toLp 2 bd‖ ^ 2
          ≤ (Lg / 2) * (((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg)) *
              (bd c / ‖WithLp.toLp 2 bd‖ ^ 2)) *
              ((ε₂ * (1 + ε)) / ((1 - ε) * lamStar)) * ‖WithLp.toLp 2 bd‖ ^ 2 := by
            gcongr
        _ = bd c := by
            field_simp [hLg.ne', hε₂.ne', h1pe.ne', h1me.ne', hlam_pos.ne', hbd_norm_ne]
    have hquad := (mul_le_mul_of_nonneg_left hv_sq
      (mul_nonneg (div_nonneg hLg.le (by norm_num)) (sq_nonneg α))).trans_eq
      (show Lg / 2 * α ^ 2 * ((ε₂ ^ 2 * (d : ℝ) * (1 + ε)) / ((n : ℝ) * (1 - ε) * lamStar) *
            ‖WithLp.toLp 2 bd‖ ^ 2) =
          α * (ε₂ * (d : ℝ) / (n : ℝ)) *
            ((Lg / 2) * α * ((ε₂ * (1 + ε)) / ((1 - ε) * lamStar)) * ‖WithLp.toLp 2 bd‖ ^ 2) by
        field_simp [hn_real.ne', h1me.ne', hlam_pos.ne'])
    have hstep_nonpos : α * ⟪gradient (g i) x, v⟫_ℝ + Lg / 2 * α ^ 2 * ‖v‖ ^ 2 ≤ 0 := by
      rw [hinner]
      have hmul := mul_le_mul_of_nonneg_left hquad_term
        (mul_nonneg hα0 (div_nonneg (mul_nonneg hε₂.le hd_real.le) hn_real.le))
      linarith
    linarith [hfeas i]
  · have hv_d : ‖v‖ ^ 2 ≤ (ε₂ ^ 2 * (d : ℝ) ^ 2 * (1 + ε)) / ((n : ℝ) * (1 - ε) * lamStar) :=
      hv_sq.trans ((mul_le_mul_of_nonneg_left (hbd_card.trans hcard_le) (by positivity)).trans_eq
        (by ring))
    refine nonactive_step_le_zero hLg hUg_pos hug_neg hgStar (by positivity) hα0 (hg i)
      (hug i hi) (hUg i) ?_ hα_b3
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_real.le]
    exact (mul_le_mul_of_nonneg_right hv_d (by positivity)).trans_eq
      (by field_simp [hd_real.ne', hn_real.ne', h1pe.ne', h1me.ne', hlam_pos.ne', hε₂.ne'])

end DeterministicSingleStep

/-! ### 2. Probabilistic Propositions 6–9 -/

section ProbabilisticPropositions

variable {d n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}

private def badRowSet (d n : ℕ) (ε : ℝ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ¬ ∀ u : EuclideanSpace ℝ (Fin d),
    (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
      (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}

private def badColSet (d : ℕ) (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (ε₀ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ¬ ∀ w : {i : Fin m // i ∈ activeSet g ε₀ x} → ℝ,
    (1 - ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2 ≤
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2 ∧
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * activeGradMatrix g ε₀ x) *ᵥ w)‖ ^ 2 ≤
        (1 + ε) * ‖WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w)‖ ^ 2}

private def badVecSet (d : ℕ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin d) (Fin n) ℝ) :=
  {P | ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 < (1 - ε) * (d : ℝ) * ‖v‖ ^ 2 ∨
    (1 + ε) * (d : ℝ) * ‖v‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2}

private lemma one_sub_two_le_measureReal_of_compl_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s a b : Set α} {pa pb : ℝ}
    (hsub : sᶜ ⊆ a ∪ b) (ha : μ.real a ≤ pa) (hb : μ.real b ≤ pb) : 1 - pa - pb ≤ μ.real s := by
  have huniv : (1 : ℝ) ≤ μ.real s + μ.real sᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self s]; exact measureReal_union_le s sᶜ
  have hbad : μ.real sᶜ ≤ pa + pb :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le a b).trans (add_le_add ha hb))
  linarith

private lemma one_sub_three_le_measureReal_of_compl_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {s a b c : Set α} {pa pb pc : ℝ}
    (hsub : sᶜ ⊆ a ∪ b ∪ c) (ha : μ.real a ≤ pa) (hb : μ.real b ≤ pb) (hc : μ.real c ≤ pc) :
    1 - pa - pb - pc ≤ μ.real s := by
  have huniv : (1 : ℝ) ≤ μ.real s + μ.real sᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self s]; exact measureReal_union_le s sᶜ
  have hbad : μ.real sᶜ ≤ pa + pb + pc :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le (a ∪ b) c).trans
        (add_le_add ((measureReal_union_le a b).trans (add_le_add ha hb)) hc))
  linarith

private lemma row_bound_of_not_mem_badRowSet (hn : 0 < n) {ε : ℝ}
    {P : Matrix (Fin d) (Fin n) ℝ} (h : P ∉ badRowSet d n ε) (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 ≤ (1 + ε) * (n : ℝ) * ‖WithLp.toLp 2 u‖ ^ 2 := by
  simp only [badRowSet, Set.mem_ofPred_eq, not_not] at h
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul := mul_le_mul_of_nonneg_left (h (WithLp.toLp 2 u)).2 hn_real.le
  rw [show (n : ℝ) * ((1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2) =
    ‖WithLp.toLp 2 (Pᵀ *ᵥ u)‖ ^ 2 by field_simp [hn_real.ne']] at hmul
  linarith

private lemma jl_of_not_mem_badVecSet {ε : ℝ} {v : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin d) (Fin n) ℝ} (h : P ∉ badVecSet d ε v) :
    ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * (d : ℝ) * ‖v‖ ^ 2 := by
  simp only [badVecSet, Set.mem_ofPred_eq, not_or, not_lt] at h
  exact h.2

private lemma projectedGram_and_active_jl_of_not_mem_badColSet (hd : 0 < d) (hn : 0 < n)
    {ε₀ ε lamStar : ℝ} (hε1 : ε < 1) {P : Matrix (Fin d) (Fin n) ℝ}
    (hlicq : HasActiveLICQ g ε₀ d x)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hcol : P ∉ badColSet d g ε₀ ε x) :
    (projectedGram g ε₀ x P).PosDef ∧
      (∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
        ((d : ℝ) * (1 - ε) / (n : ℝ) ^ 2) * lamStar ≤
          (projectedGram_isHermitian g ε₀ x P).minEigenvalue) ∧
      (∀ i : Fin m, i ∈ activeSet g ε₀ x →
        (1 - ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2 ≤
            ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ∧
          ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 ≤
            (1 + ε) * (d : ℝ) * ‖gradient (g i) x‖ ^ 2) := by
  classical
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1me : 0 < 1 - ε := sub_pos.mpr hε1
  simp only [badColSet, Set.mem_ofPred_eq, not_not] at hcol
  obtain ⟨hG, hminP⟩ :=
    projectedGram_posDef_and_minEigenvalue_ge hd hn hε1 hlicq (fun w ↦ (hcol w).1)
  refine ⟨hG, (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hminP, fun i hi ↦ ?_⟩
  let c : {j : Fin m // j ∈ activeSet g ε₀ x} := ⟨i, hi⟩
  let w : {j : Fin m // j ∈ activeSet g ε₀ x} → ℝ := Pi.single c 1
  have hGw_lp : WithLp.toLp 2 (activeGradMatrix g ε₀ x *ᵥ w) = gradient (g i) x := by
    rw [activeGradMatrix_mulVec_eq_sum]
    simp only [w, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rfl
  have hGw : activeGradMatrix g ε₀ x *ᵥ w = (gradient (g i) x).ofLp :=
    congrArg WithLp.ofLp hGw_lp
  have hPGw : (P * activeGradMatrix g ε₀ x) *ᵥ w = P *ᵥ (gradient (g i) x).ofLp := by
    rw [← Matrix.mulVec_mulVec, hGw]
  obtain ⟨hlow, hhigh⟩ := hcol w
  rw [hGw_lp, hPGw] at hlow hhigh
  have hlow' := mul_le_mul_of_nonneg_left hlow hd_real.le
  have hhigh' := mul_le_mul_of_nonneg_left hhigh hd_real.le
  rw [show (d : ℝ) * ((1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2) =
    ‖WithLp.toLp 2 (P *ᵥ (gradient (g i) x).ofLp)‖ ^ 2 by field_simp [hd_real.ne']] at hlow' hhigh'
  exact ⟨by linarith, by linarith⟩

private lemma measureReal_badColSet_le (hd : 1 ≤ d) {ε₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussianMatrix d n).real (badColSet d g ε₀ ε x) ≤
      2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
        Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by
  simpa only [badColSet, Fintype.card_coe] using
    ProbabilityTheory.measureReal_mulVec_mul_stdGaussianMatrix_bad_le hd hε0 hε1
      (activeGradMatrix g ε₀ x)

/-- **Proposition 6 (`\label{Proposition:dec_obj_extalgo}`, repaired subspace bound)**: single-step
quadratic objective decrease for the first RSG-NC search direction `dirNC1`. -/
theorem prop_dec_obj_nc1 (hn : 1 ≤ n) {L ε₀ ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα0 : 0 ≤ α)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f)) (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P)) ≤
            f x - ((2 / 3 : ℝ) * α - α ^ 2 * L * (1 + ε) / (n : ℝ)) *
              ‖WithLp.toLp 2
                (projZ g ε₀ x P *ᵥ ((sketchMatrix P)ᵀ *ᵥ (gradient f x).ofLp))‖ ^ 2} := by
  simpa only [sub_zero] using one_sub_two_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := {P | ¬ (projectedGram g ε₀ x P).PosDef}) (b := badRowSet d n ε)
    (fun P hP ↦ by
      by_contra hnot; obtain ⟨hG, hrow⟩ := not_or.mp (by simpa only [mem_union] using hnot)
      exact hP (dec_obj_nc1_of_good (by omega) hα0 hf (not_not.mp hG)
        (row_bound_of_not_mem_badRowSet (by omega) hrow _)))
    (le_of_eq (measureReal_not_posDef_projectedGram_eq_zero hn hlicq))
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)

/-- **Proposition 7 (uniform lower-bound form)**:
single-step objective decrease for the second RSG-NC search direction `dirNC2`, parameterized by any
positive lower bound `lamStar` on `(activeGram_isHermitian g ε₀ x).minEigenvalue`. -/
theorem prop_dec_obj_nc2_of_minEigenvalue_ge (hd : 1 ≤ d) (hn : 1 ≤ n)
    {L ε₀ ε ε₂ lamStar α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂) (hlam_pos : 0 < lamStar) (hα0 : 0 ≤ α)
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          (∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
              lagrangeMultiplier f g ε₀ x P c < -ε₂) →
            f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)) - f x ≤
              -α * (1 - ((1 + ε) * L * α * ((activeSet g ε₀ x).card : ℝ)) /
                  ((1 - ε) * lamStar)) *
                (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ)))} := by
  refine one_sub_two_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := badRowSet d n ε) (b := badColSet d g ε₀ ε x) (fun P hP ↦ ?_)
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)
    (measureReal_badColSet_le hd hε0 hε1)
  by_contra hnot; obtain ⟨hrow, hcol⟩ := not_or.mp (by simpa only [mem_union] using hnot)
  obtain ⟨hG, hmin', _⟩ :=
    projectedGram_and_active_jl_of_not_mem_badColSet (by omega) (by omega) hε1 hlicq hmin hcol
  exact hP fun hneg ↦ dec_obj_nc2_of_good (by omega) (by omega) hε1 hε₂ hlam_pos hα0 hf hG hmin'
    (row_bound_of_not_mem_badRowSet (by omega) hrow _) hneg

/-- **Proposition 7 (`\label{Proposition:dec_obj_extalgo_2}`, repaired subspace bound)**:
single-step objective decrease for `dirNC2` on a nonempty active set in terms of
`(activeGram_isHermitian g ε₀ x).minEigenvalue`. -/
theorem prop_dec_obj_nc2 (hd : 1 ≤ d) (hn : 1 ≤ n) {L ε₀ ε ε₂ α : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂) (hα0 : 0 ≤ α)
    [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}]
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hlicq : HasActiveLICQ g ε₀ d x) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          (∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
              lagrangeMultiplier f g ε₀ x P c < -ε₂) →
            f (x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P)) - f x ≤
              -α * (1 - ((1 + ε) * L * α * ((activeSet g ε₀ x).card : ℝ)) /
                  ((1 - ε) * (activeGram_isHermitian g ε₀ x).minEigenvalue)) *
                (ε₂ ^ 2 * (d : ℝ) / (2 * (n : ℝ)))} :=
  prop_dec_obj_nc2_of_minEigenvalue_ge hd hn hε0 hε1 hε₂
    (activeGram_posDef_of_licq hlicq).minEigenvalue_pos hα0 hf le_rfl hlicq

/-- **Proposition 8 (`\label{proposition:feasibility in algorithm3 1}`, repaired subspace bound)**:
single-step nonlinear-constraint feasibility along the first RSG-NC search direction `dirNC1`. -/
theorem prop_feasibility_nc1 (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Lg ε₀ ε Uf Ug lg ug gStar lamStar α : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hlg_pos : 0 < lg)
    (hug_neg : ug < 0) (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug)
    (hlg : ∀ i : Fin m, i ∈ activeSet g ε₀ x → lg ≤ ‖gradient (g i) x‖)
    (hug : ∀ i : Fin m, i ∉ activeSet g ε₀ x → g i x ≤ ug)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ min
      ((Real.sqrt lamStar * lg * (1 - ε)) / (3 * Uf * Ug * Lg * (1 + ε) ^ 2) *
        ((n : ℝ) / Real.sqrt (d : ℝ)))
      ((1 / Uf) * Real.sqrt ((n : ℝ) ^ 3 / (2 * (d : ℝ) * (1 + ε) ^ 2)) *
        ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar))))) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) -
        2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC1 f g ε₀ x P) ∈ feasibleSet g} := by
  refine one_sub_three_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := badRowSet d n ε) (b := badColSet d g ε₀ ε x) (c := badVecSet d ε (gradient f x))
    (fun P hP ↦ ?_)
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)
    (measureReal_badColSet_le hd hε0 hε1)
    (ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1 (gradient f x))
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨hrow, hcol⟩, hvec⟩ := hnot
  obtain ⟨hG, hmin', hjl_g_act⟩ :=
    projectedGram_and_active_jl_of_not_mem_badColSet (by omega) (by omega) hε1 hlicq hmin hcol
  exact hP (feasibility_nc1_of_good (by omega) (by omega) hLg hε0 hε1 hUf_pos hUg_pos hlg_pos
    hug_neg hgStar hlam_pos hUf hg hUg hlg hug hfeas hlicq hG hmin'
    (row_bound_of_not_mem_badRowSet (by omega) hrow _) (jl_of_not_mem_badVecSet hvec)
    hjl_g_act hα0 hα1)

/-- **Proposition 9 (`\label{proposition:feasibility in algorithm3 2}`, repaired subspace bound)**:
single-step nonlinear-constraint feasibility along the second RSG-NC search direction `dirNC2`. -/
theorem prop_feasibility_nc2 (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Lg ε₀ ε ε₂ Uf Ug ug gStar lamStar α : ℝ}
    (hLg : 0 < Lg) (hε0 : 0 < ε) (hε1 : ε < 1) (hε₂ : 0 < ε₂)
    (hUf_pos : 0 < Uf) (hUg_pos : 0 < Ug) (hug_neg : ug < 0)
    (hgStar : gStar ≤ ug) (hlam_pos : 0 < lamStar)
    (hUf : ‖gradient f x‖ ≤ Uf)
    (hg : ∀ i : Fin m, TauCeti.HasLipschitzGrad Lg (g i) (gradient (g i)))
    (hUg : ∀ i : Fin m, ‖gradient (g i) x‖ ≤ Ug)
    (hug : ∀ i : Fin m, i ∉ activeSet g ε₀ x → g i x ≤ ug)
    (hmin : ∀ [Nonempty {i : Fin m // i ∈ activeSet g ε₀ x}],
      lamStar ≤ (activeGram_isHermitian g ε₀ x).minEigenvalue)
    (hfeas : x ∈ feasibleSet g) (hlicq : HasActiveLICQ g ε₀ d x)
    (hα0 : 0 ≤ α)
    (hα1 : α ≤ min
      ((2 * (1 - ε) * lamStar) / (ε₂ * (1 + ε) * Lg * (d : ℝ)))
      (min
        ((1 / (Uf * Lg)) *
          Real.sqrt (lamStar ^ 3 * (1 - ε) ^ 3 / ((d : ℝ) ^ 3 * (1 + ε) ^ 3)))
        (Real.sqrt ((1 - ε) * lamStar / (1 + ε)) * (Real.sqrt (n : ℝ) / ((d : ℝ) * ε₂)) *
          ((-2 * ug) / (Ug + Real.sqrt (Ug ^ 2 - 2 * Lg * gStar)))))) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (n : ℝ)) -
        2 * (9 : ℝ) ^ (activeSet g ε₀ x).card *
          Real.exp (-(ProbabilityTheory.johnsonConst / 4) * ε ^ 2 * (d : ℝ)) -
        2 * Real.exp (-ProbabilityTheory.johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          (∃ c : {i : Fin m // i ∈ activeSet g ε₀ x},
              lagrangeMultiplier f g ε₀ x P c < -ε₂) →
            x + α • WithLp.toLp 2 (sketchMatrix P *ᵥ dirNC2 f g ε₀ ε₂ x P) ∈ feasibleSet g} := by
  refine one_sub_three_le_measureReal_of_compl_sub (stdGaussianMatrix d n)
    (a := badRowSet d n ε) (b := badColSet d g ε₀ ε x) (c := badVecSet d ε (gradient f x))
    (fun P hP ↦ ?_)
    (ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le d hn hε0 hε1)
    (measureReal_badColSet_le hd hε0 hε1)
    (ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1 (gradient f x))
  by_contra hnot
  simp only [mem_union, not_or] at hnot
  obtain ⟨⟨hrow, hcol⟩, hvec⟩ := hnot
  obtain ⟨hG, hmin', _⟩ :=
    projectedGram_and_active_jl_of_not_mem_badColSet (by omega) (by omega) hε1 hlicq hmin hcol
  exact hP fun hneg ↦ feasibility_nc2_of_good (by omega) (by omega) hLg hε0 hε1 hε₂ hUf_pos
    hUg_pos hug_neg hgStar hlam_pos hUf hg hUg hug hfeas hlicq hG hmin'
    (row_bound_of_not_mem_badRowSet (by omega) hrow _) (jl_of_not_mem_badVecSet hvec)
    hneg hα0 hα1

end ProbabilisticPropositions

end Papers.arxiv_2307_03335
