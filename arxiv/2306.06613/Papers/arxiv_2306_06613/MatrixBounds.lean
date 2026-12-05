/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Deepak Gouda, Hassan Naveed, Salil Kamath, "Parameter-free version of Adaptive Gradient Methods
for Strongly-Convex Functions", arXiv:2306.06613 (v1), https://arxiv.org/abs/2306.06613. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Papers.arxiv_2306_06613.Setup

/-!
# SC-AdaGrad Inverse-Trace Bound and Preconditioning Matrix Increment Bounds

Formalizes Section 5.1 (Lemmas 1 and 2) of Gouda, Naveed, and Kamath (`arXiv:2306.06613v1`) on the
coupled meta-expert rollout defined in `Papers.«arxiv-2306.06613».Defs` and
`Papers.«arxiv-2306.06613».Setup`:

1. **SC-AdaGrad logarithmic trace sum bound (Lemma 1)**:
   `Papers.«arxiv-2306.06613».scadagradInverseTraceSum` and its rollout form
   `Papers.«arxiv-2306.06613».scadagrad_rollout_bound`.
2. **Preconditioning matrix PSD bounds (Lemma 2, repaired for `α ≥ 49 / 50`)**:
   `Papers.«arxiv-2306.06613».rollout_expertMatrix_increment_le`
   (`A_{t+1} - A_t - α • diag(μ) ≤ 0`) and
   `Papers.«arxiv-2306.06613».rollout_expertMatrix_initial_le`
   (`A_1 - α • diag(μ) ≤ δ • I`), together with the full-rollout counterexample
   `Papers.«arxiv-2306.06613».not_literal_lemma2_with_quarter_inv_eta_sq` showing that the literal
   paper setting `α = 1 / (4 * η ^ 2)` violates both literal Lemma 2 Loewner inequalities even
   under all standing hypotheses.

## Source correspondence

- `main.tex` (Section 5.1, Lemma 1): `Papers.«arxiv-2306.06613».scadagradInverseTraceSum`,
  `Papers.«arxiv-2306.06613».scadagrad_rollout_bound`.
- `main.tex` (Section 5.1, Lemma 2): `Papers.«arxiv-2306.06613».rollout_expertMatrix_increment_le`,
  `Papers.«arxiv-2306.06613».rollout_expertMatrix_initial_le`,
  `Papers.«arxiv-2306.06613».not_literal_lemma2_with_quarter_inv_eta_sq`.
-/

public section

namespace Papers.arxiv_2306_06613

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

/-! ### Lemma 1: SC-AdaGrad logarithmic inverse-trace sum bound -/

section Lemma1

private theorem inv_diagonal_of_ne_zero {d : ℕ} {f : Fin d → ℝ} (hf : ∀ j, f j ≠ 0) :
    (Matrix.diagonal f)⁻¹ = Matrix.diagonal (fun j ↦ (f j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hf i)]
    · simp [hij]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem inner_inv_expertMatrix_eq_sum {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, ((expertMatrix δ v)⁻¹).toEuclideanLin x⟫_ℝ =
      ∑ j : Fin d, x j ^ 2 / (v j + δ) := by
  have hne : ∀ j, v j + δ ≠ 0 := fun j ↦ by linarith [hv j]
  rw [expertMatrix_def, inv_diagonal_of_ne_zero hne]
  have hwi :
      ⟪x, (Matrix.diagonal fun j ↦ (v j + δ)⁻¹).toEuclideanLin x⟫_ℝ =
        PaperLib.Optimization.weightedInner (Matrix.diagonal fun j ↦ (v j + δ)⁻¹) x x :=
    (PaperLib.Optimization.weightedInner_def _ _ _).symm
  rw [hwi, PaperLib.Optimization.weightedInner_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Lemma 1 (SC-AdaGrad logarithmic inverse-trace sum bound)**: for any `δ > 0` and vector
sequence `gSeq : ℕ → EuclideanSpace ℝ (Fin d)`, letting `v_t(j) = ∑ s ≤ t, (gSeq s j) ^ 2` and
`A_t = diag(v_t) + δ I`, we have
`∑ t < T, ⟪gSeq t, A_t⁻¹ gSeq t⟫_ℝ ≤ ∑ j, Real.log (((∑ t < T, (gSeq t j) ^ 2) + δ) / δ)`. -/
theorem scadagradInverseTraceSum {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ⟪gSeq t,
          ((expertMatrix δ (fun j ↦ ∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2))⁻¹).toEuclideanLin
            (gSeq t)⟫_ℝ ≤
      ∑ j : Fin d, Real.log (((∑ t ∈ Finset.range T, gSeq t j ^ 2) + δ) / δ) := by
  have hdiag :
      ∑ t ∈ Finset.range T,
          ⟪gSeq t,
            ((expertMatrix δ (fun j ↦ ∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2))⁻¹).toEuclideanLin
              (gSeq t)⟫_ℝ =
        ∑ j : Fin d, ∑ t ∈ Finset.range T,
          gSeq t j ^ 2 / (δ + ∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2) := by
    calc
      ∑ t ∈ Finset.range T,
          ⟪gSeq t,
            ((expertMatrix δ (fun j ↦ ∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2))⁻¹).toEuclideanLin
              (gSeq t)⟫_ℝ
          = ∑ t ∈ Finset.range T, ∑ j : Fin d,
              gSeq t j ^ 2 / ((∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2) + δ) := by
            refine Finset.sum_congr rfl fun t _ ↦
              inner_inv_expertMatrix_eq_sum hδ
                (fun j ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _) (gSeq t)
      _ = ∑ j : Fin d, ∑ t ∈ Finset.range T,
            gSeq t j ^ 2 / (δ + ∑ s ∈ Finset.range (t + 1), gSeq s j ^ 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [add_comm]
  rw [hdiag]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1d := Optimization.sum_range_div_add_partialSum_le_log hδ
    (fun s ↦ sq_nonneg (gSeq s j)) T
  have hlog_eq :
      Real.log (1 + (∑ s ∈ Finset.range T, gSeq s j ^ 2) / δ) =
        Real.log (((∑ t ∈ Finset.range T, gSeq t j ^ 2) + δ) / δ) := by
    congr 1
    field_simp [hδ.ne']
    ring
  rwa [hlog_eq] at h1d

/-- Rollout specialization of Lemma 1 for any expert `e : Fin N` along `metaExpertRollout`. -/
theorem scadagrad_rollout_bound {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (G : ℝ) {δ : ℝ} (hδ : 0 < δ) (α : ℝ) (η : Fin N → ℝ) (π₀ : Fin N → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (T : ℕ) (e : Fin N) :
    ∑ t ∈ Finset.range T,
        ⟪roundSurrogateGrad C G δ α η π₀ g t e,
          ((expertMatrix δ ((metaExpertRollout C G δ α η π₀ g (t + 1)).expertV e))⁻¹).toEuclideanLin
            (roundSurrogateGrad C G δ α η π₀ g t e)⟫_ℝ ≤
      ∑ j : Fin d,
        Real.log
          (((∑ t ∈ Finset.range T, roundSurrogateGrad C G δ α η π₀ g t e j ^ 2) + δ) / δ) := by
  have hv : ∀ t,
      (metaExpertRollout C G δ α η π₀ g (t + 1)).expertV e =
        fun j ↦ ∑ s ∈ Finset.range (t + 1), roundSurrogateGrad C G δ α η π₀ g s e j ^ 2 :=
    fun t ↦ funext fun j ↦ metaExpertRollout_expertV_eq_sum C G δ α η π₀ g (t + 1) e j
  simp_rw [hv]
  exact scadagradInverseTraceSum hδ (fun t ↦ roundSurrogateGrad C G δ α η π₀ g t e) T

end Lemma1

/-! ### Lemma 2: Matrix increment and initial Loewner bounds (and counterexample) -/

section Lemma2

private theorem diagonal_nonpos_le_zero {d : ℕ} {f : Fin d → ℝ} (hf : ∀ j, f j ≤ 0) :
    Matrix.diagonal f ≤ (0 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hneg : (0 : Matrix (Fin d) (Fin d) ℝ) - Matrix.diagonal f =
      Matrix.diagonal (fun j ↦ -f j) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hneg, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.diagonal_apply]; split_ifs with h <;> simp [h, eq_comm],
    fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 : 0 ≤ x j * x j := mul_self_nonneg (x j)
  have h2 : 0 ≤ -f j := neg_nonneg.mpr (hf j)
  have hring : x j * (-f j * x j) = (x j * x j) * (-f j) := by ring
  rw [hring]
  exact mul_nonneg h1 h2

/-- **Lemma 2 (increment bound, repaired for `α ≥ 49 / 50`)**: along `metaExpertRollout` with
`η e = expertEta G D e` and `49 / 50 ≤ α`, if at step `t` the iterates lie in `C` (diameter `D`)
and `‖g t x_t‖ ≤ G`, then for `μ = 2 * (η e) ^ 2 * G ^ 2`,
`A_{t+1} - A_t - α • diag(μ) ≤ 0`. -/
theorem rollout_expertMatrix_increment_le {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {G D δ α : ℝ} (hG : 0 < G) (hD : 0 < D) (hα : 49 / 50 ≤ α)
    (π₀ : Fin N → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (e : Fin N)
    (hx_diam :
      ‖(metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g t).expertX e -
        metaAction (fun i : Fin N ↦ expertEta G D i)
          (metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g t)‖ ≤ D)
    (hg_bdd :
      ‖g t (metaAction (fun i : Fin N ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g t))‖ ≤ G) :
    let η : Fin N → ℝ := fun i ↦ expertEta G D i
    let stPrev := metaExpertRollout C G δ α η π₀ g t
    let stNext := metaExpertRollout C G δ α η π₀ g (t + 1)
    let μ : ℝ := 2 * (η e) ^ 2 * G ^ 2
    expertMatrix δ (stNext.expertV e) - expertMatrix δ (stPrev.expertV e) -
        α • Matrix.diagonal (fun _ : Fin d ↦ μ) ≤
      (0 : Matrix (Fin d) (Fin d) ℝ) := by
  intro η stPrev stNext μ
  have hdiag_eq :
      expertMatrix δ (stNext.expertV e) - expertMatrix δ (stPrev.expertV e) -
          α • Matrix.diagonal (fun _ : Fin d ↦ μ) =
        Matrix.diagonal (fun j ↦ roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 - α * μ) := by
    ext i j
    simp only [expertMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij
      rw [metaExpertRollout_succ_expertV]
      ring
    · ring
  rw [hdiag_eq]
  refine diagonal_nonpos_le_zero fun j ↦ ?_
  have hsq :
      roundSurrogateGrad C G δ α η π₀ g t e j ^ 2 ≤ (49 / 25 : ℝ) * (η e) ^ 2 * G ^ 2 := by
    rw [roundSurrogateGrad_def]
    exact sq_apply_surrogateGrad_le (expertEta_pos hG hD e).le hG.le
      (expertEta_mul_le_one_fifth hG hD e) hg_bdd hx_diam j
  have hμ_ge : (49 / 25 : ℝ) * (η e) ^ 2 * G ^ 2 ≤ α * μ := by
    have hηG : 0 ≤ (η e) ^ 2 * G ^ 2 := by positivity
    dsimp only [μ]
    nlinarith
  linarith

/-- **Lemma 2 (initial bound, repaired for `α ≥ 49 / 50`)**: at `t = 0` (`A_1`),
`A_1 - α • diag(μ) ≤ δ • 1`. -/
theorem rollout_expertMatrix_initial_le {d N : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    {G D δ α : ℝ} (hG : 0 < G) (hD : 0 < D) (hα : 49 / 50 ≤ α)
    (π₀ : Fin N → ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (e : Fin N)
    (hx_diam :
      ‖(metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g 0).expertX e -
        metaAction (fun i : Fin N ↦ expertEta G D i)
          (metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g 0)‖ ≤ D)
    (hg_bdd :
      ‖g 0 (metaAction (fun i : Fin N ↦ expertEta G D i)
        (metaExpertRollout C G δ α (fun i : Fin N ↦ expertEta G D i) π₀ g 0))‖ ≤ G) :
    let η : Fin N → ℝ := fun i ↦ expertEta G D i
    let st1 := metaExpertRollout C G δ α η π₀ g 1
    let μ : ℝ := 2 * (η e) ^ 2 * G ^ 2
    expertMatrix δ (st1.expertV e) - α • Matrix.diagonal (fun _ : Fin d ↦ μ) ≤
      δ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  intro η st1 μ
  have hinc := rollout_expertMatrix_increment_le C hG hD hα π₀ g 0 e hx_diam hg_bdd
  have hsub_eq :
      expertMatrix δ (st1.expertV e) - α • Matrix.diagonal (fun _ : Fin d ↦ μ) -
          δ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        expertMatrix δ (st1.expertV e) -
          expertMatrix δ ((metaExpertRollout C G δ α η π₀ g 0).expertV e) -
          α • Matrix.diagonal (fun _ : Fin d ↦ μ) := by
    ext i j
    simp only [expertMatrix_def, metaExpertRollout_zero_expertV, zero_add, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [← sub_nonpos, hsub_eq]
  exact hinc

private theorem counterexample_taylor (y x : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) * y 0 + (1 / 4 : ℝ) * ‖y‖ ^ 2 =
      ((1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * ‖x‖ ^ 2) +
        ⟪EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x, y - x⟫_ℝ +
        (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
  have hy : y = x + (y - x) := by abel
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [hy]
    rw [norm_add_sq_real]
  have hinner :
      ⟪EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * (y 0 - x 0) + (1 / 2 : ℝ) * ⟪x, y - x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [conj_trivial, PiLp.sub_apply]
  rw [hnorm, hinner]
  ring

private theorem counterexample_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * z 0 + (1 / 4 : ℝ) * ‖z‖ ^ 2)
      (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hC_pos : (0 : ℝ) < 1 / 4 := by norm_num
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hε hC_pos)) fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have ht := counterexample_taylor y x
  have hrem_nn : 0 ≤ (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by positivity
  have hsub :
      ((1 / 2 : ℝ) * y 0 + (1 / 4 : ℝ) * ‖y‖ ^ 2) - ((1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * ‖x‖ ^ 2) -
        ⟪EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x, y - x⟫_ℝ =
      (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
    linarith
  have hlt : ‖y - x‖ * (1 / 4 : ℝ) < ε := (lt_div_iff₀ hC_pos).mp hy
  rw [hsub, Real.norm_of_nonneg hrem_nn]
  calc
    (1 / 4 : ℝ) * ‖y - x‖ ^ 2 = (‖y - x‖ * (1 / 4 : ℝ)) * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)

/-- **Full-rollout counterexample to literal Lemma 2 with `α = 1 / (4 * η ^ 2)`**: on
`C = Metric.closedBall 0 (1 / 200)` in `EuclideanSpace ℝ (Fin 1)` with `G = 1`, `D = 1 / 100`,
`δ = 1`, `lam = 1 / 2`, strongly convex quadratic losses `f t x = (1 / 2) * x 0 + (1 / 4) * ‖x‖^2`,
and `α = 1 / (4 * (η 0) ^ 2)`, all standing paper hypotheses hold along the actual rollout
`metaExpertRollout`, yet both literal Lemma 2 Loewner inequalities fail (`A₁ - (2 * α) • diag(μ) ≤
δ • 1` fails at round `t = 0`, and `A₂ - A₁ - (2 * α) • diag(μ) ≤ 0` fails at round `t = 1`). -/
theorem not_literal_lemma2_with_quarter_inv_eta_sq :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 200)
    let G : ℝ := 1
    let D : ℝ := 1 / 100
    let δ : ℝ := 1
    let lam : ℝ := 1 / 2
    let f : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * ‖x‖ ^ 2
    let g : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ x ↦ EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x
    let η : Fin 1 → ℝ := fun i ↦ expertEta G D i.1
    let π₀ : Fin 1 → ℝ := fun i ↦ priorWeight 0 i.1
    let α : ℝ := 1 / (4 * (η 0) ^ 2)
    let μ : ℝ := 2 * (η 0) ^ 2 * G ^ 2
    let st := metaExpertRollout C G δ α η π₀ g
    let A₁ : Matrix (Fin 1) (Fin 1) ℝ := expertMatrix δ ((st 1).expertV 0)
    let A₂ : Matrix (Fin 1) (Fin 1) ℝ := expertMatrix δ ((st 2).expertV 0)
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ C ∧
      IsClosed C ∧
      Convex ℝ C ∧
      (∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D) ∧
      (∀ t, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x) ∧
      (∀ t, StrongConvexOn C lam (f t)) ∧
      (∀ t, ∀ x ∈ C, ‖g t x‖ ≤ G) ∧
      ¬ (A₁ - (2 * α) • Matrix.diagonal (fun _ : Fin 1 ↦ μ) ≤
        δ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      ¬ (A₂ - A₁ - (2 * α) • Matrix.diagonal (fun _ : Fin 1 ↦ μ) ≤
        (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro C G D δ lam f g η π₀ α μ st A₁ A₂
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hclosed : IsClosed C := Metric.isClosed_closedBall
  have hconv : Convex ℝ C := convex_closedBall 0 (1 / 200)
  have hdiam : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D := by
    intro x hx y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    dsimp only [D]
    linarith
  have hgrad : ∀ t, ∀ x ∈ C, HasGradientWithinAt (f t) (g t x) C x := fun _ x _ ↦
    HasFDerivAt.hasFDerivWithinAt (counterexample_hasGradientAt x)
  have hsc : ∀ t, StrongConvexOn C lam (f t) := by
    intro t
    rw [← isFirstOrderStrongConvex_iff_strongConvexOn hconv (hgrad t) lam,
      isFirstOrderStrongConvex_def]
    intro x₁ _ x₂ _
    have ht := counterexample_taylor x₁ x₂
    dsimp only [f, g, lam]
    linarith
  have hgbdd : ∀ t, ∀ x ∈ C, ‖g t x‖ ≤ G := by
    intro _ x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have htri :
        ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) + (1 / 2 : ℝ) • x‖ ≤
          ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)‖ + ‖(1 / 2 : ℝ) • x‖ :=
      norm_add_le _ _
    have hs : ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)‖ = 1 / 2 := by
      simp
    have hsm : ‖(1 / 2 : ℝ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    dsimp only [g, G]
    linarith
  have hη0 : η 0 = 20 := by
    change expertEta 1 (1 / 100) 0 = 20
    simp [expertEta_def]
    norm_num
  have h2αμ : 2 * α * μ = 1 := by
    dsimp only [α, μ, G]
    rw [hη0]
    norm_num
  have hnot1 :
      ¬ (A₁ - (2 * α) • Matrix.diagonal (fun _ : Fin 1 ↦ μ) ≤
        δ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    intro hle
    rw [Matrix.le_iff] at hle
    have hdot := hle.re_dotProduct_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    have hmeta0 : metaAction η (st 0) = 0 := by
      rw [metaAction_def]
      simp [st]
    have hrg0 : roundSurrogateGrad C G δ α η π₀ g 0 0 0 = 10 := by
      rw [roundSurrogateGrad_def]
      change surrogateGrad (η 0) G (metaAction η (st 0)) (g 0 (metaAction η (st 0)))
        ((st 0).expertX 0) 0 = 10
      rw [hmeta0, metaExpertRollout_zero_expertX, surrogateGrad_def, hη0]
      simp [g]
      norm_num
    have hv1 : (st 1).expertV 0 0 = 100 := by
      change (metaExpertRollout C G δ α η π₀ g 1).expertV 0 0 = 100
      rw [metaExpertRollout_succ_expertV, metaExpertRollout_zero_expertV, zero_add, hrg0]
      norm_num
    dsimp only [A₁] at hdot
    rw [expertMatrix_def] at hdot
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, RCLike.re_to_real, ↓reduceIte] at hdot
    rw [hv1] at hdot
    dsimp only [δ] at hdot
    linarith
  have hnot2 :
      ¬ (A₂ - A₁ - (2 * α) • Matrix.diagonal (fun _ : Fin 1 ↦ μ) ≤
        (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    intro hle
    rw [Matrix.le_iff] at hle
    have hdot := hle.re_dotProduct_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    have hmem1 :=
      metaExpertRollout_mem (N := 1) h0 hclosed hconv G (by norm_num : (0 : ℝ) < δ) α
        (η := η) (fun e ↦ expertEta_pos (by norm_num : (0 : ℝ) < G) (by norm_num : (0 : ℝ) < D) e.1)
        (π₀ := π₀) (fun e ↦ priorWeight_pos 0 e.1) g 1
    have hx1_mem : (st 1).expertX 0 ∈ C := hmem1.1 0
    have hw1_pos : 0 < (st 1).metaWeight 0 := hmem1.2.1 0
    have hmeta1 : metaAction η (st 1) = (st 1).expertX 0 := by
      rw [metaAction_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_smul]
      have hne : (st 1).metaWeight 0 * η 0 ≠ 0 := by
        rw [hη0]
        positivity
      rw [inv_mul_cancel₀ hne, one_smul]
    have hrg1 : roundSurrogateGrad C G δ α η π₀ g 1 0 0 = 10 + 10 * (st 1).expertX 0 0 := by
      rw [roundSurrogateGrad_def]
      change surrogateGrad (η 0) G (metaAction η (st 1)) (g 1 (metaAction η (st 1)))
        ((st 1).expertX 0) 0 = 10 + 10 * (st 1).expertX 0 0
      rw [hmeta1, surrogateGrad_def, hη0]
      simp [g]
      ring
    have hx1_abs : |(st 1).expertX 0 0| ≤ 1 / 200 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx1_mem
      exact (PiLp.norm_apply_le ((st 1).expertX 0) 0).trans hx1_mem
    have hx1_ge : -(1 / 200 : ℝ) ≤ (st 1).expertX 0 0 := (abs_le.mp hx1_abs).1
    have hrg1_ge : (199 / 20 : ℝ) ≤ roundSurrogateGrad C G δ α η π₀ g 1 0 0 := by
      rw [hrg1]
      linarith
    have hv2 :
        (st 2).expertV 0 0 - (st 1).expertV 0 0 = roundSurrogateGrad C G δ α η π₀ g 1 0 0 ^ 2 := by
      change (metaExpertRollout C G δ α η π₀ g 2).expertV 0 0 -
        (metaExpertRollout C G δ α η π₀ g 1).expertV 0 0 = _
      rw [metaExpertRollout_succ_expertV]
      ring
    dsimp only [A₂, A₁] at hdot
    rw [expertMatrix_def, expertMatrix_def] at hdot
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.zero_apply, Matrix.diagonal_apply, smul_eq_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, RCLike.re_to_real, ↓reduceIte] at hdot
    have hsq_gt : (1 : ℝ) < roundSurrogateGrad C G δ α η π₀ g 1 0 0 ^ 2 := by
      nlinarith
    linarith
  exact ⟨h0, hclosed, hconv, hdiam, hgrad, hsc, hgbdd, hnot1, hnot2⟩

end Lemma2

end Papers.arxiv_2306_06613
