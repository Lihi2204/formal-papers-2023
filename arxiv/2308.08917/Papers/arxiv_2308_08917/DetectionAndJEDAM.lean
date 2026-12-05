/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2308_08917.SystemModel

/-!
# MAP-JED Relaxation and JED-AM Alternating Minimization

Formalizes Section III-B of `arXiv:2308.08917v1` (Bhattacharya, Hari, and Eldar):

1. **MAP-JED discrete problem and convex box relaxation
   (`Papers.arxiv_2308_08917.jed_discrete_relaxation_le`,
   `Papers.arxiv_2308_08917.jed_relaxation_tight_of_mem`)**: relates Eq. (7) over
   `𝕊_β^{K × T_d}` to Eq. (8) over the convex hull `𝒞`.
2. **JED-AM algorithm (`Papers.arxiv_2308_08917.jedAmInit`,
   `Papers.arxiv_2308_08917.jedAmStep1`, `Papers.arxiv_2308_08917.jedAmStep2`,
   `Papers.arxiv_2308_08917.jedAmIterate`, `Papers.arxiv_2308_08917.jedAmDetect`)**: formalizes
   Algorithm 1 initialization, Zero-Forcing plus box-projection symbol update (Step 1), MMSE
   channel update (Step 2), and final hard-decision output.
3. **Subproblem optimality (`Papers.arxiv_2308_08917.isLeast_jedAmInit`,
   `Papers.arxiv_2308_08917.isLeast_jedAmStep2`,
   `Papers.arxiv_2308_08917.pinv_mul_isLeastSquaresSol_col`,
   `Papers.arxiv_2308_08917.isLeast_frobenius_pinv_mul`)**: proves unique global optimality of
   `H̃^{(0)}` and Step 2 `H̃^{(l)}`, and minimum-norm least-squares (ZF) optimality of
   `H̃^{(l-1)†} Y_d`.

## Main declarations

- `Papers.arxiv_2308_08917.jed_discrete_relaxation_le`,
  `Papers.arxiv_2308_08917.jed_relaxation_tight_of_mem`: discrete vs convex MAP-JED relaxation
  bounds (Eqs. (7)–(8)).
- `Papers.arxiv_2308_08917.jedAmInit`, `Papers.arxiv_2308_08917.jedAmStep1`,
  `Papers.arxiv_2308_08917.jedAmStep1Paper`, `Papers.arxiv_2308_08917.jedAmStep2`,
  `Papers.arxiv_2308_08917.jedAmIterate`, `Papers.arxiv_2308_08917.jedAmDetect`: Algorithm 1
  (JED-AM) definitions and closed forms.
- `Papers.arxiv_2308_08917.isLeast_jedAmInit`, `Papers.arxiv_2308_08917.jedAmInit_eq_iff`:
  unique global optimality of `H̃^{(0)}`.
- `Papers.arxiv_2308_08917.pinv_mul_isLeastSquaresSol_col`,
  `Papers.arxiv_2308_08917.isLeast_frobenius_pinv_mul`,
  `Papers.arxiv_2308_08917.jedAmStep1_mem`: minimum-norm Zero-Forcing optimality and convex hull
  feasibility of Step 1.
- `Papers.arxiv_2308_08917.isLeast_jedAmStep2`, `Papers.arxiv_2308_08917.jedAmStep2_eq_iff`:
  unique global optimality of Step 2 channel updates.
- `Papers.arxiv_2308_08917.jedAmDetect_mem`,
  `Papers.arxiv_2308_08917.jedAmStep1Paper_erratum_witness`: hard-decision feasibility and
  `𝒫_{∞, √β}` vs `𝒫_{∞, √β - 1}` projection-radius counterexample.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`), Section III-B, Eqs. (7)–(8) and
  Algorithm 1.

## Formalization Notes

- In Algorithm 1 Step 1 (line 244), `𝒫_{∞, √β}` projects onto radius `√β` rather than the convex
  hull radius `√β - 1` (`qamProj`). `Papers.arxiv_2308_08917.jedAmStep1` uses the repaired radius
  `√β - 1`, and `Papers.arxiv_2308_08917.jedAmStep1Paper_erratum_witness` demonstrates that
  `paperInfBallProj` exits `𝒞` for `4`-QAM.

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### MAP-JED discrete optimization and convex relaxation -/

/-- Any feasible discrete MAP-JED pair `(H, X_d)` with `X_d ∈ 𝕊_β^{K × T_d}` is feasible for the
convex box relaxation `𝒞`, so the relaxed infimum lower-bounds `jedObjective obs H X_d` whenever
`0 < obs.channelVar` and `0 ≤ obs.noiseVar`. -/
theorem jed_discrete_relaxation_le {N K T_t T_d m : ℕ}
    (obs : UplinkObservation N K T_t T_d) (hcv : 0 < obs.channelVar) (hnv : 0 ≤ obs.noiseVar)
    (H : Matrix (Fin N) (Fin K) ℂ) {X_d : Matrix (Fin K) (Fin T_d) ℂ}
    (hX : X_d ∈ qamMatrixSet K T_d m) :
    sInf ((fun p : Matrix (Fin N) (Fin K) ℂ × Matrix (Fin K) (Fin T_d) ℂ ↦
        jedObjective obs p.1 p.2) ''
        {p | p.2 ∈ qamConvexHull K T_d m}) ≤
      jedObjective obs H X_d := by
  refine csInf_le ?_ ⟨(H, X_d), qamMatrixSet_subset_qamConvexHull K T_d m hX, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨H', X'⟩, _, rfl⟩
  dsimp only
  rw [jedObjective_def]
  have hratio : 0 ≤ obs.noiseVar / obs.channelVar := div_nonneg hnv hcv.le
  positivity

/-- Any global minimizer `(H_hat, X_hat)` of `jedObjective obs` over the convex relaxation
`Matrix (Fin N) (Fin K) ℂ × qamConvexHull K T_d m` also achieves `jedObjective obs H_hat X_hat ≤
jedObjective obs H X` for every discrete constellation matrix `X ∈ qamMatrixSet K T_d m`. -/
theorem jed_relaxation_tight_of_mem {N K T_t T_d m : ℕ}
    (obs : UplinkObservation N K T_t T_d)
    {H_hat : Matrix (Fin N) (Fin K) ℂ} {X_hat : Matrix (Fin K) (Fin T_d) ℂ}
    (hmin : ∀ H : Matrix (Fin N) (Fin K) ℂ, ∀ X ∈ qamConvexHull K T_d m,
      jedObjective obs H_hat X_hat ≤ jedObjective obs H X) :
    ∀ H : Matrix (Fin N) (Fin K) ℂ, ∀ X ∈ qamMatrixSet K T_d m,
      jedObjective obs H_hat X_hat ≤ jedObjective obs H X :=
  fun H X hX ↦ hmin H X (qamMatrixSet_subset_qamConvexHull K T_d m hX)

/-! ### JED-AM definitions -/

/-- Initial MMSE channel estimate
`H̃^{(0)} = Y_t * X_tᴴ * (X_t * X_tᴴ + (σ_v^2 / σ_h^2) * I_K)⁻¹` in JED-AM. -/
noncomputable def jedAmInit {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.frobeniusTwoBlockRightRidgeSol obs.pilotRx obs.pilotTx
    (0 : Matrix (Fin N) (Fin 1) ℂ) (0 : Matrix (Fin K) (Fin 1) ℂ)
    (obs.noiseVar / obs.channelVar)

/-- Closed-form matrix expression for `jedAmInit`. -/
theorem jedAmInit_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) :
    jedAmInit obs =
      obs.pilotRx * obs.pilotTxᴴ *
        (obs.pilotTx * obs.pilotTxᴴ +
          ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ := by
  rw [jedAmInit, Matrix.frobeniusTwoBlockRightRidgeSol_zero_right]
  rfl

/-- JED-AM symbol estimate with repaired convex-hull projection `qamProj`:
`X̃_d^{(l)} = 𝒫_{∞, √β - 1}(H̃^{(l-1)†} * Y_d)`. -/
noncomputable def jedAmStep1 {N K T_d : ℕ} (m : ℕ) (dataRx : Matrix (Fin N) (Fin T_d) ℂ)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin K) (Fin T_d) ℂ :=
  qamProj K T_d m (H_prev.pinv * dataRx)

/-- Definitional formula for `jedAmStep1`. -/
theorem jedAmStep1_def {N K T_d : ℕ} (m : ℕ) (dataRx : Matrix (Fin N) (Fin T_d) ℂ)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) :
    jedAmStep1 m dataRx H_prev = qamProj K T_d m (H_prev.pinv * dataRx) := by rfl

/-- Literal source JED-AM symbol update `𝒫_{∞, √β}(H̃^{(l-1)†} * Y_d)` using `paperInfBallProj`. -/
noncomputable def jedAmStep1Paper {N K T_d : ℕ} (β : ℝ) (dataRx : Matrix (Fin N) (Fin T_d) ℂ)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin K) (Fin T_d) ℂ :=
  paperInfBallProj K T_d β (H_prev.pinv * dataRx)

/-- Definitional formula for `jedAmStep1Paper`. -/
theorem jedAmStep1Paper_def {N K T_d : ℕ} (β : ℝ) (dataRx : Matrix (Fin N) (Fin T_d) ℂ)
    (H_prev : Matrix (Fin N) (Fin K) ℂ) :
    jedAmStep1Paper β dataRx H_prev = paperInfBallProj K T_d β (H_prev.pinv * dataRx) := by rfl

/-- JED-AM MMSE channel estimate:
`H̃^{(l)} = (Y_t * X_tᴴ + Y_d * X̃_d^{(l)ᴴ}) *
  (X_t * X_tᴴ + X̃_d^{(l)} * X̃_d^{(l)ᴴ} + (σ_v^2 / σ_h^2) * I_K)⁻¹`. -/
noncomputable def jedAmStep2 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (X_curr : Matrix (Fin K) (Fin T_d) ℂ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.frobeniusTwoBlockRightRidgeSol obs.pilotRx obs.pilotTx obs.dataRx X_curr
    (obs.noiseVar / obs.channelVar)

/-- Closed-form matrix expression for `jedAmStep2`. -/
theorem jedAmStep2_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (X_curr : Matrix (Fin K) (Fin T_d) ℂ) :
    jedAmStep2 obs X_curr =
      (obs.pilotRx * obs.pilotTxᴴ + obs.dataRx * X_currᴴ) *
        (obs.pilotTx * obs.pilotTxᴴ + X_curr * X_currᴴ +
          ((obs.noiseVar / obs.channelVar : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ := by
  rw [jedAmStep2, Matrix.frobeniusTwoBlockRightRidgeSol_def]
  rfl

/-- Iteration sequence `l ↦ (H̃^{(l)}, X̃_d^{(l)})` of JED-AM. -/
noncomputable def jedAmIterate {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) (m : ℕ) :
    ℕ → JedAmState N K T_d
  | 0 => ⟨jedAmInit obs, 0⟩
  | l + 1 =>
      let X_next := jedAmStep1 m obs.dataRx (jedAmIterate obs m l).channelEst
      ⟨jedAmStep2 obs X_next, X_next⟩

@[simp]
theorem jedAmIterate_zero {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) (m : ℕ) :
    jedAmIterate obs m 0 = ⟨jedAmInit obs, 0⟩ := by rfl

@[simp]
theorem jedAmIterate_succ {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) (m l : ℕ) :
    jedAmIterate obs m (l + 1) =
      ⟨jedAmStep2 obs (jedAmStep1 m obs.dataRx (jedAmIterate obs m l).channelEst),
        jedAmStep1 m obs.dataRx (jedAmIterate obs m l).channelEst⟩ := by rfl

/-- Final hard-decision JED-AM estimator `(Ĥ, X̂_d) = (H̃^{(L)}, 𝕊_β(X̃_d^{(L)}))` after `L`
iterations. -/
noncomputable def jedAmDetect {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (m L : ℕ) : JedAmState N K T_d :=
  let st := jedAmIterate obs m L
  ⟨st.channelEst, qamHardSlice K T_d m st.dataEst⟩

/-- Definitional formula for `jedAmDetect`. -/
theorem jedAmDetect_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d) (m L : ℕ) :
    jedAmDetect obs m L =
      let st := jedAmIterate obs m L
      ⟨st.channelEst, qamHardSlice K T_d m st.dataEst⟩ := by rfl

/-! ### Global optimality of initialization, Zero-Forcing update, and MMSE channel update -/

/-- **Global optimality of the initial channel estimate `H̃^{(0)}`.** For `0 < obs.channelVar` and
`0 < obs.noiseVar`, `jedAmInit obs` is the unique global minimizer of the pilot MMSE objective
`H ↦ ‖Y_t - H * X_t‖_F^2 + (σ_v^2 / σ_h^2) * ‖H‖_F^2`. -/
theorem isLeast_jedAmInit {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar) :
    IsLeast
      (Set.range fun H : Matrix (Fin N) (Fin K) ℂ ↦
        ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2)
      (‖obs.pilotRx - jedAmInit obs * obs.pilotTx‖ ^ 2 +
        (obs.noiseVar / obs.channelVar) * ‖jedAmInit obs‖ ^ 2) := by
  have hgam : 0 < obs.noiseVar / obs.channelVar := div_pos hnv hcv
  have hleast := Matrix.isLeast_frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx
    (0 : Matrix (Fin N) (Fin 1) ℂ) (0 : Matrix (Fin K) (Fin 1) ℂ) hgam
  have hobj : (fun H : Matrix (Fin N) (Fin K) ℂ ↦
      Matrix.frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx
        (0 : Matrix (Fin N) (Fin 1) ℂ) (0 : Matrix (Fin K) (Fin 1) ℂ)
        (obs.noiseVar / obs.channelVar) H) =
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦
        ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2) := by
    funext H
    rw [Matrix.frobeniusTwoBlockRightRidgeObj_def, Matrix.mul_zero, sub_zero, norm_zero,
      zero_pow two_ne_zero, add_zero]
  have hval := congrArg (fun f : Matrix (Fin N) (Fin K) ℂ → ℝ ↦ f (jedAmInit obs)) hobj
  rw [← hobj, ← hval]
  exact hleast

/-- Uniqueness of the initial channel minimizer `H̃^{(0)}`: for `0 < obs.channelVar` and
`0 < obs.noiseVar`, `H` attains the pilot MMSE minimum if and only if `H = jedAmInit obs`. -/
theorem jedAmInit_eq_iff {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar) (H : Matrix (Fin N) (Fin K) ℂ) :
    ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 =
        ‖obs.pilotRx - jedAmInit obs * obs.pilotTx‖ ^ 2 +
          (obs.noiseVar / obs.channelVar) * ‖jedAmInit obs‖ ^ 2 ↔
      H = jedAmInit obs := by
  have hgam : 0 < obs.noiseVar / obs.channelVar := div_pos hnv hcv
  have heq := Matrix.frobeniusTwoBlockRightRidgeObj_eq_iff obs.pilotRx obs.pilotTx
    (0 : Matrix (Fin N) (Fin 1) ℂ) (0 : Matrix (Fin K) (Fin 1) ℂ) hgam H
  have hobj : ∀ M : Matrix (Fin N) (Fin K) ℂ,
      Matrix.frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx
        (0 : Matrix (Fin N) (Fin 1) ℂ) (0 : Matrix (Fin K) (Fin 1) ℂ)
        (obs.noiseVar / obs.channelVar) M =
      ‖obs.pilotRx - M * obs.pilotTx‖ ^ 2 + (obs.noiseVar / obs.channelVar) * ‖M‖ ^ 2 := by
    intro M
    rw [Matrix.frobeniusTwoBlockRightRidgeObj_def, Matrix.mul_zero, sub_zero, norm_zero,
      zero_pow two_ne_zero, add_zero]
  rw [← hobj H, ← hobj (jedAmInit obs)]
  exact heq

/-- **Column-wise minimum-norm Zero-Forcing optimality of `H† * Y_d`.** For every data column index
`j : Fin T_d`, the `j`-th column of `H.pinv * Y_d` is the unique Euclidean least-squares minimizer
of minimal Euclidean norm for `(H, Y_d(·, j))`. -/
theorem pinv_mul_isLeastSquaresSol_col {N K T_d : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (Y_d : Matrix (Fin N) (Fin T_d) ℂ) (j : Fin T_d) :
    let y_col : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun i ↦ Y_d i j)
    let x_zf : EuclideanSpace ℂ (Fin K) := WithLp.toLp 2 (fun i ↦ (H.pinv * Y_d) i j)
    H.IsLeastSquaresSol y_col x_zf ∧
      ∀ x : EuclideanSpace ℂ (Fin K), H.IsLeastSquaresSol y_col x → ‖x_zf‖ ≤ ‖x‖ := by
  intro y_col x_zf
  have hx_eq : x_zf = H.pinv.toEuclideanLin y_col := by
    ext i
    simp [x_zf, y_col, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  rw [hx_eq]
  exact ⟨Matrix.isLeastSquaresSol_pinv H y_col, fun x hx ↦ Matrix.norm_pinv_toEuclideanLin_le hx⟩

/-- **Global Frobenius least-squares optimality of Zero-Forcing `H† * Y_d`.** For every
`H : Matrix (Fin N) (Fin K) ℂ` and `Y_d : Matrix (Fin N) (Fin T_d) ℂ`, `H.pinv * Y_d` minimizes the
Frobenius residual `X ↦ ‖H * X - Y_d‖ ^ 2` over all `X : Matrix (Fin K) (Fin T_d) ℂ`. -/
theorem isLeast_frobenius_pinv_mul {N K T_d : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (Y_d : Matrix (Fin N) (Fin T_d) ℂ) :
    IsLeast
      (Set.range fun X : Matrix (Fin K) (Fin T_d) ℂ ↦ ‖H * X - Y_d‖ ^ 2)
      (‖H * (H.pinv * Y_d) - Y_d‖ ^ 2) := by
  refine ⟨⟨H.pinv * Y_d, rfl⟩, ?_⟩
  rintro _ ⟨X, rfl⟩
  dsimp only
  have hcol_norm : ∀ M : Matrix (Fin K) (Fin T_d) ℂ,
      ‖H * M - Y_d‖ ^ 2 =
        ∑ j : Fin T_d, ‖H.toEuclideanLin (WithLp.toLp 2 fun i ↦ M i j) -
          WithLp.toLp 2 (fun i ↦ Y_d i j)‖ ^ 2 := by
    intro M
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq, Matrix.sub_apply, Matrix.mul_apply]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcol_norm (H.pinv * Y_d), hcol_norm X]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hmin := (pinv_mul_isLeastSquaresSol_col H Y_d j).1
  rw [Matrix.isLeastSquaresSol_iff] at hmin
  have hle := hmin (WithLp.toLp 2 fun i ↦ X i j)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

/-- For `1 ≤ m`, the JED-AM symbol update `jedAmStep1 m dataRx H_prev` always lies in the QAM
convex hull `qamConvexHull K T_d m`. -/
theorem jedAmStep1_mem {N K T_d m : ℕ} (hm : 1 ≤ m)
    (dataRx : Matrix (Fin N) (Fin T_d) ℂ) (H_prev : Matrix (Fin N) (Fin K) ℂ) :
    jedAmStep1 m dataRx H_prev ∈ qamConvexHull K T_d m := by
  rw [jedAmStep1_def]
  exact qamProj_mem K T_d hm (H_prev.pinv * dataRx)

/-- **Global optimality of the JED-AM channel update `H̃^{(l)}`.** For `0 < obs.channelVar` and
`0 < obs.noiseVar`, `jedAmStep2 obs X_curr` is the unique global minimizer of
`H ↦ jedObjective obs H X_curr`. -/
theorem isLeast_jedAmStep2 {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar) (X_curr : Matrix (Fin K) (Fin T_d) ℂ) :
    IsLeast
      (Set.range fun H : Matrix (Fin N) (Fin K) ℂ ↦ jedObjective obs H X_curr)
      (jedObjective obs (jedAmStep2 obs X_curr) X_curr) := by
  have hgam : 0 < obs.noiseVar / obs.channelVar := div_pos hnv hcv
  have hleast := Matrix.isLeast_frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx
    obs.dataRx X_curr hgam
  have hobj : (fun H : Matrix (Fin N) (Fin K) ℂ ↦
      Matrix.frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx obs.dataRx X_curr
        (obs.noiseVar / obs.channelVar) H) =
      (fun H : Matrix (Fin N) (Fin K) ℂ ↦ jedObjective obs H X_curr) := by
    funext H
    rw [Matrix.frobeniusTwoBlockRightRidgeObj_def, jedObjective_def]
  have hval := congrArg (fun f : Matrix (Fin N) (Fin K) ℂ → ℝ ↦ f (jedAmStep2 obs X_curr)) hobj
  rw [← hobj, ← hval]
  exact hleast

/-- Uniqueness of the JED-AM channel minimizer `H̃^{(l)}`: for `0 < obs.channelVar` and
`0 < obs.noiseVar`, `H` attains `min_H jedObjective obs H X_curr` if and only if
`H = jedAmStep2 obs X_curr`. -/
theorem jedAmStep2_eq_iff {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (hcv : 0 < obs.channelVar) (hnv : 0 < obs.noiseVar) (X_curr : Matrix (Fin K) (Fin T_d) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) :
    jedObjective obs H X_curr = jedObjective obs (jedAmStep2 obs X_curr) X_curr ↔
      H = jedAmStep2 obs X_curr := by
  have hgam : 0 < obs.noiseVar / obs.channelVar := div_pos hnv hcv
  have heq := Matrix.frobeniusTwoBlockRightRidgeObj_eq_iff obs.pilotRx obs.pilotTx
    obs.dataRx X_curr hgam H
  have hobj : ∀ M : Matrix (Fin N) (Fin K) ℂ,
      Matrix.frobeniusTwoBlockRightRidgeObj obs.pilotRx obs.pilotTx obs.dataRx X_curr
        (obs.noiseVar / obs.channelVar) M = jedObjective obs M X_curr := by
    intro M
    rw [Matrix.frobeniusTwoBlockRightRidgeObj_def, jedObjective_def]
  rw [← hobj H, ← hobj (jedAmStep2 obs X_curr)]
  exact heq

/-- For `1 ≤ m`, the final JED-AM hard-decision estimate `(jedAmDetect obs m L).dataEst` lies in
the discrete constellation set `qamMatrixSet K T_d m`. -/
theorem jedAmDetect_mem {N K T_t T_d m : ℕ} (hm : 1 ≤ m)
    (obs : UplinkObservation N K T_t T_d) (L : ℕ) :
    (jedAmDetect obs m L).dataEst ∈ qamMatrixSet K T_d m := by
  rw [jedAmDetect_def]
  exact qamHardSlice_mem K T_d hm (jedAmIterate obs m L).dataEst

/-! ### Source erratum witness: projection radius `√β` vs `√β - 1` -/

/-- **Counterexample for `𝒫_{∞, √β}` projection radius.** For `4`-QAM (`m = 2`, `β = 4`), the
convex hull `𝒞 = qamConvexHull 1 1 2` has entrywise bound `√4 - 1 = 1`. For `H_prev = 1` and
`dataRx = 2 • 1`, the source operator `jedAmStep1Paper 4 dataRx H_prev` projects onto radius
`√4 = 2` and outputs `2 • 1 ∉ 𝒞`, whereas the repaired operator `jedAmStep1 2 dataRx H_prev`
outputs `1 ∈ 𝒞`. -/
theorem jedAmStep1Paper_erratum_witness :
    let H_prev : Matrix (Fin 1) (Fin 1) ℂ := 1
    let dataRx : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    jedAmStep1Paper 4 dataRx H_prev ∉ qamConvexHull 1 1 2 ∧
      jedAmStep1 2 dataRx H_prev ∈ qamConvexHull 1 1 2 := by
  intro H_prev dataRx
  have hpinv : H_prev.pinv * dataRx = (2 : ℂ) • 1 := by
    simp [H_prev, dataRx]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, jedAmStep1_mem (by decide) dataRx H_prev⟩
  rw [jedAmStep1Paper_def, paperInfBallProj_def, hpinv, hsqrt4, mem_qamConvexHull]
  intro h
  have h00 := (h 0 0).1
  rw [← RCLike.re_eq_complex_re, Matrix.complexBoxClamp_re] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  norm_num at h00

end Papers.arxiv_2308_08917
