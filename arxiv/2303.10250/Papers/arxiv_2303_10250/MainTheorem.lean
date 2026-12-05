module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy,
"Discrete-Time High Order Tuner With A Time-Varying Learning Rate", arXiv:2303.10250,
https://arxiv.org/abs/2303.10250. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.NonautonomousStability
public import Papers.arxiv_2303_10250.StabilityAnalysis

/-!
# Main Convergence Theorem (Theorem 4.1), UGES, and Zero-Excitation Behavior

This module formalizes the main convergence results from Section 4 of `arXiv:2303.10250`
(`Theorem 4.1`, and `Remark 4.4`):

1. **Lyapunov monotonicity and `ℓ_∞` boundedness (`Theorem 4.1(i)`)**:
   `tunerLyapunov_trajectory_antitone`, `tunerTrajectory_errNormSq_le_init`, and
   `tunerTrajectory_memℓp_infty`.
2. **Global uniform exponential stability and `ℓ_p` / norm convergence (`Theorem 4.1(ii)`)**:
   `tunerErrorMap`, `tunerError_isDiscreteNonautonomousUGESUniform`,
   `tunerError_isDiscreteNonautonomousUGES`, `tunerTrajectory_lyapunov_exp_decay`,
   `tunerTrajectory_error_exp_decay`, and the end-to-end `theoremFourOne_main`.
3. **Zero-excitation behavior (`Remark 4.4`, `main.tex` lines 406–408)**:
   `tunerTrajectory_zero_regressor_lyapunov_decay`, proving that when `φ_k = 0` for all `k` and
   `λ > 1`, `V_k = λ^{-k} V_0 → 0` exponentially even though `(ϑ_k, θ_k) = (ϑ_0, θ_0)` stays
   constant and does not converge to `θ*`.
4. **Lemma 4.1 / Theorem 4.1 parameter incompatibility, non-vacuity witness, and scaling
   counterexample**:
   `fMaxInv_neg_of_isAdmissibleHyperparams`, `exists_theoremFourOne_main_nonvacuous`, and
   `exists_theoremFourOne_literal_exp_bound_counterexample`.

## Main declarations

* `Papers.arxiv_2303_10250.tunerLyapunov_trajectory_antitone`,
  `Papers.arxiv_2303_10250.tunerTrajectory_errNormSq_le_init`,
  `Papers.arxiv_2303_10250.tunerTrajectory_memℓp_infty`.
* `Papers.arxiv_2303_10250.tunerErrorMap`,
  `Papers.arxiv_2303_10250.tunerError_isDiscreteNonautonomousUGESUniform`,
  `Papers.arxiv_2303_10250.tunerError_isDiscreteNonautonomousUGES`,
  `Papers.arxiv_2303_10250.tunerTrajectory_lyapunov_exp_decay`,
  `Papers.arxiv_2303_10250.tunerTrajectory_error_exp_decay`,
  `Papers.arxiv_2303_10250.theoremFourOne_main`.
* `Papers.arxiv_2303_10250.tunerTrajectory_zero_regressor_lyapunov_decay`,
  `Papers.arxiv_2303_10250.fMaxInv_neg_of_isAdmissibleHyperparams`,
  `Papers.arxiv_2303_10250.exists_theoremFourOne_main_nonvacuous`,
  `Papers.arxiv_2303_10250.exists_theoremFourOne_literal_exp_bound_counterexample`.

## Source correspondence

`main.tex` (compiled lines 235–409):
* Theorem 4.1(i) (`\label{theo:1}`, lines 274–277, 385): `tunerLyapunov_trajectory_antitone`,
  `tunerTrajectory_errNormSq_le_init`, `tunerTrajectory_memℓp_infty`.
* Theorem 4.1(ii) (`\label{theo:1}`, lines 274–277, 386–392): `tunerErrorMap`,
  `tunerError_isDiscreteNonautonomousUGESUniform`, `tunerError_isDiscreteNonautonomousUGES`,
  `tunerTrajectory_lyapunov_exp_decay`, `tunerTrajectory_error_exp_decay`, `theoremFourOne_main`,
  `exists_theoremFourOne_main_nonvacuous`.
* Lemma 4.1 / Theorem 4.1 parameter compatibility (lines 235–238, 274–277):
  `fMaxInv_neg_of_isAdmissibleHyperparams`.
* Remark 4.4 (lines 406–408): `tunerTrajectory_zero_regressor_lyapunov_decay`.

## Formalization Notes

* Section 4 (`Lemma 4.1` and `Theorem 4.1`, lines 235–238, 274–277): in any positive dimension,
  `IsAdmissibleHyperparams` forces `η > 2 κ` while `IsPersistentlyExciting` forces
  `ε₁ ≤ ΔT * sup_i ‖φ_i‖²`, so `fMaxInv < 0` (`fMaxInv_neg_of_isAdmissibleHyperparams`).
  `theoremFourOne_main` therefore assumes uniform two-sided Loewner gain bounds
  `Fmin • I ≤ F_k ≤ Fmax • I` (`0 < Fmin`, `0 < Fmax`) directly, witnessed on `ℝ²` by
  `exists_theoremFourOne_main_nonvacuous`.
* Section 4 (Theorem 4.1(ii), line 276): the literal inequality
  `‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖² ≤ exp(-μ k) V_0` omits the upper gain factor `F_{\max}` on the
  right-hand side (coming from `F_{\max}^{-1} (‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖²) ≤ V_k`) and the
  lower gain factor `F_{\min}` in the decay exponent `μ_{\mathrm{eff}} F_{\min}` (coming from
  `ΔV_k ≤ -μ_{\mathrm{eff}} F_{\min} V_k`). `exists_theoremFourOne_literal_exp_bound_counterexample`
  exhibits a concrete counterexample to the unscaled inequality at `k = 0` when `F_0 = 100 • I`,
  and `tunerTrajectory_error_exp_decay` proves the sharp scaled bound.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_10250

/-! ### 1. Monotonicity of `V_k` and `ℓ_∞` Boundedness (`Theorem 4.1(i)`) -/

section Boundedness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Monotonic nonincrease of the Lyapunov sequence `V_k = V(F_{k-1}, ϑ_k, θ_k)` along any
trajectory of the high-order tuner under `IsAdmissibleHyperparams` and `F_k ≤ Fmax • I`. -/
theorem tunerLyapunov_trajectory_antitone {lmd κ β η Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) :
    Antitone (fun k : ℕ ↦
      tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le h.1
  have hκ_pos : 0 < κ := h.2.1
  have hκη : κ ≤ η := h.kappa_lt_eta.le
  have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
    gainMatrixHist_posDef hlmd_pos hκ_pos.le hκη φ hF₀ k
  let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
  have hstep := tunerLyapunov_sub_le_neg_mu h hFmax (φ k) θStar hFk (hFle k) st.1 st.2
  dsimp only at hstep
  have hμ_nn : 0 ≤ lyapunovDecayRateEff lmd κ β η Fmax := lyapunovDecayRateEff_nonneg h hFmax
  have hsq_nn : 0 ≤ ‖st.1 - θStar‖ ^ 2 + ‖st.2 - st.1‖ ^ 2 := by positivity
  have hnonpos :
      -lyapunovDecayRateEff lmd κ β η Fmax *
        (‖st.1 - θStar‖ ^ 2 + ‖st.2 - st.1‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ_nn) hsq_nn
  change tunerLyapunov (gainMatrixStep lmd κ η (φ k) (gainMatrixHist lmd κ η φ F₀ k)) θStar
      (tunerStep lmd κ β η (φ k) θStar (gainMatrixHist lmd κ η φ F₀ k) st.1 st.2).1
      (tunerStep lmd κ β η (φ k) θStar (gainMatrixHist lmd κ η φ F₀ k) st.1 st.2).2 ≤
    tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar st.1 st.2
  linarith

/-- Uniform norm-squared bound `‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖² ≤ Fmax * V_0` for all `k ≥ 0`. -/
theorem tunerTrajectory_errNormSq_le_init {lmd κ β η Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    ‖st.1 - θStar‖ ^ 2 + ‖st.2 - st.1‖ ^ 2 ≤
      Fmax * tunerLyapunov F₀ θStar ϑ₀ θ₀ := by
  dsimp only
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le h.1
  have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
    gainMatrixHist_posDef hlmd_pos h.2.1.le h.kappa_lt_eta.le φ hF₀ k
  have hlow := fMaxInv_mul_errNormSq_le_tunerLyapunov hFk hFmax (hFle k) θStar
    (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1
    (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2
  have hant := tunerLyapunov_trajectory_antitone h hFmax φ θStar hF₀ hFle ϑ₀ θ₀ (Nat.zero_le k)
  simp only [gainMatrixHist_zero, tunerTrajectory_zero] at hant
  have h1 : Fmax⁻¹ *
      (‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ^ 2 +
        ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ^ 2) ≤
      tunerLyapunov F₀ θStar ϑ₀ θ₀ := hlow.trans hant
  calc ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ^ 2 +
        ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ^ 2
      = Fmax * (Fmax⁻¹ *
          (‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ^ 2 +
            ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
              (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ^ 2)) := by
        field_simp [hFmax.ne']
    _ ≤ Fmax * tunerLyapunov F₀ θStar ϑ₀ θ₀ := mul_le_mul_of_nonneg_left h1 hFmax.le

/-- **Theorem 4.1(i)**: under `IsAdmissibleHyperparams` and uniform gain upper bound
`F_k ≤ Fmax • I`, the error sequences `k ↦ ϑ_k - θ*`, `k ↦ θ_k - ϑ_k`, and `k ↦ θ_k - θ*`
belong to `ℓ_∞` (`Memℓp ... ∞`). -/
theorem tunerTrajectory_memℓp_infty {lmd κ β η Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) :
    Memℓp (fun k : ℕ ↦ (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar) ∞ ∧
    Memℓp (fun k : ℕ ↦
      (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) ∞ ∧
    Memℓp (fun k : ℕ ↦ (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 - θStar) ∞ := by
  let B : ℝ := √(max 0 (Fmax * tunerLyapunov F₀ θStar ϑ₀ θ₀))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hbound_sq : ∀ k : ℕ,
      ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ^ 2 +
        ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ^ 2 ≤ B ^ 2 := by
    intro k
    rw [Real.sq_sqrt (le_max_left _ _)]
    exact (tunerTrajectory_errNormSq_le_init h hFmax φ θStar hF₀ hFle ϑ₀ θ₀ k).trans
      (le_max_right _ _)
  have hb1 : ∀ k : ℕ, ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ≤ B := by
    intro k
    have hsq : ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [sq_nonneg ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖, hbound_sq k]
    exact le_of_sq_le_sq hsq hB_nn
  have hb2 : ∀ k : ℕ,
      ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ≤ B := by
    intro k
    have hsq : ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [sq_nonneg ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖, hbound_sq k]
    exact le_of_sq_le_sq hsq hB_nn
  have hb3 : ∀ k : ℕ, ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 - θStar‖ ≤ B + B := by
    intro k
    have hsplit : (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 - θStar =
        ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) +
        ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (hb2 k) (hb1 k))
  exact ⟨(memℓp_infty_iff_sup _).mpr ⟨B, hb1⟩,
    (memℓp_infty_iff_sup _).mpr ⟨B, hb2⟩,
    (memℓp_infty_iff_sup _).mpr ⟨B + B, hb3⟩⟩

end Boundedness

/-! ### 2. Global Uniform Exponential Stability and `Theorem 4.1(ii)` -/

section ErrorMap

variable {ι : Type*} [Fintype ι]

/-- Nonautonomous error-state transition map `(e₁, e₂) ↦ (e₁⁺, e₂⁺)` at time `k`, where
`e₁ = ϑ_k - θ*` and `e₂ = θ_k - ϑ_k`. -/
noncomputable def tunerErrorMap (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (F₀ : Matrix ι ι ℝ) (k : ℕ)
    (e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let H := gainMatrixHist lmd κ η φ F₀ k
  let st := tunerStep lmd κ β η (φ k) 0 H e.1 (e.1 + e.2)
  (st.1, st.2 - st.1)

/-- Translation invariance of `tunerStep`: `(ϑ_k - θ*, θ_k - ϑ_k)` evolves along
`Dynamics.nonautonomousOrbit (tunerErrorMap lmd κ β η φ F₀) 0`. -/
theorem tunerTrajectory_error_eq_nonautonomousOrbit (lmd κ β η : ℝ)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ)
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    (st.1 - θStar, st.2 - st.1) =
      Dynamics.nonautonomousOrbit (tunerErrorMap lmd κ β η φ F₀) 0
        (ϑ₀ - θStar, θ₀ - ϑ₀) k := by
  induction k with
  | zero =>
    simp [tunerTrajectory_zero]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Dynamics.nonautonomousOrbit_succ, Nat.zero_add, ← ih]
    set st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    set H := gainMatrixHist lmd κ η φ F₀ k
    have hsum : (st.1 - θStar) + (st.2 - st.1) = st.2 - θStar := by abel
    have hstep1 :
        (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).1 - θStar =
          (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar) ((st.1 - θStar) + (st.2 - st.1))).1 := by
      rw [tunerStep_fst, tunerStep_fst, hsum]
      have harg : (st.2 - θStar) - β • ((st.2 - θStar) - (st.1 - θStar)) - 0 =
          (st.2 - β • (st.2 - st.1)) - θStar := by
        simp only [sub_zero, smul_sub]
        abel
      rw [harg]
      abel
    have hsnd :
        (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).2 - θStar =
          (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar) ((st.1 - θStar) + (st.2 - st.1))).2 := by
      rw [tunerStep_snd, tunerStep_snd, hsum]
      simp only [smul_sub]
      abel
    have hstep2 :
        (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).2 -
          (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).1 =
        (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar) ((st.1 - θStar) + (st.2 - st.1))).2 -
          (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar) ((st.1 - θStar) + (st.2 - st.1))).1 := by
      calc (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).2 -
              (tunerStep lmd κ β η (φ k) θStar H st.1 st.2).1
          = ((tunerStep lmd κ β η (φ k) θStar H st.1 st.2).2 - θStar) -
              ((tunerStep lmd κ β η (φ k) θStar H st.1 st.2).1 - θStar) := by abel
        _ = (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar) ((st.1 - θStar) + (st.2 - st.1))).2 -
              (tunerStep lmd κ β η (φ k) 0 H (st.1 - θStar)
                ((st.1 - θStar) + (st.2 - st.1))).1 := by
            rw [hsnd, hstep1]
    exact Prod.ext hstep1 hstep2

end ErrorMap

section ExponentialStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform global exponential stability (uniform in initial time `k₀`) of the nonautonomous
error dynamics `tunerErrorMap` via the quadratic nonautonomous Lyapunov criterion
`Dynamics.isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov`. -/
theorem tunerError_isDiscreteNonautonomousUGESUniform {lmd κ β η Fmin Fmax : ℝ}
    (hlmd : 1 < lmd) (h : IsAdmissibleHyperparams lmd κ β η)
    (hη_strict : β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η)
    (hFmin : 0 < Fmin) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFge : ∀ k : ℕ, Fmin • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ)) :
    Dynamics.IsDiscreteNonautonomousUGESUniform (tunerErrorMap lmd κ β η φ F₀) := by
  let V : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ :=
    fun k e ↦ tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) 0 e.1 (e.1 + e.2)
  have hα : 0 < Fmax⁻¹ := inv_pos.mpr hFmax
  have hβ : 0 < 2 * Fmin⁻¹ := mul_pos zero_lt_two (inv_pos.mpr hFmin)
  have hγ : 0 < lyapunovDecayRateEff lmd κ β η Fmax :=
    lyapunovDecayRateEff_pos hlmd h hη_strict hFmax
  have hnorm_le_sum : ∀ e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ‖e‖ ^ 2 ≤ ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 := by
    intro e
    rw [Prod.norm_def]
    rcases le_total ‖e.1‖ ‖e.2‖ with hle | hle
    · rw [max_eq_right hle]
      nlinarith [sq_nonneg ‖e.1‖]
    · rw [max_eq_left hle]
      nlinarith [sq_nonneg ‖e.2‖]
  have hlo : ∀ (k : ℕ) (e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι), Fmax⁻¹ * ‖e‖ ^ 2 ≤ V k e := by
    intro k e
    have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
      gainMatrixHist_posDef (zero_lt_one.trans hlmd) h.2.1.le h.kappa_lt_eta.le φ hF₀ k
    have hlow := fMaxInv_mul_errNormSq_le_tunerLyapunov hFk hFmax (hFle k) 0 e.1 (e.1 + e.2)
    simp only [sub_zero, add_sub_cancel_left] at hlow
    exact (mul_le_mul_of_nonneg_left (hnorm_le_sum e) hα.le).trans hlow
  have hhi : ∀ (k : ℕ) (e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      V k e ≤ (2 * Fmin⁻¹) * ‖e‖ ^ 2 := by
    intro k e
    have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
      gainMatrixHist_posDef (zero_lt_one.trans hlmd) h.2.1.le h.kappa_lt_eta.le φ hF₀ k
    have hup := tunerLyapunov_le_fMinInv_mul_errNormSq hFk hFmin (hFge k) 0 e.1 (e.1 + e.2)
    simp only [sub_zero, add_sub_cancel_left] at hup
    have hnorm : ‖e.1‖ ^ 2 + ‖e.2‖ ^ 2 ≤ 2 * ‖e‖ ^ 2 := by
      have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
      have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
      have hs1 : ‖e.1‖ ^ 2 ≤ ‖e‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg e.1]) h1
      have hs2 : ‖e.2‖ ^ 2 ≤ ‖e‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg e.2]) h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hFmin).le
    linarith
  have hdec : ∀ (k : ℕ) (e : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      V (k + 1) (tunerErrorMap lmd κ β η φ F₀ k e) - V k e ≤
        -lyapunovDecayRateEff lmd κ β η Fmax * ‖e‖ ^ 2 := by
    intro k e
    have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
      gainMatrixHist_posDef (zero_lt_one.trans hlmd) h.2.1.le h.kappa_lt_eta.le φ hF₀ k
    have hstep := tunerLyapunov_sub_le_neg_mu h hFmax (φ k) 0 hFk (hFle k) e.1 (e.1 + e.2)
    simp only [sub_zero, add_sub_cancel_left] at hstep
    have hmul :
        -lyapunovDecayRateEff lmd κ β η Fmax * (‖e.1‖ ^ 2 + ‖e.2‖ ^ 2) ≤
          -lyapunovDecayRateEff lmd κ β η Fmax * ‖e‖ ^ 2 :=
      mul_le_mul_of_nonpos_left (hnorm_le_sum e) (neg_nonpos.mpr hγ.le)
    have hv_next :
        V (k + 1) (tunerErrorMap lmd κ β η φ F₀ k e) =
          tunerLyapunov (gainMatrixStep lmd κ η (φ k) (gainMatrixHist lmd κ η φ F₀ k)) 0
            (tunerStep lmd κ β η (φ k) 0 (gainMatrixHist lmd κ η φ F₀ k) e.1 (e.1 + e.2)).1
            (tunerStep lmd κ β η (φ k) 0 (gainMatrixHist lmd κ η φ F₀ k) e.1 (e.1 + e.2)).2 := by
      dsimp only [V, tunerErrorMap, gainMatrixHist_succ]
      rw [add_sub_cancel]
    rw [hv_next]
    exact hstep.trans hmul
  exact Dynamics.isDiscreteNonautonomousUGESUniform_of_quadraticLyapunov hα hβ hγ hlo hhi hdec

/-- Zero-start uniform global exponential stability (`Dynamics.IsDiscreteNonautonomousUGES`) of
the nonautonomous error dynamics `tunerErrorMap`. -/
theorem tunerError_isDiscreteNonautonomousUGES {lmd κ β η Fmin Fmax : ℝ}
    (hlmd : 1 < lmd) (h : IsAdmissibleHyperparams lmd κ β η)
    (hη_strict : β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η)
    (hFmin : 0 < Fmin) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFge : ∀ k : ℕ, Fmin • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ)) :
    Dynamics.IsDiscreteNonautonomousUGES (tunerErrorMap lmd κ β η φ F₀) :=
  (tunerError_isDiscreteNonautonomousUGESUniform hlmd h hη_strict hFmin hFmax φ hF₀
    hFge hFle).isDiscreteNonautonomousUGES

/-- Exponential decay of the Lyapunov sequence `V_k ≤ exp(-(μ_{\mathrm{eff}} * Fmin) * k) * V_0`
along any trajectory under `IsAdmissibleHyperparams` and two-sided gain bounds
`Fmin • I ≤ F_k ≤ Fmax • I`. -/
theorem tunerTrajectory_lyapunov_exp_decay {lmd κ β η Fmin Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmin : 0 < Fmin) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFge : ∀ k : ℕ, Fmin • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let μEff := lyapunovDecayRateEff lmd κ β η Fmax
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar st.1 st.2 ≤
      Real.exp (-(μEff * Fmin) * (k : ℝ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀ := by
  dsimp only
  set μEff : ℝ := lyapunovDecayRateEff lmd κ β η Fmax
  have hμ_nn : 0 ≤ μEff := lyapunovDecayRateEff_nonneg h hFmax
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le h.1
  have hV_nonneg : ∀ m : ℕ,
      0 ≤ tunerLyapunov (gainMatrixHist lmd κ η φ F₀ m) θStar
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).1
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).2 := by
    intro m
    have hFm : (gainMatrixHist lmd κ η φ F₀ m).PosDef :=
      gainMatrixHist_posDef hlmd_pos h.2.1.le h.kappa_lt_eta.le φ hF₀ m
    have hlow := fMaxInv_mul_errNormSq_le_tunerLyapunov hFm hFmax (hFle m) θStar
      (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).1
      (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).2
    have hpos : 0 ≤ Fmax⁻¹ *
        (‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).1 - θStar‖ ^ 2 +
          ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).2 -
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).1‖ ^ 2) := by positivity
    exact hpos.trans hlow
  have hstep_fac : ∀ m : ℕ,
      tunerLyapunov (gainMatrixHist lmd κ η φ F₀ (m + 1)) θStar
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (m + 1)).1
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (m + 1)).2 ≤
      Real.exp (-(μEff * Fmin)) *
        tunerLyapunov (gainMatrixHist lmd κ η φ F₀ m) θStar
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).1
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m).2 := by
    intro m
    have hFm : (gainMatrixHist lmd κ η φ F₀ m).PosDef :=
      gainMatrixHist_posDef hlmd_pos h.2.1.le h.kappa_lt_eta.le φ hF₀ m
    set stm := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ m
    have hdesc := tunerLyapunov_sub_le_neg_mu h hFmax (φ m) θStar hFm (hFle m) stm.1 stm.2
    dsimp only at hdesc
    have hup := tunerLyapunov_le_fMinInv_mul_errNormSq hFm hFmin (hFge m) θStar stm.1 stm.2
    have hnorm_ge : Fmin * tunerLyapunov (gainMatrixHist lmd κ η φ F₀ m) θStar stm.1 stm.2 ≤
        ‖stm.1 - θStar‖ ^ 2 + ‖stm.2 - stm.1‖ ^ 2 := by
      calc Fmin * tunerLyapunov (gainMatrixHist lmd κ η φ F₀ m) θStar stm.1 stm.2
          ≤ Fmin * (Fmin⁻¹ * (‖stm.1 - θStar‖ ^ 2 + ‖stm.2 - stm.1‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hup hFmin.le
        _ = ‖stm.1 - θStar‖ ^ 2 + ‖stm.2 - stm.1‖ ^ 2 := by field_simp [hFmin.ne']
    have hdesc_V :
        tunerLyapunov (gainMatrixHist lmd κ η φ F₀ (m + 1)) θStar
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (m + 1)).1
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (m + 1)).2 ≤
          (1 - μEff * Fmin) * tunerLyapunov (gainMatrixHist lmd κ η φ F₀ m) θStar stm.1 stm.2 := by
      change tunerLyapunov (gainMatrixStep lmd κ η (φ m) (gainMatrixHist lmd κ η φ F₀ m)) θStar
          (tunerStep lmd κ β η (φ m) θStar (gainMatrixHist lmd κ η φ F₀ m) stm.1 stm.2).1
          (tunerStep lmd κ β η (φ m) θStar (gainMatrixHist lmd κ η φ F₀ m) stm.1 stm.2).2 ≤ _
      nlinarith
    have hexp_ge : 1 - μEff * Fmin ≤ Real.exp (-(μEff * Fmin)) := by
      linarith [Real.add_one_le_exp (-(μEff * Fmin))]
    exact hdesc_V.trans (mul_le_mul_of_nonneg_right hexp_ge (hV_nonneg m))
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc tunerLyapunov (gainMatrixHist lmd κ η φ F₀ (k + 1)) θStar
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).1
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).2
        ≤ Real.exp (-(μEff * Fmin)) *
            tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar
              (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1
              (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 := hstep_fac k
      _ ≤ Real.exp (-(μEff * Fmin)) *
            (Real.exp (-(μEff * Fmin) * (k : ℝ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (-(μEff * Fmin) * ((k + 1 : ℕ) : ℝ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- **Theorem 4.1(ii) (sharp scaled exponential error bound)**:
`‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖² ≤ Fmax * exp(-(μ_{\mathrm{eff}} * Fmin) * k) * V_0`. -/
theorem tunerTrajectory_error_exp_decay {lmd κ β η Fmin Fmax : ℝ}
    (h : IsAdmissibleHyperparams lmd κ β η) (hFmin : 0 < Fmin) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) (θStar : EuclideanSpace ℝ ι)
    {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFge : ∀ k : ℕ, Fmin • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    let μEff := lyapunovDecayRateEff lmd κ β η Fmax
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    ‖st.1 - θStar‖ ^ 2 + ‖st.2 - st.1‖ ^ 2 ≤
      Fmax * Real.exp (-(μEff * Fmin) * (k : ℝ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀ := by
  dsimp only
  have hlmd_pos : 0 < lmd := zero_lt_one.trans_le h.1
  have hFk : (gainMatrixHist lmd κ η φ F₀ k).PosDef :=
    gainMatrixHist_posDef hlmd_pos h.2.1.le h.kappa_lt_eta.le φ hF₀ k
  set stk := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
  have hlow := fMaxInv_mul_errNormSq_le_tunerLyapunov hFk hFmax (hFle k) θStar stk.1 stk.2
  have hdec := tunerTrajectory_lyapunov_exp_decay h hFmin hFmax φ θStar hF₀ hFge hFle ϑ₀ θ₀ k
  dsimp only at hdec
  have h1 : Fmax⁻¹ * (‖stk.1 - θStar‖ ^ 2 + ‖stk.2 - stk.1‖ ^ 2) ≤
      Real.exp (-(lyapunovDecayRateEff lmd κ β η Fmax * Fmin) * (k : ℝ)) *
        tunerLyapunov F₀ θStar ϑ₀ θ₀ := hlow.trans hdec
  calc ‖stk.1 - θStar‖ ^ 2 + ‖stk.2 - stk.1‖ ^ 2
      = Fmax * (Fmax⁻¹ * (‖stk.1 - θStar‖ ^ 2 + ‖stk.2 - stk.1‖ ^ 2)) := by
        field_simp [hFmax.ne']
    _ ≤ Fmax * (Real.exp (-(lyapunovDecayRateEff lmd κ β η Fmax * Fmin) * (k : ℝ)) *
          tunerLyapunov F₀ θStar ϑ₀ θ₀) := mul_le_mul_of_nonneg_left h1 hFmax.le
    _ = Fmax * Real.exp (-(lyapunovDecayRateEff lmd κ β η Fmax * Fmin) * (k : ℝ)) *
          tunerLyapunov F₀ θStar ϑ₀ θ₀ := by ring

/-- **Theorem 4.1 (complete end-to-end convergence statement)**:
under `1 < λ`, admissible hyperparameters `IsAdmissibleHyperparams λ κ β η`, and uniform
two-sided gain bounds `Fmin • I ≤ F_k ≤ Fmax • I` (`0 < Fmin`, `0 < Fmax`):
(i) `ϑ_k - θ* ∈ ℓ_∞`, `θ_k - ϑ_k ∈ ℓ_∞`, and `θ_k - θ* ∈ ℓ_∞`;
(ii) `‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖² ≤ Fmax * exp(-(μ_{\mathrm{eff}} * Fmin) * k) * V_0` for all `k`;
(iii) when `β = 1 ∨ max (etaThresholdOne λ κ) (etaThresholdTwo λ β) < η`, the nonautonomous error
dynamics is globally uniformly exponentially stable (`Dynamics.IsDiscreteNonautonomousUGESUniform`),
every error sequence lies in `ℓ_p` (`Memℓp ... p`) for all `1 ≤ p`, and `‖ϑ_k - θ*‖ → 0`,
`‖θ_k - θ*‖ → 0`. -/
theorem theoremFourOne_main {lmd κ β η Fmin Fmax : ℝ}
    (hlmd : 1 < lmd) (h : IsAdmissibleHyperparams lmd κ β η)
    (hη_strict : β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η)
    (hFmin : 0 < Fmin) (hFmax : 0 < Fmax)
    (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (hFge : ∀ k : ℕ, Fmin • (1 : Matrix ι ι ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k)
    (hFle : ∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix ι ι ℝ))
    (θStar ϑ₀ θ₀ : EuclideanSpace ℝ ι) :
    let μEff := lyapunovDecayRateEff lmd κ β η Fmax
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀
    (Memℓp (fun k ↦ (st k).1 - θStar) ∞ ∧
     Memℓp (fun k ↦ (st k).2 - (st k).1) ∞ ∧
     Memℓp (fun k ↦ (st k).2 - θStar) ∞) ∧
    (∀ k : ℕ, ‖(st k).1 - θStar‖ ^ 2 + ‖(st k).2 - (st k).1‖ ^ 2 ≤
      Fmax * Real.exp (-(μEff * Fmin) * (k : ℝ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀) ∧
    Dynamics.IsDiscreteNonautonomousUGESUniform (tunerErrorMap lmd κ β η φ F₀) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p →
      Memℓp (fun k ↦ (st k).1 - θStar) p ∧ Memℓp (fun k ↦ (st k).2 - θStar) p) ∧
    Tendsto (fun k : ℕ ↦ ‖(st k).1 - θStar‖) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ ‖(st k).2 - θStar‖) atTop (𝓝 0) := by
  dsimp only
  have huges := tunerError_isDiscreteNonautonomousUGESUniform hlmd h hη_strict hFmin hFmax
    φ hF₀ hFge hFle
  have horb := tunerTrajectory_error_eq_nonautonomousOrbit lmd κ β η φ θStar F₀ ϑ₀ θ₀
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ := huges
  have hexp_pair : ∀ k : ℕ,
      ‖((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar,
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1)‖ ≤
        (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖) * Real.exp (-c₂⁻¹ * (k : ℝ)) := by
    intro k
    rw [horb k]
    exact hbound 0 (ϑ₀ - θStar, θ₀ - ϑ₀) k
  have hc₂_pos : 0 < c₂ := zero_lt_one.trans hc₂
  have hC_nn : 0 ≤ c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖ := mul_nonneg hc₁.le (norm_nonneg _)
  have hexp1 : ∀ k : ℕ,
      ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ ≤
        (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖) * Real.exp (-c₂⁻¹ * (k : ℝ)) :=
    fun k ↦ (norm_fst_le _).trans (hexp_pair k)
  have hexp2 : ∀ k : ℕ,
      ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 - θStar‖ ≤
        (2 * (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖)) * Real.exp (-c₂⁻¹ * (k : ℝ)) := by
    intro k
    have hsplit : (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 - θStar =
        ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) +
        ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar) := by abel
    have hn2 : ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ ≤
        (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖) * Real.exp (-c₂⁻¹ * (k : ℝ)) :=
      (norm_snd_le _).trans (hexp_pair k)
    rw [hsplit]
    calc ‖((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) +
          ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar)‖
        ≤ ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
            (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1‖ +
          ‖(tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar‖ := norm_add_le _ _
      _ ≤ (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖) * Real.exp (-c₂⁻¹ * (k : ℝ)) +
            (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖) * Real.exp (-c₂⁻¹ * (k : ℝ)) := add_le_add hn2 (hexp1 k)
      _ = (2 * (c₁ * ‖(ϑ₀ - θStar, θ₀ - ϑ₀)‖)) * Real.exp (-c₂⁻¹ * (k : ℝ)) := by ring
  refine ⟨tunerTrajectory_memℓp_infty h hFmax φ θStar hF₀ hFle ϑ₀ θ₀,
    tunerTrajectory_error_exp_decay h hFmin hFmax φ θStar hF₀ hFge hFle ϑ₀ θ₀,
    ⟨c₁, hc₁, c₂, hc₂, hbound⟩,
    fun p hp ↦ ⟨(Dynamics.memℓp_of_exp_decay hc₂_pos hC_nn hexp1 hp).1,
      (Dynamics.memℓp_of_exp_decay hc₂_pos (by positivity) hexp2 hp).1⟩,
    Dynamics.tendsto_norm_of_exp_decay hc₂_pos hexp1,
    Dynamics.tendsto_norm_of_exp_decay hc₂_pos hexp2⟩

end ExponentialStability

/-! ### 3. Zero-Excitation Behavior, Incompatibility Proof, Non-Vacuity & Counterexample -/

section ZeroExcitationAndCounterexample

/-- **Incompatibility of Lemma 4.1 (`0 < fMaxInv`) and Theorem 4.1 (`IsAdmissibleHyperparams`)**:
on any nonempty index type `ι`, under `1 < λ`, `IsAdmissibleHyperparams λ κ β η`, and
`IsPersistentlyExciting φ ΔT ε₁ ε₂`, one always has `2 * κ < η` and
`ε₁ ≤ ΔT * sup_i ‖φ_i‖²`, forcing `fMaxInv λ κ η ε₁ (sup_i ‖φ_i‖²) ΔT < 0`. -/
theorem fMaxInv_neg_of_isAdmissibleHyperparams {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lmd κ β η ε₁ ε₂ : ℝ} {ΔT : ℕ} (hlmd : 1 < lmd) (h : IsAdmissibleHyperparams lmd κ β η)
    {φ : ℕ → EuclideanSpace ℝ ι} (hpe : IsPersistentlyExciting φ ΔT ε₁ ε₂) :
    fMaxInv lmd κ η ε₁ (sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)) ΔT < 0 := by
  set M : ℝ := sSup (Set.range fun i ↦ ‖φ i‖ ^ 2)
  have hM_pos : 0 < M := hpe.supNormSq_pos
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hκ : 0 < κ := h.2.1
  have hκ2 : κ < 2 * lmd := h.2.2.1
  have hη1 : etaThresholdOne lmd κ ≤ η := (le_max_left _ _).trans h.2.2.2.2.2
  have hden : 0 < 2 * lmd - κ := sub_pos.mpr hκ2
  have hsq : (2 * lmd - κ) ^ 2 < 5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2 := by
    have hid : 5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2 = (2 * lmd - κ) ^ 2 + 4 * κ ^ 2 := by ring
    linarith [sq_pos_of_pos hκ]
  have hsqrt : 2 * lmd - κ < Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2) := by
    rw [← Real.sqrt_sq hden.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have h2κ_lt_η : 2 * κ < η := by
    have hth :
        lmd * (κ + 2 * lmd) + lmd * Real.sqrt (5 * κ ^ 2 - 4 * lmd * κ + 4 * lmd ^ 2) ≤
          η * (2 * lmd - κ) := by
      rw [← div_le_iff₀ hden, ← etaThresholdOne_def]
      exact hη1
    have hquad : 2 * κ * (2 * lmd - κ) < lmd * (κ + 2 * lmd) + lmd * (2 * lmd - κ) := by
      have hid :
          lmd * (κ + 2 * lmd) + lmd * (2 * lmd - κ) - 2 * κ * (2 * lmd - κ) =
            (2 * lmd - κ) ^ 2 + κ ^ 2 := by ring
      nlinarith [sq_pos_of_pos hden, sq_pos_of_pos hκ]
    have hmul : 2 * κ * (2 * lmd - κ) < η * (2 * lmd - κ) := by nlinarith
    exact lt_of_mul_lt_mul_right hmul hden.le
  have hκ_lt_sub : κ < η - κ := by linarith
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε₁_le : ε₁ ≤ (ΔT : ℝ) * M := by
    have hcm := hpe.card_mul_le
    nlinarith [hpe.2.1]
  have hΔT_pos : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr hpe.1
  have hpow_gt : 1 < lmd ^ ΔT := one_lt_pow₀ hlmd hpe.1.ne'
  have hpow_ge : (ΔT : ℝ) * (lmd - 1) ≤ lmd ^ ΔT - 1 := by
    have hsum : (ΔT : ℝ) ≤ ∑ j ∈ Finset.range ΔT, lmd ^ j := by
      calc (ΔT : ℝ) = ∑ _j ∈ Finset.range ΔT, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range ΔT, lmd ^ j :=
            Finset.sum_le_sum fun j _ ↦ one_le_pow₀ hlmd.le
    rw [geom_sum_eq hlmd.ne' ΔT, le_div_iff₀ (sub_pos.mpr hlmd)] at hsum
    exact hsum
  have hden_gt : (ΔT : ℝ) * (lmd - 1) < lmd * (lmd ^ ΔT - 1) := by
    have h1 : lmd ^ ΔT - 1 < lmd * (lmd ^ ΔT - 1) :=
      lt_mul_of_one_lt_left (sub_pos.mpr hpow_gt) hlmd
    exact hpow_ge.trans_lt h1
  have hden_pos : 0 < lmd * (lmd ^ ΔT - 1) := mul_pos hlmd_pos (sub_pos.mpr hpow_gt)
  have hfrac_lt : (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) < 1 / (ΔT : ℝ) := by
    rw [div_lt_div_iff₀ hden_pos hΔT_pos]
    linarith
  have hterm1 : κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) < κ * M := by
    have h1 : κ * ε₁ * (lmd - 1) / (lmd * (lmd ^ ΔT - 1)) < κ * ε₁ * (1 / (ΔT : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hfrac_lt (mul_pos hκ hpe.2.1)
    have h2 : κ * ε₁ * (1 / (ΔT : ℝ)) ≤ κ * M := by
      rw [mul_one_div, div_le_iff₀ hΔT_pos]
      nlinarith
    exact h1.trans_le h2
  rw [fMaxInv_def]
  have hterm2 : κ * M < (η - κ) * M := mul_lt_mul_of_pos_right hκ_lt_sub hM_pos
  linarith

private def isDiagBoundedTwo (M : Matrix (Fin 2) (Fin 2) ℝ) (lo hi : ℝ) : Prop :=
  M 0 1 = 0 ∧ M 1 0 = 0 ∧ lo ≤ M 0 0 ∧ M 0 0 ≤ hi ∧ lo ≤ M 1 1 ∧ M 1 1 ≤ hi

private lemma isDiagBoundedTwo_le_smul {M : Matrix (Fin 2) (Fin 2) ℝ} {lo hi : ℝ}
    (hM : isDiagBoundedTwo M lo hi) :
    lo • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M ∧ M ≤ hi • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := hM
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01, h10]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h10]
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01, h10]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma gainMatrixStep_e0_diag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : isDiagBoundedTwo M (1 / 50) 1) :
    isDiagBoundedTwo (gainMatrixStep (101 / 100) 1 8 !₂[1, 0] M) (1 / 100) (101 / 100) := by
  obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := hM
  have hnorm : tunerNormalizer 8 !₂[(1 : ℝ), 0] M = 1 + 8 * M 0 0 := by
    simp [tunerNormalizer_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
  have hd0 : 0 < 1 + 8 * M 0 0 := by linarith
  have h00_eq :
      gainMatrixStep (101 / 100) 1 8 !₂[1, 0] M 0 0 =
        (101 / 100) * M 0 0 * (1 + 7 * M 0 0) / (1 + 8 * M 0 0) := by
    simp only [gainMatrixStep_def, hnorm, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      outerSelf_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h01, h10, mul_zero, zero_mul, add_zero, smul_eq_mul]
    field_simp [hd0.ne']
    ring
  have h11_eq : gainMatrixStep (101 / 100) 1 8 !₂[1, 0] M 1 1 = (101 / 100) * M 1 1 := by
    simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h10]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h01]
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h10]
  · rw [h00_eq, le_div_iff₀ hd0]
    nlinarith [sq_nonneg (M 0 0 - 1 / 50)]
  · rw [h00_eq, div_le_iff₀ hd0]
    nlinarith [sq_nonneg (M 0 0)]
  · rw [h11_eq]
    linarith
  · rw [h11_eq]
    linarith

private lemma gainMatrixStep_e1_diag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : isDiagBoundedTwo M (1 / 100) (101 / 100)) :
    isDiagBoundedTwo (gainMatrixStep (101 / 100) 1 8 !₂[0, 1] M) (1 / 100) (10201 / 10000) := by
  obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := hM
  have hnorm : tunerNormalizer 8 !₂[(0 : ℝ), 1] M = 1 + 8 * M 1 1 := by
    simp [tunerNormalizer_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
  have hd1 : 0 < 1 + 8 * M 1 1 := by linarith
  have h00_eq : gainMatrixStep (101 / 100) 1 8 !₂[0, 1] M 0 0 = (101 / 100) * M 0 0 := by
    simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h01]
  have h11_eq :
      gainMatrixStep (101 / 100) 1 8 !₂[0, 1] M 1 1 =
        (101 / 100) * M 1 1 * (1 + 7 * M 1 1) / (1 + 8 * M 1 1) := by
    simp only [gainMatrixStep_def, hnorm, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      outerSelf_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h01, h10, mul_zero, zero_mul, zero_add, smul_eq_mul]
    field_simp [hd1.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h01]
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h10]
  · rw [h00_eq]
    linarith
  · rw [h00_eq]
    linarith
  · rw [h11_eq, le_div_iff₀ hd1]
    nlinarith [sq_nonneg (M 1 1 - 1 / 100)]
  · rw [h11_eq, div_le_iff₀ hd1]
    nlinarith [sq_nonneg (M 1 1)]

private lemma gainMatrixStep_two_cycle_diag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : isDiagBoundedTwo M (1 / 50) 1) :
    isDiagBoundedTwo
      (gainMatrixStep (101 / 100) 1 8 !₂[0, 1]
        (gainMatrixStep (101 / 100) 1 8 !₂[1, 0] M)) (1 / 50) 1 := by
  obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := hM
  set M₁ := gainMatrixStep (101 / 100) 1 8 !₂[1, 0] M
  have hM₁ : isDiagBoundedTwo M₁ (1 / 100) (101 / 100) :=
    gainMatrixStep_e0_diag ⟨h01, h10, h00l, h00u, h11l, h11u⟩
  have hM₁01 : M₁ 0 1 = 0 := hM₁.1
  have hM₁10 : M₁ 1 0 = 0 := hM₁.2.1
  have hnorm0 : tunerNormalizer 8 !₂[(1 : ℝ), 0] M = 1 + 8 * M 0 0 := by
    simp [tunerNormalizer_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
  have hd0 : 0 < 1 + 8 * M 0 0 := by linarith
  have hM₁_00 :
      M₁ 0 0 = (101 / 100) * M 0 0 * (1 + 7 * M 0 0) / (1 + 8 * M 0 0) := by
    dsimp [M₁]
    simp only [gainMatrixStep_def, hnorm0, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      outerSelf_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h01, h10, mul_zero, zero_mul, add_zero, smul_eq_mul]
    field_simp [hd0.ne']
    ring
  have hM₁_11 : M₁ 1 1 = (101 / 100) * M 1 1 := by
    dsimp [M₁]
    simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, h10]
  have hnorm1 : tunerNormalizer 8 !₂[(0 : ℝ), 1] M₁ = 1 + 8 * M₁ 1 1 := by
    simp [tunerNormalizer_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hM₁01]
  have hd1 : 0 < 1 + 8 * M₁ 1 1 := by linarith [hM₁.2.2.2.2.1]
  have h2_00 : gainMatrixStep (101 / 100) 1 8 !₂[0, 1] M₁ 0 0 = (101 / 100) * M₁ 0 0 := by
    simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, hM₁01]
  have hd1_comm : 1 + M₁ 1 1 * 8 ≠ 0 := by linarith
  have h2_11 :
      gainMatrixStep (101 / 100) 1 8 !₂[0, 1] M₁ 1 1 =
        (101 / 100) * M₁ 1 1 * (1 + 7 * M₁ 1 1) / (1 + 8 * M₁ 1 1) := by
    simp only [gainMatrixStep_def, hnorm1, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      outerSelf_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hM₁01, hM₁10, mul_zero, zero_mul, zero_add, smul_eq_mul]
    field_simp [hd1.ne', hd1_comm]
    ring
  have hd1' : 0 < 1 + 8 * ((101 / 100) * M 1 1) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, hM₁01]
  · simp [gainMatrixStep_def, Matrix.mul_apply, outerSelf_apply, Fin.sum_univ_two, hM₁10]
  · rw [h2_00, hM₁_00, mul_div_assoc', le_div_iff₀ hd0]
    nlinarith [sq_nonneg (M 0 0 - 1 / 50)]
  · rw [h2_00, hM₁_00, mul_div_assoc', div_le_iff₀ hd0]
    nlinarith [sq_nonneg (M 0 0)]
  · rw [h2_11, hM₁_11, le_div_iff₀ hd1']
    nlinarith [sq_nonneg (M 1 1 - 1 / 50)]
  · rw [h2_11, hM₁_11, div_le_iff₀ hd1']
    nlinarith [sq_nonneg (M 1 1)]

/-- **Intended-domain non-vacuity witness for `theoremFourOne_main` on `ℝ²`**:
with `λ = 101 / 100 > 1`, `κ = 1`, `β = 1`, `η = 8`, alternating unit-basis regressors
`φ_k` (`IsPersistentlyExciting φ 2 1 1`), and `F₀ = I`, all hypotheses of `theoremFourOne_main`
hold simultaneously with `Fmin = 1 / 100`, `Fmax = 2`, and `0 < μ_{\mathrm{eff}} * Fmin`. -/
theorem exists_theoremFourOne_main_nonvacuous :
    ∃ (lmd κ β η ε₁ ε₂ Fmin Fmax : ℝ) (ΔT : ℕ) (φ : ℕ → EuclideanSpace ℝ (Fin 2))
      (F₀ : Matrix (Fin 2) (Fin 2) ℝ),
      1 < lmd ∧ IsAdmissibleHyperparams lmd κ β η ∧
      (β = 1 ∨ max (etaThresholdOne lmd κ) (etaThresholdTwo lmd β) < η) ∧
      IsPersistentlyExciting φ ΔT ε₁ ε₂ ∧
      0 < Fmin ∧ 0 < Fmax ∧ F₀.PosDef ∧
      (∀ k : ℕ, Fmin • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ gainMatrixHist lmd κ η φ F₀ k) ∧
      (∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k ≤ Fmax • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      0 < lyapunovDecayRateEff lmd κ β η Fmax * Fmin := by
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ if Even n then e0 else e1
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hadm : IsAdmissibleHyperparams (101 / 100) 1 1 8 := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [etaThresholdOne_def, etaThresholdTwo_def]
    have hsqrt :
        Real.sqrt (5 * (1 : ℝ) ^ 2 - 4 * (101 / 100) * 1 + 4 * (101 / 100) ^ 2) ≤
          226 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine max_le ?_ (by norm_num)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hpe : IsPersistentlyExciting φ 2 1 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
    have hk_sub : Finset.Ico (k - 2) k = {k - 2, k - 1} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hne : k - 2 ≠ k - 1 := by omega
    have hgram : peGramSum φ k 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [peGramSum_def, hk_sub, Finset.sum_pair hne]
      have hk_eq : k - 2 = (k - 1) - 1 := by omega
      have hpar : Even (k - 2) ↔ ¬ Even (k - 1) := by
        rw [hk_eq, Nat.even_sub (by omega : 1 ≤ k - 1)]
        simp
      ext i j
      by_cases hev : Even (k - 2)
      · have hodd : ¬ Even (k - 1) := hpar.mp hev
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hodd, e0, e1]
      · have hev1 : Even (k - 1) := not_not.mp (hpar.not.mp hev)
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hev1, e0, e1]
    simp [hgram]
  have heven_diag : ∀ m : ℕ, isDiagBoundedTwo (gainMatrixHist (101 / 100) 1 8 φ F₀ (2 * m))
      (1 / 50) 1 := by
    intro m
    induction m with
    | zero =>
      simp [F₀, isDiagBoundedTwo]
      norm_num
    | succ m ih =>
      have hstep1 : φ (2 * m) = e0 := by simp [φ]
      have hstep2 : φ (2 * m + 1) = e1 := by simp [φ]
      have hrew : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [hrew, gainMatrixHist_succ, gainMatrixHist_succ, hstep2, hstep1]
      exact gainMatrixStep_two_cycle_diag ih
  have hall_diag : ∀ k : ℕ, isDiagBoundedTwo (gainMatrixHist (101 / 100) 1 8 φ F₀ k)
      (1 / 100) 2 := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m]
      obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := heven_diag m
      exact ⟨h01, h10, by linarith, by linarith, by linarith, by linarith⟩
    · rw [gainMatrixHist_succ]
      have hstep : φ (2 * m) = e0 := by simp [φ]
      rw [hstep]
      obtain ⟨h01, h10, h00l, h00u, h11l, h11u⟩ := gainMatrixStep_e0_diag (heven_diag m)
      exact ⟨h01, h10, h00l, by linarith, h11l, by linarith⟩
  refine ⟨101 / 100, 1, 1, 8, 1, 1, 1 / 100, 2, 2, φ, F₀, by norm_num, hadm, Or.inl rfl, hpe,
    by norm_num, by norm_num, Matrix.PosDef.one,
    fun k ↦ (isDiagBoundedTwo_le_smul (hall_diag k)).1,
    fun k ↦ (isDiagBoundedTwo_le_smul (hall_diag k)).2, ?_⟩
  have hμ_pos := lyapunovDecayRateEff_pos (by norm_num : (1 : ℝ) < 101 / 100) hadm (Or.inl rfl)
    (by norm_num : (0 : ℝ) < 2)
  exact mul_pos hμ_pos (by norm_num)

/-- **Remark 4.4** (`main.tex` lines 406–408): when the regressor is identically zero (`φ_k = 0`
for all `k`) and `λ > 1`, `F_k = λ^{k+1} F_0` diverges exponentially, the parameter trajectory
starting from `(ϑ_0, ϑ_0)` remains frozen at `(ϑ_0, ϑ_0)` (so `‖θ_k - θ*‖ = ‖ϑ_0 - θ*‖` does
not converge to `0` when `ϑ_0 ≠ θ*`), while `V_k = λ^{-k} V_0 → 0` exponentially. -/
theorem tunerTrajectory_zero_regressor_lyapunov_decay {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lmd : ℝ} (hlmd : 1 < lmd) (κ β η : ℝ) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (θStar ϑ₀ : EuclideanSpace ℝ ι) :
    let φ : ℕ → EuclideanSpace ℝ ι := fun _ ↦ 0
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ ϑ₀
    (∀ k : ℕ, gainMatrixHist lmd κ η φ F₀ k = (lmd ^ k) • F₀) ∧
    (∀ k : ℕ, st k = (ϑ₀, ϑ₀)) ∧
    (∀ k : ℕ, tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar (st k).1 (st k).2 =
      (lmd⁻¹) ^ k * tunerLyapunov F₀ θStar ϑ₀ ϑ₀) ∧
    Tendsto (fun k : ℕ ↦
      tunerLyapunov (gainMatrixHist lmd κ η φ F₀ k) θStar (st k).1 (st k).2) atTop (𝓝 0) := by
  dsimp only
  have hlmd_pos : 0 < lmd := zero_lt_one.trans hlmd
  have hFhist : ∀ k : ℕ, gainMatrixHist lmd κ η (fun _ ↦ 0) F₀ k = (lmd ^ k) • F₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [gainMatrixHist_succ, ih, gainMatrixStep_zero_vec, smul_smul, pow_succ']
  have htraj : ∀ k : ℕ, tunerTrajectory lmd κ β η (fun _ ↦ 0) θStar F₀ ϑ₀ ϑ₀ k = (ϑ₀, ϑ₀) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tunerTrajectory_succ, ih]
      exact Prod.ext (by simp [tunerStep_fst]) (by simp [tunerStep_snd])
  have hV : ∀ k : ℕ,
      tunerLyapunov (gainMatrixHist lmd κ η (fun _ ↦ 0) F₀ k) θStar
        (tunerTrajectory lmd κ β η (fun _ ↦ 0) θStar F₀ ϑ₀ ϑ₀ k).1
        (tunerTrajectory lmd κ β η (fun _ ↦ 0) θStar F₀ ϑ₀ ϑ₀ k).2 =
      (lmd⁻¹) ^ k * tunerLyapunov F₀ θStar ϑ₀ ϑ₀ := by
    intro k
    rw [hFhist k, htraj k, tunerLyapunov_def, tunerLyapunov_def]
    have hinv_smul : ((lmd ^ k) • F₀)⁻¹ = (lmd⁻¹) ^ k • F₀⁻¹ := by
      have hpow_ne : lmd ^ k ≠ 0 := (pow_pos hlmd_pos k).ne'
      let _ : Invertible (lmd ^ k) := invertibleOfNonzero hpow_ne
      rw [Matrix.inv_smul F₀ (lmd ^ k) ((Matrix.isUnit_iff_isUnit_det F₀).mp hF₀.isUnit),
        invOf_eq_inv, inv_pow]
    rw [hinv_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hinv_lt : lmd⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlmd
  have htend : Tendsto (fun k : ℕ ↦ (lmd⁻¹) ^ k * tunerLyapunov F₀ θStar ϑ₀ ϑ₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hlmd_pos).le hinv_lt).mul_const _
  exact ⟨hFhist, htraj, hV, htend.congr fun k ↦ (hV k).symm⟩

/-- **Counterexample to the unscaled literal exponential bound in Theorem 4.1(ii)**
(`main.tex` line 276): on `EuclideanSpace ℝ (Fin 2)` with `λ = 2`, `κ = 1`, `β = 1`, `η = 10`,
alternating basis regressors `φ_k` (`IsPersistentlyExciting φ 2 1 1`), `F₀ = 100 • I` (satisfying
`F₀ ≤ (Fmax / 2) • I` for `Fmax = 200`), `ϑ₀ = θ₀ = 0`, and `θ* = !₂[1, 0]`, the hypotheses of
Theorem 4.1 hold with `0 < μ`, yet at `k = 0` we have
`‖ϑ_0 - θ*‖² + ‖θ_0 - ϑ_0‖² = 1 > 1 / 100 = exp(-μ * 0) V_0`, refuting
`‖ϑ_k - θ*‖² + ‖θ_k - ϑ_k‖² ≤ exp(-μ k) V_0` without the `F_{\max}` scaling factor. -/
theorem exists_theoremFourOne_literal_exp_bound_counterexample :
    ∃ (lmd κ β η ε₁ ε₂ Fmax : ℝ) (ΔT : ℕ) (φ : ℕ → EuclideanSpace ℝ (Fin 2))
      (F₀ : Matrix (Fin 2) (Fin 2) ℝ) (θStar ϑ₀ θ₀ : EuclideanSpace ℝ (Fin 2)),
      1 < lmd ∧ IsAdmissibleHyperparams lmd κ β η ∧
      IsPersistentlyExciting φ ΔT ε₁ ε₂ ∧
      0 < Fmax ∧ F₀.PosDef ∧ F₀ ≤ (Fmax / lmd ^ (ΔT - 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      0 < lyapunovDecayRate lmd κ β η Fmax ∧
      let st₀ := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ 0
      let μ := lyapunovDecayRate lmd κ β η Fmax
      Real.exp (-μ * (0 : ℕ)) * tunerLyapunov F₀ θStar ϑ₀ θ₀ <
        ‖st₀.1 - θStar‖ ^ 2 + ‖st₀.2 - st₀.1‖ ^ 2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ if Even n then e0 else e1
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨2, 1, 1, 10, 1, 1, 200, 2, φ, F₀, e0, 0, 0, by norm_num,
    ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [etaThresholdOne_def, etaThresholdTwo_def]
    have hsqrt : Real.sqrt (5 * (1 : ℝ) ^ 2 - 4 * 2 * 1 + 4 * 2 ^ 2) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    refine max_le ?_ (by norm_num)
    have hnum : (2 : ℝ) * (1 + 2 * 2) + 2 * Real.sqrt (5 * 1 ^ 2 - 4 * 2 * 1 + 4 * 2 ^ 2) ≤ 18 := by
      linarith
    rw [div_le_iff₀ (by norm_num)]
    linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
    have hk_sub : Finset.Ico (k - 2) k = {k - 2, k - 1} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hne : k - 2 ≠ k - 1 := by omega
    have hgram : peGramSum φ k 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [peGramSum_def, hk_sub, Finset.sum_pair hne]
      have hk_eq : k - 2 = (k - 1) - 1 := by omega
      have hpar : Even (k - 2) ↔ ¬ Even (k - 1) := by
        rw [hk_eq, Nat.even_sub (by omega : 1 ≤ k - 1)]
        simp
      ext i j
      by_cases hev : Even (k - 2)
      · have hodd : ¬ Even (k - 1) := hpar.mp hev
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hodd, e0, e1]
      · have hev1 : Even (k - 1) := not_not.mp (hpar.not.mp hev)
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hev1, e0, e1]
    simp [hgram]
  · exact (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  · have hcoeff : (100 : ℝ) ≤ 200 / (2 : ℝ) ^ (2 - 1) := by norm_num
    rw [Matrix.le_iff]
    dsimp only [F₀]
    rw [← sub_smul]
    exact (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).smul (sub_nonneg.mpr hcoeff)
  · rw [lyapunovDecayRate_def, rateConstOne_def, rateConstTwo_def]
    norm_num
  · dsimp only
    rw [tunerTrajectory_zero]
    have hV0 : tunerLyapunov F₀ e0 0 0 = (1 : ℝ) / 100 := by
      rw [tunerLyapunov_def]
      have hF0_inv : F₀⁻¹ = ((100 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        dsimp only [F₀]
        let _ : Invertible (100 : ℝ) := invertibleOfNonzero (by norm_num)
        rw [Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (100 : ℝ) (by simp),
          invOf_eq_inv, inv_one]
      rw [hF0_inv]
      simp [e0, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hV0]
    simp [e0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num

end ZeroExcitationAndCounterexample

end Papers.arxiv_2303_10250
