module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import Papers.arxiv_2307_07039.InfiniteHorizon

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Topology.Instances.Matrix

/-!
# Infinite-Horizon LQT Policy Evaluation and Kleinman Policy Iteration

Formalization of the discounted LQT Bellman/Lyapunov policy evaluation, the closed-loop Lyapunov
sign counterexample, and Algorithm 2 (Kleinman policy iteration for infinite-horizon discounted LQT)
in Section 4.2 of E. Zavrakli, A. Parnell, A. Dickson, and S. Dey, *Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System*
(`arXiv:2307.07039v1`, `main.tex` lines 199–251), building on the
augmented state-space and discounted ARE framework in `Papers.arxiv_2307_07039.InfiniteHorizon`.

## Main declarations

- `Papers.arxiv_2307_07039.lqtPolicyEval`, `Papers.arxiv_2307_07039.lqtPolicyEval_lyapunov_eq`,
  `Papers.arxiv_2307_07039.eq_lqtPolicyEval_of_lyapunov`,
  `Papers.arxiv_2307_07039.isSymm_lqtPolicyEval`,
  `Papers.arxiv_2307_07039.posSemidef_lqtPolicyEval`,
  `Papers.arxiv_2307_07039.lqtPolicyEval_bellman_step`,
  `Papers.arxiv_2307_07039.hasSum_lqtPolicyEval`,
  `Papers.arxiv_2307_07039.exists_lyapunov_plus_sign_counterexample`: policy evaluation via Stein
  series, unique solvability of the discounted LQT Lyapunov equation, Bellman step, and a
  `Fin 1 ⊕ Fin 1` counterexample to the `+`-sign Lyapunov equation.
- `Papers.arxiv_2307_07039.lqtPolicyIterGain`, `Papers.arxiv_2307_07039.lqtPolicyIterLyapunov`,
  `Papers.arxiv_2307_07039.isDiscStabilizing_lqtPolicyIterGain`,
  `Papers.arxiv_2307_07039.posSemidef_lqtPolicyIterLyapunov_sub_succ`,
  `Papers.arxiv_2307_07039.posSemidef_lqtPolicyIterLyapunov_sub_are`,
  `Papers.arxiv_2307_07039.tendsto_lqtPolicyIterLyapunov`,
  `Papers.arxiv_2307_07039.tendsto_lqtPolicyIterGain`,
  `Papers.arxiv_2307_07039.exists_lqtPolicyIterGain_entry_diff_lt`,
  `Papers.arxiv_2307_07039.lqtAug_policyIter_convergence`: stability preservation, monotone
  Loewner descent, global convergence of value matrices and feedback gains, finite-step termination,
  and end-to-end augmented LQT rollout convergence for Algorithm 2.

## Source correspondence

Compiled source `main.tex` (`arXiv:2307.07039v1`, lines 199–251):
- `\label{quad_form_value_function}`, `\label{bellman}`:
  `Papers.arxiv_2307_07039.lqtPolicyEval`,
  `Papers.arxiv_2307_07039.lqtPolicyEval_bellman_step`,
  `Papers.arxiv_2307_07039.hasSum_lqtPolicyEval`.
- `\label{lyapunov}`, `\label{model_based_ql_alg}`:
  `Papers.arxiv_2307_07039.lqtPolicyEval_lyapunov_eq`,
  `Papers.arxiv_2307_07039.eq_lqtPolicyEval_of_lyapunov`,
  `Papers.arxiv_2307_07039.exists_lyapunov_plus_sign_counterexample`,
  `Papers.arxiv_2307_07039.lqtPolicyIterGain`,
  `Papers.arxiv_2307_07039.lqtPolicyIterLyapunov`,
  `Papers.arxiv_2307_07039.isDiscStabilizing_lqtPolicyIterGain`,
  `Papers.arxiv_2307_07039.posSemidef_lqtPolicyIterLyapunov_sub_succ`,
  `Papers.arxiv_2307_07039.tendsto_lqtPolicyIterLyapunov`,
  `Papers.arxiv_2307_07039.tendsto_lqtPolicyIterGain`,
  `Papers.arxiv_2307_07039.exists_lqtPolicyIterGain_entry_diff_lt`,
  `Papers.arxiv_2307_07039.lqtAug_policyIter_convergence`.

## Formalization Notes

- **Sign in the closed-loop Lyapunov equation (`\label{lyapunov}`, line 212)**: the text prints
  `T + B₁ K*` with control `u = -K* X`, whereas the closed-loop transition matrix is `T - B₁ K*`
  (as in Algorithm 2 step 3(ii));
  `Papers.arxiv_2307_07039.exists_lyapunov_plus_sign_counterexample` exhibits a system where the
  `+`-sign equation admits no positive semidefinite solution while the `-`-sign equation has a
  unique positive semidefinite solution.
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Filter Matrix
open scoped Matrix Topology

/-! ### Private matrix quadratic-form, scaling, and stability helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {d : Type*} [Fintype d]
    {S : Matrix d d ℝ} (hS : S.IsSymm) (h : ∀ x : d → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {d : Type*} [Fintype d] {S : Matrix d d ℝ}
    (hS : S.PosSemidef) (v : d → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_transpose_mul_mul {d m : Type*} [Fintype m] (M : Matrix m d ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {d m : Type*} [Finite d] [Fintype m] (M : Matrix m d ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {d p : Type*} [Finite d] [Fintype p]
    (C : Matrix p d ℝ) : (Cᵀ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C

private lemma dotProduct_transpose_mul_mul_mulVec {d m : Type*} [Fintype d] [Fintype m]
    (M : Matrix m d ℝ) (S : Matrix m m ℝ) (x : d → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma sqrt_conj_mul {d₁ d₂ d₃ : Type*} [Fintype d₁] {γ : ℝ} (hγ : 0 ≤ γ)
    (A : Matrix d₁ d₂ ℝ) (P : Matrix d₁ d₁ ℝ) (B : Matrix d₁ d₃ ℝ) :
    (√γ • A)ᵀ * P * (√γ • B) = γ • (Aᵀ * P * B) := by
  simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hγ]

private lemma tendsto_matrix_iff {ι d₁ d₂ R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix d₁ d₂ R} {M : Matrix d₁ d₂ R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma exists_pos_posSemidef_sub_smul_one {d : Type*} [Finite d] [DecidableEq d]
    {R : Matrix d d ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix d d ℝ)).PosSemidef := by
  have := Fintype.ofFinite d
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul μ)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ d)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma isSchurStable_closedLoop_of_stein_posSemidef {d m p : Type*}
    [Fintype d] [DecidableEq d] [Fintype m] [Fintype p]
    {A : Matrix d d ℝ} {B : Matrix d m ℝ} {C : Matrix p d ℝ} {R : Matrix m m ℝ}
    {P K : Matrix _ _ ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (hdet : IsDetectable A C)
    {W : Matrix d d ℝ} (hW : W.PosSemidef)
    (hstein : steinLinearMap (A - B * K) P = Cᵀ * C + Kᵀ * R * K + W) :
    (A - B * K).IsSchurStable := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let D : Matrix (p ⊕ m) d ℝ := fromRows C (√μ • K)
  have hDTD : Dᵀ * D = Cᵀ * C + μ • (Kᵀ * K) := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdiff : steinLinearMap (A - B * K) P - Dᵀ * D = Kᵀ * (R - μ • 1) * K + W := by
    rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    abel
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  have hdetD : IsDetectable (A - B * K) D := by
    rw [isDetectable_iff]
    refine ⟨fromCols L (-(√μ)⁻¹ • B), ?_⟩
    have hLD : fromCols L (-(√μ)⁻¹ • B) * D = L * C - B * K := by
      dsimp only [D]
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : (A - B * K) - fromCols L (-(√μ)⁻¹ • B) * D = A - L * C := by
      rw [hLD]; abel
    rwa [hcl]
  exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hP
    (hdiff ▸ (posSemidef_transpose_mul_mul K hRμ).add hW) hdetD

end PrivateHelpers

/-! ### Bellman Equation, Sign Discrepancy Witness, and Policy Evaluation -/

section PolicyEvalAndBellman

variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m]

/-- Policy-evaluation matrix solving the discounted LQT Lyapunov equation for gain `K`:
`lqtPolicyEval T B₁ Q₁ R γ K = steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K)`. -/
noncomputable def lqtPolicyEval (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m d ℝ) : Matrix d d ℝ :=
  steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K)

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtPolicyEval`. -/
theorem lqtPolicyEval_def (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K : Matrix m d ℝ) :
    lqtPolicyEval T B₁ Q₁ R γ K = steinSeries (√γ • (T - B₁ * K)) (Q₁ + Kᵀ * R * K) := rfl

/-- When `0 ≤ γ` and `IsDiscStabilizing T B₁ γ K`, `P = lqtPolicyEval T B₁ Q₁ R γ K` solves
the LQT Lyapunov equation `P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))`. -/
theorem lqtPolicyEval_lyapunov_eq {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ} (hγ : 0 ≤ γ)
    (hK : IsDiscStabilizing T B₁ γ K) :
    let P := lqtPolicyEval T B₁ Q₁ R γ K
    P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) := by
  intro P
  have hstein := (isDiscStabilizing_iff.mp hK).steinLinearMap_steinSeries (Q₁ + Kᵀ * R * K)
  rw [steinLinearMap_apply, sqrt_conj_mul hγ] at hstein
  exact eq_add_of_sub_eq hstein

/-- Uniqueness of the LQT Lyapunov equation solution under `0 ≤ γ` and
`IsDiscStabilizing T B₁ γ K`. -/
theorem eq_lqtPolicyEval_of_lyapunov {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ} {P : Matrix d d ℝ} (hγ : 0 ≤ γ)
    (hK : IsDiscStabilizing T B₁ γ K)
    (hlyap : P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))) :
    P = lqtPolicyEval T B₁ Q₁ R γ K := by
  refine (isDiscStabilizing_iff.mp hK).eq_steinSeries_of_steinLinearMap_eq ?_
  rw [steinLinearMap_apply, sqrt_conj_mul hγ]
  exact sub_eq_of_eq_add hlyap

/-- `lqtPolicyEval` preserves symmetry when `Q₁` and `R` are symmetric and `K` is discounted
stabilizing. -/
theorem isSymm_lqtPolicyEval {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ}
    (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) (hK : IsDiscStabilizing T B₁ γ K) :
    (lqtPolicyEval T B₁ Q₁ R γ K).IsSymm :=
  (isDiscStabilizing_iff.mp hK).isSymm_steinSeries (hQ₁.add (isSymm_transpose_mul_mul K hR))

/-- `lqtPolicyEval` is positive semidefinite when `Q₁.PosSemidef`, `R.PosSemidef`, and `K` is
discounted stabilizing. -/
theorem posSemidef_lqtPolicyEval {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ}
    (hQ₁ : Q₁.PosSemidef) (hR : R.PosSemidef) (hK : IsDiscStabilizing T B₁ γ K) :
    (lqtPolicyEval T B₁ Q₁ R γ K).PosSemidef :=
  (isDiscStabilizing_iff.mp hK).posSemidef_steinSeries
    (hQ₁.add (posSemidef_transpose_mul_mul K hR))

/-- **Single-step LQT Bellman equation** along policy `u = -(K *ᵥ X)` for
`P = lqtPolicyEval T B₁ Q₁ R γ K`. -/
theorem lqtPolicyEval_bellman_step {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ} (hγ : 0 ≤ γ)
    (hK : IsDiscStabilizing T B₁ γ K) (X : d → ℝ) :
    let P := lqtPolicyEval T B₁ Q₁ R γ K
    let u := -(K *ᵥ X)
    let X' := T *ᵥ X + B₁ *ᵥ u
    X ⬝ᵥ (P *ᵥ X) = X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) + γ * (X' ⬝ᵥ (P *ᵥ X')) := by
  intro P u X'
  have hX' : X' = (T - B₁ * K) *ᵥ X := by
    dsimp only [X', u]; rw [mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]
  have hlyap : P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) :=
    lqtPolicyEval_lyapunov_eq hγ hK
  conv_lhs => rw [hlyap]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec,
    ← hX', mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **Infinite-horizon policy evaluation (`HasSum`)** along `X(t) = (T - B₁ * K)^t X₀` and
`u(t) = -K X(t)` for any discounted-stabilizing policy `K`. -/
theorem hasSum_lqtPolicyEval {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ}
    {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ} (hγ : 0 ≤ γ)
    (hK : IsDiscStabilizing T B₁ γ K) (X₀ : d → ℝ) :
    let P := lqtPolicyEval T B₁ Q₁ R γ K
    let Tcl := T - B₁ * K
    HasSum (fun t : ℕ ↦
      γ ^ t * (((Tcl ^ t) *ᵥ X₀) ⬝ᵥ (Q₁ *ᵥ ((Tcl ^ t) *ᵥ X₀)) +
        (-(K *ᵥ ((Tcl ^ t) *ᵥ X₀))) ⬝ᵥ (R *ᵥ (-(K *ᵥ ((Tcl ^ t) *ᵥ X₀))))))
      (X₀ ⬝ᵥ (P *ᵥ X₀)) := by
  intro P Tcl
  have hs := (isDiscStabilizing_iff.mp hK).hasSum_steinSeries (Q₁ + Kᵀ * R * K)
  let φ : Matrix d d ℝ →+ ℝ :=
    AddMonoidHom.mk' (fun M : Matrix d d ℝ ↦ X₀ ⬝ᵥ (M *ᵥ X₀))
      (fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add])
  have hφ_cont : Continuous φ := by
    change Continuous (fun M : Matrix d d ℝ ↦ X₀ ⬝ᵥ (M *ᵥ X₀))
    fun_prop
  have hsum := hs.map φ hφ_cont
  refine hsum.congr_fun fun t ↦ ?_
  have hsq : (√γ) ^ t * (√γ) ^ t = γ ^ t := by rw [← mul_pow, Real.mul_self_sqrt hγ]
  change γ ^ t * _ = X₀ ⬝ᵥ ((((√γ • Tcl)ᵀ ^ t) * (Q₁ + Kᵀ * R * K) * ((√γ • Tcl) ^ t)) *ᵥ X₀)
  simp only [transpose_smul, smul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
    smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← transpose_pow, dotProduct_transpose_mul_mul_mulVec, add_mulVec, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- **Sign-discrepancy counterexample for the LQT Lyapunov equation**: on `Fin 1` state/input
with `(A, B, F, Q, R, γ) = (1, 1, 1, 1, 1, 1/2)` and `K = fromCols 1 0`, `K` is discounted
stabilizing, the `-`-sign Lyapunov equation has a unique `PosSemidef` solution, whereas no
`PosSemidef` matrix `P` satisfies the `+`-sign equation. -/
theorem exists_lyapunov_plus_sign_counterexample :
    let T := lqtAugSysMat (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
    let B₁ := lqtAugInputMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Q₁ := lqtAugWeightMat (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 1 / 2
    let K : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromCols 1 0
    IsDiscStabilizing T B₁ γ K ∧
      (∃! P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        P.PosSemidef ∧ P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K))) ∧
      ¬ ∃ P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ,
        P.PosSemidef ∧ P = Q₁ + Kᵀ * R * K + γ • ((T + B₁ * K)ᵀ * P * (T + B₁ * K)) := by
  intro T B₁ Q₁ R γ K
  have hγ0 : 0 ≤ γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have hcl : T - B₁ * K = fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp only [T, B₁, K]
    rw [lqtAugSysMat_def, lqtAugInputMat_def, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Subsingleton.elim i j]
  have hK : IsDiscStabilizing T B₁ γ K := by
    rw [isDiscStabilizing_iff, hcl, fromBlocks_smul, smul_zero]
    exact isSchurStable_fromBlocks_zero₂₁ 0 isSchurStable_zero
      (isSchurStable_sqrt_one_of_lt_one hγ1)
  refine ⟨hK, ⟨lqtPolicyEval T B₁ Q₁ R γ K,
    ⟨posSemidef_lqtPolicyEval (posSemidef_lqtAugWeightMat PosDef.one.posSemidef)
        PosDef.one.posSemidef hK,
      lqtPolicyEval_lyapunov_eq hγ0 hK⟩, fun P ⟨_, hP⟩ ↦ eq_lqtPolicyEval_of_lyapunov hγ0 hK hP⟩,
    ?_⟩
  rintro ⟨P, hP_psd, hP_eq⟩
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 1 0
  have hvQ : v ⬝ᵥ (Q₁ *ᵥ v) = 1 := by
    dsimp only [Q₁, v]
    rw [dotProduct_lqtAugWeightMat_mulVec, sub_zero, one_mulVec]
    norm_num [dotProduct]
  have hvK : K *ᵥ v = 1 := by
    dsimp only [K, v]; rw [fromCols_mulVec_sumElim, one_mulVec, zero_mulVec, add_zero]
  have hvKRK : v ⬝ᵥ ((Kᵀ * R * K) *ᵥ v) = 1 := by
    rw [dotProduct_transpose_mul_mul_mulVec, hvK]
    simp only [R, one_mulVec]; norm_num [dotProduct]
  have hv_step : (T + B₁ * K) *ᵥ v = (2 : ℝ) • v := by
    dsimp only [T, B₁, v]
    rw [add_mulVec, lqtAugSysMat_mulVec_sumElim, one_mulVec, one_mulVec, ← mulVec_mulVec,
      hvK, lqtAugInputMat_mulVec, one_mulVec]
    ext (i | i) <;> simp; norm_num
  have hquad := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦ v ⬝ᵥ (M *ᵥ v))
    hP_eq
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, hvQ, hvKRK, dotProduct_transpose_mul_mul_mulVec, hv_step, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hquad
  have hnn : 0 ≤ v ⬝ᵥ (P *ᵥ v) := posSemidef_quad_nonneg hP_psd v
  dsimp only [γ] at hquad
  linarith

end PolicyEvalAndBellman

/-! ### Kleinman Policy Iteration (Algorithm 2) -/

section PolicyIteration

variable {d m p : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]

/-- Policy-iteration feedback gain sequence `K^j` of Algorithm 2. -/
noncomputable def lqtPolicyIterGain (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) : ℕ → Matrix m d ℝ
  | 0 => K₀
  | j + 1 => discLqtGain T B₁ R γ
      (lqtPolicyEval T B₁ Q₁ R γ (lqtPolicyIterGain T B₁ Q₁ R γ K₀ j))

/-- Structural recursion characterization of `Papers.arxiv_2307_07039.lqtPolicyIterGain`. -/
theorem lqtPolicyIterGain_def (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) :
    lqtPolicyIterGain T B₁ Q₁ R γ K₀ =
      Nat.rec K₀ (fun _ K ↦ discLqtGain T B₁ R γ (lqtPolicyEval T B₁ Q₁ R γ K)) := by
  funext j; induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun K ↦ discLqtGain T B₁ R γ (lqtPolicyEval T B₁ Q₁ R γ K)) ih

@[simp, grind =]
lemma lqtPolicyIterGain_zero (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) :
    lqtPolicyIterGain T B₁ Q₁ R γ K₀ 0 = K₀ := rfl

@[simp, grind =]
lemma lqtPolicyIterGain_succ (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) (j : ℕ) :
    lqtPolicyIterGain T B₁ Q₁ R γ K₀ (j + 1) =
      discLqtGain T B₁ R γ (lqtPolicyEval T B₁ Q₁ R γ (lqtPolicyIterGain T B₁ Q₁ R γ K₀ j)) :=
  rfl

/-- Policy-evaluation Lyapunov matrix `P^{j+1} = lqtPolicyEval T B₁ Q₁ R γ (K^j)` of
Algorithm 2. -/
noncomputable def lqtPolicyIterLyapunov (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ)
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) (j : ℕ) :
    Matrix d d ℝ :=
  lqtPolicyEval T B₁ Q₁ R γ (lqtPolicyIterGain T B₁ Q₁ R γ K₀ j)

/-- Definitional formula for `Papers.arxiv_2307_07039.lqtPolicyIterLyapunov`. -/
theorem lqtPolicyIterLyapunov_def (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
    (R : Matrix m m ℝ) (γ : ℝ) (K₀ : Matrix m d ℝ) (j : ℕ) :
    lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀ j =
      lqtPolicyEval T B₁ Q₁ R γ (lqtPolicyIterGain T B₁ Q₁ R γ K₀ j) := rfl

private lemma kleinman_step [Fintype p] {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ}
    {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ} {K : Matrix m d ℝ}
    (hγ : 0 ≤ γ) (hR : R.PosDef) (hdet : IsDetectable (√γ • T) C₁)
    (hK : IsDiscStabilizing T B₁ γ K) :
    let Q₁ := C₁ᵀ * C₁
    let P := lqtPolicyEval T B₁ Q₁ R γ K
    let K' := discLqtGain T B₁ R γ P
    let P' := lqtPolicyEval T B₁ Q₁ R γ K'
    IsDiscStabilizing T B₁ γ K' ∧ (P - P').PosSemidef ∧
      (P - discRiccatiStep T B₁ Q₁ R γ P).PosSemidef ∧
      (discRiccatiStep T B₁ Q₁ R γ P - P').PosSemidef := by
  intro Q₁ P K' P'
  have hQ₁ : Q₁.PosSemidef := posSemidef_transpose_mul_self C₁
  have hP_psd : P.PosSemidef := posSemidef_lqtPolicyEval hQ₁ hR.posSemidef hK
  have hlyap : P = Q₁ + Kᵀ * R * K + γ • ((T - B₁ * K)ᵀ * P * (T - B₁ * K)) :=
    lqtPolicyEval_lyapunov_eq hγ hK
  have hjoseph := disc_matrix_joseph_completion_of_squares T B₁ hγ hQ₁ hR hP_psd K
  have hricc := discRiccatiStep_eq_joseph T B₁ hγ hQ₁ hR hP_psd
  let W := (K - K')ᵀ * discControlHessian B₁ R γ P * (K - K')
  have hW_psd : W.PosSemidef :=
    posSemidef_transpose_mul_mul (K - K') (posDef_discControlHessian B₁ hγ hR hP_psd).posSemidef
  have hPW : P - discRiccatiStep T B₁ Q₁ R γ P = W := by
    have heq : P = discRiccatiStep T B₁ Q₁ R γ P + W := by
      dsimp only [W, K']; rw [← hjoseph, ← hlyap]
    exact sub_eq_of_eq_add' heq
  have hP_next_eq : P = Q₁ + K'ᵀ * R * K' + γ • ((T - B₁ * K')ᵀ * P * (T - B₁ * K')) + W := by
    dsimp only [K']; rw [← hricc]; exact sub_eq_iff_eq_add'.mp hPW
  have hstein_next :
      steinLinearMap (√γ • T - (√γ • B₁) * K') P = C₁ᵀ * C₁ + K'ᵀ * R * K' + W := by
    rw [steinLinearMap_apply, Matrix.smul_mul, ← smul_sub, sqrt_conj_mul hγ]
    have heq := sub_eq_of_eq_add' hP_next_eq
    dsimp only [Q₁] at heq
    rw [← heq]; abel
  have hK' : IsDiscStabilizing T B₁ γ K' := by
    rw [isDiscStabilizing_iff, smul_sub, ← Matrix.smul_mul]
    exact isSchurStable_closedLoop_of_stein_posSemidef hP_psd hR hdet hW_psd hstein_next
  have hlyap' : P' = Q₁ + K'ᵀ * R * K' + γ • ((T - B₁ * K')ᵀ * P' * (T - B₁ * K')) :=
    lqtPolicyEval_lyapunov_eq hγ hK'
  have hstein_P' :
      steinLinearMap (√γ • T - (√γ • B₁) * K') P' = Q₁ + K'ᵀ * R * K' := by
    rw [steinLinearMap_apply, Matrix.smul_mul, ← smul_sub, sqrt_conj_mul hγ]
    exact sub_eq_of_eq_add hlyap'
  have hstein_diff : steinLinearMap (√γ • T - (√γ • B₁) * K') (P - P') = W := by
    rw [map_sub, hstein_next, hstein_P']; dsimp only [Q₁]; abel
  have hcl_stab : (√γ • T - (√γ • B₁) * K').IsSchurStable := by
    rw [Matrix.smul_mul, ← smul_sub]; exact isDiscStabilizing_iff.mp hK'
  have hdiff_eq : P - P' = steinSeries (√γ • T - (√γ • B₁) * K') W :=
    hcl_stab.eq_steinSeries_of_steinLinearMap_eq hstein_diff
  refine ⟨hK', hdiff_eq ▸ hcl_stab.posSemidef_steinSeries hW_psd, hPW ▸ hW_psd, ?_⟩
  rw [show discRiccatiStep T B₁ Q₁ R γ P - P' =
      steinSeries (√γ • T - (√γ • B₁) * K') W - W by rw [← hdiff_eq, ← hPW]; abel]
  exact hcl_stab.posSemidef_steinSeries_sub_self hW_psd

/-- **Stability preservation of Algorithm 2**: every iterate `K^j` is `γ`-discounted stabilizing. -/
theorem isDiscStabilizing_lqtPolicyIterGain [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ : Matrix m d ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef) (hdet : IsDetectable (√γ • T) C₁)
    (hK₀ : IsDiscStabilizing T B₁ γ K₀) (j : ℕ) :
    IsDiscStabilizing T B₁ γ (lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ j) := by
  induction j with
  | zero => exact hK₀
  | succ j ih => rw [lqtPolicyIterGain_succ]; exact (kleinman_step hγ hR hdet ih).1

/-- **Monotone Loewner decrease of Algorithm 2**: `P^{j+1} ≥ P^{j+2}` for every `j`. -/
theorem posSemidef_lqtPolicyIterLyapunov_sub_succ [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ : Matrix m d ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef) (hdet : IsDetectable (√γ • T) C₁)
    (hK₀ : IsDiscStabilizing T B₁ γ K₀) (j : ℕ) :
    (lqtPolicyIterLyapunov T B₁ (C₁ᵀ * C₁) R γ K₀ j -
      lqtPolicyIterLyapunov T B₁ (C₁ᵀ * C₁) R γ K₀ (j + 1)).PosSemidef := by
  rw [lqtPolicyIterLyapunov_def, lqtPolicyIterLyapunov_def, lqtPolicyIterGain_succ]
  exact (kleinman_step hγ hR hdet (isDiscStabilizing_lqtPolicyIterGain hγ hR hdet hK₀ j)).2.1

/-- **Global Loewner lower bound**: `P^{j+1} - P* ≥ 0` for every stabilizing ARE solution `P*`. -/
theorem posSemidef_lqtPolicyIterLyapunov_sub_are [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ Pstar : Matrix _ _ ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hdet : IsDetectable (√γ • T) C₁) (hK₀ : IsDiscStabilizing T B₁ γ K₀)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar) (j : ℕ) :
    (lqtPolicyIterLyapunov T B₁ (C₁ᵀ * C₁) R γ K₀ j - Pstar).PosSemidef := by
  let Q₁ := C₁ᵀ * C₁
  have hQ₁ : Q₁.PosSemidef := posSemidef_transpose_mul_self C₁
  have hKj := isDiscStabilizing_lqtPolicyIterGain hγ hR hdet hK₀ j
  set Kj := lqtPolicyIterGain T B₁ Q₁ R γ K₀ j
  set Pj := lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀ j
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    ((isSymm_lqtPolicyEval hQ₁.isHermitian.isSymm hR.isHermitian.isSymm hKj).sub
      (isDiscStabilizingARE_iff.mp hPstar).1.isHermitian.isSymm) fun X₀ ↦ ?_
  rw [sub_mulVec, dotProduct_sub, sub_nonneg]
  let Tcl := T - B₁ * Kj
  let u : ℕ → m → ℝ := fun t ↦ -(Kj *ᵥ ((Tcl ^ t) *ᵥ X₀))
  have htraj : ∀ t : ℕ, controlTrajectory T B₁ X₀ u t = (Tcl ^ t) *ᵥ X₀ :=
    controlTrajectory_closedLoop_feedback T B₁ Kj X₀
  have hX_lim : Tendsto (fun t : ℕ ↦ (√γ) ^ t • controlTrajectory T B₁ X₀ u t) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℕ ↦ ((√γ • Tcl) ^ t) *ᵥ X₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        ((by fun_prop : Continuous fun M : Matrix d d ℝ ↦ M *ᵥ X₀).tendsto 0).comp
          (isSchurStable_iff.mp (isDiscStabilizing_iff.mp hKj))
    exact hpow.congr fun t ↦ by rw [htraj t, smul_pow, smul_mulVec]
  have hs := hasSum_lqtPolicyEval (Q₁ := Q₁) (R := R) hγ hKj X₀
  have hsum : Summable (fun t : ℕ ↦
      γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
        u t ⬝ᵥ (R *ᵥ u t))) := by simp_rw [htraj]; exact hs.summable
  have htsum : (∑' t : ℕ,
      γ ^ t * (controlTrajectory T B₁ X₀ u t ⬝ᵥ (Q₁ *ᵥ controlTrajectory T B₁ X₀ u t) +
        u t ⬝ᵥ (R *ᵥ u t))) = X₀ ⬝ᵥ (Pj *ᵥ X₀) := by simp_rw [htraj]; exact hs.tsum_eq
  exact (le_tsum_discStageCost_of_isDiscStabilizingARE hγ hR hPstar hX_lim hsum).trans_eq htsum

/-- **Convergence of Algorithm 2 value matrices** `P^{j+1} → P*`. -/
theorem tendsto_lqtPolicyIterLyapunov [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ Pstar : Matrix _ _ ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hdet : IsDetectable (√γ • T) C₁) (hK₀ : IsDiscStabilizing T B₁ γ K₀)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar) :
    Tendsto (lqtPolicyIterLyapunov T B₁ (C₁ᵀ * C₁) R γ K₀) atTop (𝓝 Pstar) := by
  let Q₁ := C₁ᵀ * C₁
  have hQ₁ : Q₁.PosSemidef := posSemidef_transpose_mul_self C₁
  let Pseq := lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀
  let Mseq : ℕ → Matrix d d ℝ := fun j ↦ Pseq 0 - Pseq j
  have hmono : ∀ j : ℕ, (Mseq (j + 1) - Mseq j).PosSemidef := fun j ↦ by
    rw [show Mseq (j + 1) - Mseq j = Pseq j - Pseq (j + 1) by dsimp [Mseq]; abel]
    exact posSemidef_lqtPolicyIterLyapunov_sub_succ hγ hR hdet hK₀ j
  have hbdd : ∀ j : ℕ, (Pseq 0 - Mseq j).PosSemidef := fun j ↦ by
    rw [show Pseq 0 - Mseq j = Pseq j by dsimp [Mseq]; abel]
    exact posSemidef_lqtPolicyEval hQ₁ hR.posSemidef
      (isDiscStabilizing_lqtPolicyIterGain hγ hR hdet hK₀ j)
  set Pinf : Matrix d d ℝ := Pseq 0 - loewnerLim Mseq
  have hP_lim : Tendsto Pseq atTop (𝓝 Pinf) := by
    rw [show Pseq = fun j ↦ Pseq 0 - Mseq j from funext fun j ↦ by dsimp [Mseq]; abel]
    exact tendsto_const_nhds.sub (tendsto_loewnerLim hmono hbdd)
  have hPinf_sub_star : (Pinf - Pstar).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto (hP_lim.sub tendsto_const_nhds)
      (Eventually.of_forall fun j ↦
        posSemidef_lqtPolicyIterLyapunov_sub_are hγ hR hdet hK₀ hPstar j)
  have hPinf_psd : Pinf.PosSemidef :=
    add_sub_cancel Pstar Pinf ▸ (isDiscStabilizingARE_iff.mp hPstar).1.add hPinf_sub_star
  have hricc_lim : Tendsto (fun j ↦ discRiccatiStep T B₁ Q₁ R γ (Pseq j)) atTop
      (𝓝 (discRiccatiStep T B₁ Q₁ R γ Pinf)) := by
    simp_rw [discRiccatiStep_eq_riccatiStep_sqrt T B₁ Q₁ R hγ]
    have hSinv : ContinuousAt (fun M ↦ (lqrControlHessian (√γ • B₁) R M)⁻¹) Pinf := by
      simp only [lqrControlHessian_def]
      exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)).continuousAt.matrix_inv
        (posDef_lqrControlHessian (√γ • B₁) hR hPinf_psd).det_pos.ne'
    have hg : Continuous fun q : Matrix d d ℝ × Matrix m m ℝ ↦
        Q₁ + (√γ • T)ᵀ * q.1 * (√γ • T) -
          (√γ • T)ᵀ * q.1 * (√γ • B₁) * q.2 * ((√γ • B₁)ᵀ * q.1 * (√γ • T)) :=
      (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
        continuous_const)).sub
        ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
          continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
            continuous_const))
    simpa only [Function.comp_def, riccatiStep_def] using
      (hg.tendsto (Pinf, (lqrControlHessian (√γ • B₁) R Pinf)⁻¹)).comp
        (hP_lim.prodMk_nhds (hSinv.tendsto.comp hP_lim))
  have hlow_psd : (Pinf - discRiccatiStep T B₁ Q₁ R γ Pinf).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto (hP_lim.sub hricc_lim)
      (Eventually.of_forall fun j ↦
        (kleinman_step hγ hR hdet (isDiscStabilizing_lqtPolicyIterGain hγ hR hdet hK₀ j)).2.2.1)
  have hhigh_psd : (discRiccatiStep T B₁ Q₁ R γ Pinf - Pinf).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto
      (hricc_lim.sub (hP_lim.comp (tendsto_add_atTop_nat 1)))
      (Eventually.of_forall fun j ↦ by
        change (discRiccatiStep T B₁ Q₁ R γ (Pseq j) - Pseq (j + 1)).PosSemidef
        dsimp only [Pseq]
        rw [lqtPolicyIterLyapunov_def, lqtPolicyIterLyapunov_def, lqtPolicyIterGain_succ]
        exact (kleinman_step hγ hR hdet
          (isDiscStabilizing_lqtPolicyIterGain hγ hR hdet hK₀ j)).2.2.2)
  have hdare_inf : discRiccatiStep T B₁ Q₁ R γ Pinf = Pinf :=
    open scoped MatrixOrder in le_antisymm (le_iff.mpr hlow_psd) (le_iff.mpr hhigh_psd)
  have hKinf_stab : IsDiscStabilizing T B₁ γ (discLqtGain T B₁ R γ Pinf) := by
    let Kinf := discLqtGain T B₁ R γ Pinf
    have hjoseph := discRiccatiStep_eq_joseph T B₁ hγ hQ₁ hR hPinf_psd
    rw [hdare_inf] at hjoseph
    have hstein : steinLinearMap (√γ • T - (√γ • B₁) * Kinf) Pinf =
        C₁ᵀ * C₁ + Kinfᵀ * R * Kinf + 0 := by
      rw [add_zero, steinLinearMap_apply, Matrix.smul_mul, ← smul_sub, sqrt_conj_mul hγ]
      exact sub_eq_of_eq_add hjoseph
    rw [isDiscStabilizing_iff, smul_sub, ← Matrix.smul_mul]
    exact isSchurStable_closedLoop_of_stein_posSemidef hPinf_psd hR hdet PosSemidef.zero hstein
  have hPinf_eq : Pinf = Pstar := eq_of_isDiscStabilizingARE hγ hQ₁ hR
    (isDiscStabilizingARE_iff.mpr ⟨hPinf_psd, hdare_inf, hKinf_stab⟩) hPstar
  rwa [hPinf_eq] at hP_lim

/-- **Convergence of Algorithm 2 feedback gains** `K^j → K*`. -/
theorem tendsto_lqtPolicyIterGain [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ Pstar : Matrix _ _ ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hdet : IsDetectable (√γ • T) C₁) (hK₀ : IsDiscStabilizing T B₁ γ K₀)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar) :
    Tendsto (lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀) atTop
      (𝓝 (discLqtGain T B₁ R γ Pstar)) := by
  have hP_lim := tendsto_lqtPolicyIterLyapunov hγ hR hdet hK₀ hPstar
  have hPstar_psd : Pstar.PosSemidef := (isDiscStabilizingARE_iff.mp hPstar).1
  have hgain_cont : ContinuousAt (fun M ↦ discLqtGain T B₁ R γ M) Pstar := by
    simp only [discLqtGain_def, discControlHessian_def]
    have hinv : ContinuousAt (fun M ↦ (R + γ • (B₁ᵀ * M * B₁))⁻¹) Pstar :=
      (continuous_const.add (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).const_smul γ)).continuousAt.matrix_inv
        (posDef_discControlHessian B₁ hγ hR hPstar_psd).det_pos.ne'
    have hnum : ContinuousAt (fun M ↦ γ • (B₁ᵀ * M * T)) Pstar :=
      (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).const_smul γ).continuousAt
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hinv.prodMk hnum)
  have hsucc : Tendsto (fun j ↦ lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ (j + 1)) atTop
      (𝓝 (discLqtGain T B₁ R γ Pstar)) := by
    simp_rw [lqtPolicyIterGain_succ]; exact hgain_cont.tendsto.comp hP_lim
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- **Finite-step termination of Algorithm 2's stopping criterion**: for every `ε > 0`,
some step `j ≥ 1` has `|K^j i k - K^{j-1} i k| < ε` for all entries `(i, k)`. -/
theorem exists_lqtPolicyIterGain_entry_diff_lt [Fintype p]
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {K₀ Pstar : Matrix _ _ ℝ} (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hdet : IsDetectable (√γ • T) C₁) (hK₀ : IsDiscStabilizing T B₁ γ K₀)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ≥ 1, ∀ i k,
      |lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ j i k -
        lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ (j - 1) i k| < ε := by
  have hK := tendsto_lqtPolicyIterGain hγ hR hdet hK₀ hPstar
  have hdiff : Tendsto (fun j ↦ lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ (j + 1) -
      lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ j) atTop (𝓝 0) := by
    simpa using (hK.comp (tendsto_add_atTop_nat 1)).sub hK
  have hev : ∀ᶠ j in atTop, ∀ i k,
      |lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ (j + 1) i k -
        lqtPolicyIterGain T B₁ (C₁ᵀ * C₁) R γ K₀ j i k| < ε :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (tendsto_matrix_iff.mp hdiff i k) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨N + 1, by omega, fun i k ↦ by simpa using hN N le_rfl i k⟩

end PolicyIteration

section AugmentedPolicyIteration

/-- **Online rollout and end-to-end convergence for the augmented LQT system (Algorithm 2)**. -/
theorem lqtAug_policyIter_convergence {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C)
    (K₀ : Matrix m (n ⊕ n) ℝ)
    (hK₀ : IsDiscStabilizing (lqtAugSysMat A 1) (lqtAugInputMat B) γ K₀) :
    let T := lqtAugSysMat A 1
    let B₁ := lqtAugInputMat B
    let Q₁ := lqtAugWeightMat (Cᵀ * C)
    ∃ Pstar : Matrix (n ⊕ n) (n ⊕ n) ℝ,
      IsDiscStabilizingARE T B₁ Q₁ R γ Pstar ∧
        (∀ P, IsDiscStabilizingARE T B₁ Q₁ R γ P → P = Pstar) ∧
        (∀ j, IsDiscStabilizing T B₁ γ (lqtPolicyIterGain T B₁ Q₁ R γ K₀ j)) ∧
        (∀ j, (lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀ j -
          lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀ (j + 1)).PosSemidef) ∧
        Tendsto (lqtPolicyIterLyapunov T B₁ Q₁ R γ K₀) atTop (𝓝 Pstar) ∧
        Tendsto (lqtPolicyIterGain T B₁ Q₁ R γ K₀) atTop (𝓝 (discLqtGain T B₁ R γ Pstar)) ∧
        (∀ (x₀ r₀ : n → ℝ),
          let Kstar := discLqtGain T B₁ R γ Pstar
          let ustar : ℕ → m → ℝ :=
            fun t ↦ -(Kstar *ᵥ (((T - B₁ * Kstar) ^ t) *ᵥ Sum.elim x₀ r₀))
          let Xstar := controlTrajectory T B₁ (Sum.elim x₀ r₀) ustar
          let xstar := controlTrajectory A B x₀ ustar
          (∀ t, Xstar t = Sum.elim (xstar t) r₀) ∧
          HasSum (fun t : ℕ ↦
            γ ^ t * ((xstar t - r₀) ⬝ᵥ ((Cᵀ * C) *ᵥ (xstar t - r₀)) +
              ustar t ⬝ᵥ (R *ᵥ ustar t)))
            (Sum.elim x₀ r₀ ⬝ᵥ (Pstar *ᵥ Sum.elim x₀ r₀)) ∧
          Tendsto (fun t : ℕ ↦ (√γ) ^ t • (xstar t - r₀)) atTop (𝓝 0)) := by
  intro T B₁ Q₁
  obtain ⟨Pstar, hPstar, huniq⟩ :=
    existsUnique_isDiscStabilizingARE_lqtAug_constRef hγ0.le hγ1 hR hstab hdet
  have hdet_aug : IsDetectable (√γ • T) (C * lqtDiffMat n) :=
    isDetectable_lqtAug_sqrt hdet hγ1.le (isSchurStable_sqrt_one_of_lt_one hγ1)
  have hQ₁ : Q₁ = (C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n) := lqtAugWeightMat_eq_transpose_mul rfl
  have hPstar' : IsDiscStabilizingARE T B₁ ((C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n)) R γ Pstar :=
    hQ₁ ▸ hPstar
  refine ⟨Pstar, hPstar, huniq, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hQ₁]; exact isDiscStabilizing_lqtPolicyIterGain hγ0.le hR hdet_aug hK₀ j
  · intro j; rw [hQ₁]; exact posSemidef_lqtPolicyIterLyapunov_sub_succ hγ0.le hR hdet_aug hK₀ j
  · rw [hQ₁]; exact tendsto_lqtPolicyIterLyapunov hγ0.le hR hdet_aug hK₀ hPstar'
  · rw [hQ₁]; exact tendsto_lqtPolicyIterGain hγ0.le hR hdet_aug hK₀ hPstar'
  · intro x₀ r₀ Kstar ustar Xstar xstar
    have hX : ∀ t : ℕ, Xstar t = ((T - B₁ * Kstar) ^ t) *ᵥ Sum.elim x₀ r₀ :=
      controlTrajectory_closedLoop_feedback T B₁ Kstar (Sum.elim x₀ r₀)
    have hX_split : ∀ t : ℕ, Xstar t = Sum.elim (xstar t) r₀ := fun t ↦ by
      dsimp only [Xstar, xstar]; rw [controlTrajectory_lqtAug, lqtRefTrajectory_one]
    have hQ₁_psd : Q₁.PosSemidef := posSemidef_lqtAugWeightMat (posSemidef_transpose_mul_self C)
    refine ⟨hX_split, ?_, ?_⟩
    · refine (hasSum_discStageCost_of_isDiscStabilizingARE hγ0.le hQ₁_psd hR hPstar
        (Sum.elim x₀ r₀)).congr_fun fun t ↦ ?_
      dsimp only [ustar, Kstar, Xstar]
      rw [← hX t, hX_split t]
      dsimp only [Q₁]
      rw [dotProduct_lqtAugWeightMat_mulVec]
    · have hstab_cl : (√γ • (T - B₁ * Kstar)).IsSchurStable :=
        isDiscStabilizing_iff.mp (isDiscStabilizingARE_iff.mp hPstar).2.2
      have hX_lim : Tendsto (fun t : ℕ ↦ (√γ) ^ t • Xstar t) atTop (𝓝 0) := by
        have hpow : Tendsto (fun t : ℕ ↦ ((√γ • (T - B₁ * Kstar)) ^ t) *ᵥ Sum.elim x₀ r₀)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mulVec] using
            ((by fun_prop : Continuous fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦
              M *ᵥ Sum.elim x₀ r₀).tendsto 0).comp (isSchurStable_iff.mp hstab_cl)
        exact hpow.congr fun t ↦ by rw [hX t, smul_pow, smul_mulVec]
      have hlin : Continuous (fun v : n ⊕ n → ℝ ↦ lqtDiffMat n *ᵥ v) := by fun_prop
      have hlim := (hlin.tendsto 0).comp hX_lim
      rw [mulVec_zero] at hlim
      exact hlim.congr fun t ↦ by
        dsimp only [Function.comp_def]; rw [mulVec_smul, hX_split t, lqtDiffMat_mulVec_sumElim]

end AugmentedPolicyIteration

end Papers.arxiv_2307_07039
