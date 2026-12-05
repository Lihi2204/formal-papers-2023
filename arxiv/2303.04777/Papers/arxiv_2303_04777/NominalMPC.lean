module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Hai Nguyen, Maurice Friedel, Rolf
   Findeisen, "LMI-based Data-Driven Robust Model Predictive Control", arXiv:2303.04777 (v1),
   https://arxiv.org/abs/2303.04777. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04777.Basic
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Nominal LMI-Based Data-Driven Model Predictive Control

This module formalizes the nominal LMI-based data-driven model predictive control synthesis, its
complete Schur-complement, Stein--Lyapunov, and matrix Finsler proof chain, and the online
recursive state-feasibility and measurement-append update properties from Section 3 of
*LMI-based Data-Driven Robust Model Predictive Control* (`arXiv:2303.04777v1`). All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_04777.tendsto_zero_of_summable_stageCost`: asymptotic state convergence
  $x(k) \to 0$ from summability of quadratic stage costs with $Q \succ 0$ and $R \succeq 0$.
- `Papers.arxiv_2303_04777.costBoundLMIBlock`,
  `Papers.arxiv_2303_04777.nominalStabBaseBlock`,
  `Papers.arxiv_2303_04777.nominalDataOuterStack`,
  `Papers.arxiv_2303_04777.nominalStabLMIBlock`,
  `Papers.arxiv_2303_04777.IsNominalSdpFeasible`: block LMI matrices and full SDP feasibility
  predicate for nominal data-driven MPC synthesis.
- `Papers.arxiv_2303_04777.costBoundLMIBlock_posDef_iff`,
  `Papers.arxiv_2303_04777.nominalStabLMIBlock_posDef_iff`: square-root-free block Schur
  complement characterizations of the cost-bound and stability LMIs.
- `Papers.arxiv_2303_04777.lyapunovSchurBlock_posDef_of_nominalStabLMIBlock`,
  `Papers.arxiv_2303_04777.stein_lyapunov_posDef_of_lyapunovSchurBlock`: congruence and Schur
  complement chain from the data-driven stability LMI to the closed-loop Stein--Lyapunov matrix
  inequality and Schur stability.
- `Papers.arxiv_2303_04777.nominal_finsler_iff`,
  `Papers.arxiv_2303_04777.exists_eps_nominalStabLMIBlock_posDef`: matrix Finsler equivalence
  via `lemma_waarde` and strict multiplier existence under full row rank of $[-X_-;\ -U_-]$.
- `Papers.arxiv_2303_04777.theorem1_nominal`: main nominal data-driven MPC synthesis theorem
  (Theorem 3.2) certifying data informativity, closed-loop Schur and asymptotic stability, Lyapunov
  decrease, state and input constraint satisfaction, and strict infinite-horizon cost bound
  $< \alpha$.
- `Papers.arxiv_2303_04777.IsNominalSdpFeasible.along_trajectory`,
  `Papers.arxiv_2303_04777.nominalStabLMIBlock_fromCols`,
  `Papers.arxiv_2303_04777.nominalStabLMIBlock_posDef_fromCols`,
  `Papers.arxiv_2303_04777.IsNominalSdpFeasible.append_data`: online recursive state feasibility
  and rank-additive measurement-append properties.

## Source correspondence

- `Sections/Sec3.tex`:
  - Theorem 3.2 (`\label{theorem1_nominal}`, `\eqref{eq:theorem1_prob}`,
    `\eqref{eq:theorem1_ellip}`,
    `\eqref{eq:theorem1_stab}`, `\eqref{eq:theorem1_stab2}`, `\eqref{eq:theorem1_constraints}`,
    lines 53--106): `costBoundLMIBlock`, `nominalStabBaseBlock`, `nominalDataOuterStack`,
    `nominalStabLMIBlock`, `IsNominalSdpFeasible`, `theorem1_nominal`.
  - `\eqref{eq:proof_Lyapunov}`, `\eqref{eq:proof1a1}`, `\eqref{eq:proof1a}`,
    `\eqref{eq:proof1_f1}`, `\eqref{eq:proof1_f2}` (lines 107--265):
    `tendsto_zero_of_summable_stageCost`, `lyapunov_step_of_stein_posDef`,
    `costBoundLMIBlock_posDef_iff`, `nominalStabLMIBlock_posDef_iff`,
    `lyapunovSchurBlock_posDef_of_nominalStabLMIBlock`,
    `stein_lyapunov_posDef_of_lyapunovSchurBlock`, `nominal_finsler_iff`,
    `exists_eps_nominalStabLMIBlock_posDef`.
  - Remark 1 and Remark 2 (lines 266--272): `IsNominalSdpFeasible.along_trajectory`,
    `ltiConsistentSystems_fromCols`, `nominalDataOuterStack_fromCols`,
    `nominalStabLMIBlock_fromCols`, `nominalStabLMIBlock_posDef_fromCols`,
    `IsNominalSdpFeasible.append_data`.
-/

public section

namespace Papers.arxiv_2303_04777

open Filter Matrix Set Topology
open scoped Matrix MatrixOrder

/-! ### 1. Stage-Cost Convergence and One-Step Stein--Lyapunov Decay -/

section StageCostAndLyapunovStep

/-- Summability of the quadratic stage cost $\ell(x(k), u(k)) = x(k)^\top Q x(k) + u(k)^\top R u(k)$
with positive definite state weight $Q \succ 0$ and positive semidefinite input weight $R \succeq 0$
implies asymptotic state convergence $x(k) \to 0$ as $k \to \infty$. -/
theorem tendsto_zero_of_summable_stageCost {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosSemidef)
    {x : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hsum : Summable (fun k : ℕ ↦ stageCost Q R (x k) (u k))) :
    Tendsto x atTop (𝓝 0) := by
  classical
  obtain ⟨a, _b, ha, _hb, hquad⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ Q) continuous_const (fun _ ↦ hQ)
  have hsc_zero : Tendsto (fun k : ℕ ↦ stageCost Q R (x k) (u k)) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ Real.sqrt (a⁻¹ * stageCost Q R (x k) (u k))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ a⁻¹ * stageCost Q R (x k) (u k)) atTop (𝓝 (a⁻¹ * 0)) :=
      hsc_zero.const_mul a⁻¹
    rw [mul_zero] at hmul
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmul
  refine squeeze_zero (fun k ↦ norm_nonneg (x k i)) (fun k ↦ ?_) hupper
  have hxi_sq : (x k i) ^ 2 ≤ ‖WithLp.toLp 2 (x k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (x k i) ^ 2 = ‖(WithLp.toLp 2 (x k)).ofLp i‖ ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (f := fun j : n ↦ ‖(WithLp.toLp 2 (x k)).ofLp j‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hQ_lo : a * ‖WithLp.toLp 2 (x k)‖ ^ 2 ≤ x k ⬝ᵥ Q *ᵥ x k := by
    have h := (hquad () (WithLp.toLp 2 (x k))).1
    rwa [Matrix.toQuadraticForm'_apply, WithLp.ofLp_toLp] at h
  have hR_nn : 0 ≤ u k ⬝ᵥ R *ᵥ u k := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u k)
  have ha_sq : a * (x k i) ^ 2 ≤ stageCost Q R (x k) (u k) := by
    calc a * (x k i) ^ 2
        ≤ a * ‖WithLp.toLp 2 (x k)‖ ^ 2 := mul_le_mul_of_nonneg_left hxi_sq ha.le
      _ ≤ x k ⬝ᵥ Q *ᵥ x k := hQ_lo
      _ ≤ stageCost Q R (x k) (u k) := by
          rw [stageCost_apply]
          linarith
  have hsq_le : (x k i) ^ 2 ≤ a⁻¹ * stageCost Q R (x k) (u k) := by
    calc (x k i) ^ 2
        = a⁻¹ * (a * (x k i) ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * stageCost Q R (x k) (u k) :=
          mul_le_mul_of_nonneg_left ha_sq (inv_nonneg.mpr ha.le)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- One-step quadratic Lyapunov decrease from a positive definite closed-loop Stein--Lyapunov
matrix $P - (A + B K)^\top P (A + B K) - (Q + K^\top R K) \succ 0$: non-strict inequality holds at
every state $x$, and strict inequality holds whenever $x \neq 0$. -/
theorem lyapunov_step_of_stein_posDef {n m : Type*} [Fintype n] [Fintype m]
    {P Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hStein : (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)).PosDef)
    (x : n → ℝ) :
    (((A + B * K) *ᵥ x) ⬝ᵥ P *ᵥ ((A + B * K) *ᵥ x) - x ⬝ᵥ P *ᵥ x ≤
        -stageCost Q R x (K *ᵥ x)) ∧
      (x ≠ 0 →
        ((A + B * K) *ᵥ x) ⬝ᵥ P *ᵥ ((A + B * K) *ᵥ x) - x ⬝ᵥ P *ᵥ x <
          -stageCost Q R x (K *ᵥ x)) := by
  have hquad :
      x ⬝ᵥ (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)) *ᵥ x =
        x ⬝ᵥ P *ᵥ x - ((A + B * K) *ᵥ x) ⬝ᵥ P *ᵥ ((A + B * K) *ᵥ x) -
          stageCost Q R x (K *ᵥ x) := by
    have hAB :
        x ⬝ᵥ ((A + B * K)ᵀ * P * (A + B * K)) *ᵥ x =
          ((A + B * K) *ᵥ x) ⬝ᵥ P *ᵥ ((A + B * K) *ᵥ x) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hQR :
        x ⬝ᵥ (Q + Kᵀ * R * K) *ᵥ x = stageCost Q R x (K *ᵥ x) := by
      rw [add_mulVec, dotProduct_add, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x Kᵀ, vecMul_transpose, stageCost_apply]
    rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, hAB, hQR]
  refine ⟨?_, fun hx ↦ ?_⟩
  · have hnn : 0 ≤ x ⬝ᵥ (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)) *ᵥ x := by
      simpa only [star_trivial] using hStein.posSemidef.dotProduct_mulVec_nonneg x
    linarith
  · have hpos : 0 < x ⬝ᵥ (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)) *ᵥ x := by
      simpa only [star_trivial] using hStein.dotProduct_mulVec_pos hx
    linarith

end StageCostAndLyapunovStep

/-! ### 2. Nominal LMI Block Matrices and SDP Feasibility Predicate -/

section NominalLMIBlocks

/-- Block matrix $\begin{bmatrix} N & \Psi^\top \\ \Psi & \alpha I \end{bmatrix}$ certifying the
quadratic stage-cost weight bound in the nominal and robust LMI syntheses, where
$\Psi = \hat{Q} N + \hat{R} L$. -/
noncomputable def costBoundLMIBlock {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
  fromBlocks N (costWeightPsi Q R N L)ᵀ (costWeightPsi Q R N L)
    (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ))

theorem costBoundLMIBlock_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α : ℝ) :
    costBoundLMIBlock Q R N L α =
      fromBlocks N (costWeightPsi Q R N L)ᵀ (costWeightPsi Q R N L)
        (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) := by rfl

/-- Data-independent five-by-five base block matrix of the nominal stability LMI before adding the
rank-$T$ data outer product. -/
noncomputable def nominalStabBaseBlock {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ (n ⊕ m))) ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ (n ⊕ m))) ℝ :=
  fromBlocks
    (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0)
    (fromBlocks 0 0 (fromRows N L) 0)
    (fromBlocks 0 (fromCols N Lᵀ) 0 0)
    (costBoundLMIBlock Q R N L α)

theorem nominalStabBaseBlock_def {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η : ℝ) :
    nominalStabBaseBlock Q R N L α η =
      fromBlocks
        (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0)
        (fromBlocks 0 0 (fromRows N L) 0)
        (fromBlocks 0 (fromCols N Lᵀ) 0 0)
        (costBoundLMIBlock Q R N L α) := by rfl

/-- Zero-padded stacked data matrix $[X_+;\ -X_-;\ -U_-;\ 0;\ 0]$ of size
$((n \oplus (n \oplus m)) \oplus (n \oplus (n \oplus m))) \times T$. -/
def nominalDataOuterStack {n m T : Type*} (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ (n ⊕ m))) T ℝ :=
  fromRows (ltiDataStack Um Xm Xp) 0

theorem nominalDataOuterStack_def {n m T : Type*} (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ) :
    nominalDataOuterStack Um Xm Xp = fromRows (ltiDataStack Um Xm Xp) 0 := by rfl

/-- Full data-driven stability LMI matrix combining `nominalStabBaseBlock` with the scaled data
outer product $\varepsilon D_{\mathrm{out}} D_{\mathrm{out}}^\top$. -/
noncomputable def nominalStabLMIBlock {n m T : Type*} [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    Matrix ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ (n ⊕ m))) ((n ⊕ (n ⊕ m)) ⊕ (n ⊕ (n ⊕ m))) ℝ :=
  nominalStabBaseBlock Q R N L α η +
    ε • (nominalDataOuterStack Um Xm Xp * (nominalDataOuterStack Um Xm Xp)ᵀ)

theorem nominalStabLMIBlock_def {n m T : Type*} [Fintype n] [Fintype m] [Fintype T]
    [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    nominalStabLMIBlock Q R Um Xm Xp N L α η ε =
      nominalStabBaseBlock Q R N L α η +
        ε • (nominalDataOuterStack Um Xm Xp * (nominalDataOuterStack Um Xm Xp)ᵀ) := by rfl

/-- Feasibility predicate for the nominal LMI-based data-driven MPC semidefinite program in
decision variables $(N, L, \alpha, \eta, \varepsilon)$. -/
def IsNominalSdpFeasible {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) : Prop :=
  N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
    (initialEllipsoidLMIBlock x₀ N).PosDef ∧
    (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef ∧
    (costBoundLMIBlock Q R N L α).PosDef ∧
    ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef

theorem isNominalSdpFeasible_def {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (c : ι_x → n → ℝ) (d : ι_u → m → ℝ) (x₀ : n → ℝ)
    (Um : Matrix m T ℝ) (Xm Xp : Matrix n T ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    IsNominalSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε =
      (N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef ∧
        (costBoundLMIBlock Q R N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef) := by rfl

@[simp, grind =]
theorem isNominalSdpFeasible_iff {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ} :
    IsNominalSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε ↔
      N.IsSymm ∧ N.PosDef ∧ 0 < α ∧ 0 < η ∧ 0 < ε ∧
        (initialEllipsoidLMIBlock x₀ N).PosDef ∧
        (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef ∧
        (costBoundLMIBlock Q R N L α).PosDef ∧
        ∀ i : ι_x ⊕ ι_u, (constraintLMIBlock c d N L i).PosDef := by rfl

end NominalLMIBlocks

/-! ### 3. Schur Complements, Stein--Lyapunov Congruence, and Matrix Finsler Bridge -/

section SchurAndFinsler

private lemma posDef_add_posSemidef {ι : Type*}
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  refine Matrix.posDef_of_posDef_of_posSemidef_sub hA ?_
  simpa only [add_sub_cancel_left] using hB

private lemma posSemidef_mul_transpose_self {ι₁ ι₂ : Type*} [Finite ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) : (M * Mᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M

private lemma posSemidef_transpose_mul_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Finite ι₂]
    {P : Matrix ι₁ ι₁ ℝ} (hP : P.PosSemidef) (Z : Matrix ι₁ ι₂ ℝ) :
    (Zᵀ * P * Z).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same Z

private lemma posDef_transpose_mul_mul_of_injective {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {P : Matrix ι₁ ι₁ ℝ} (hP : P.PosDef) {Z : Matrix ι₁ ι₂ ℝ}
    (hZ : Function.Injective Z.mulVec) : (Zᵀ * P * Z).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same hZ

private lemma smul_one_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ} (hα : α ≠ 0) :
    (α • (1 : Matrix ι ι ℝ))⁻¹ = α⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hα, one_mul, one_smul]

/-- Square-root-free Schur-complement characterization of `costBoundLMIBlock`: for $\alpha > 0$
and $Q, R \succeq 0$, the block matrix $\begin{bmatrix} N & \Psi^\top \\ \Psi & \alpha I
\end{bmatrix}$ is positive definite if and only if
$N - \alpha^{-1} (N^\top Q N + L^\top R L) \succ 0$. -/
theorem costBoundLMIBlock_posDef_iff {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (costBoundLMIBlock Q R N L α).PosDef ↔
      (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)).PosDef := by
  have hα1 : (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosDef := Matrix.PosDef.one.smul hα
  rw [costBoundLMIBlock_def]
  have hblk :
      fromBlocks N (costWeightPsi Q R N L)ᵀ (costWeightPsi Q R N L)
          (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) =
        fromBlocks N (costWeightPsi Q R N L)ᵀ ((costWeightPsi Q R N L)ᵀ)ᵀ
          (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) := by
    rw [transpose_transpose]
  rw [hblk, Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂ _ _ hα1, smul_one_inv hα.ne',
    transpose_transpose, Matrix.mul_smul, smul_mul, Matrix.mul_one,
    costWeightPsi_transpose_mul_self hQ hR N L]

private lemma costBoundLMIBlock_inv_quadratic {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hS : (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)).PosDef) :
    let Y : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ := fromBlocks 0 0 (fromRows N L) 0
    let S : Matrix n n ℝ := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
    Y * (costBoundLMIBlock Q R N L α)⁻¹ * Yᵀ =
      fromBlocks 0 0 0 (fromRows N L * S⁻¹ * (fromRows N L)ᵀ) := by
  intro Y S
  let Ψ := costWeightPsi Q R N L
  have hΨ : Ψᵀ * Ψ = Nᵀ * Q * N + Lᵀ * R * L := costWeightPsi_transpose_mul_self hQ hR N L
  have hS_eq : S = N - α⁻¹ • (Ψᵀ * Ψ) := by rw [hΨ]
  let _ : Invertible S := hS.isUnit.invertible
  let G : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    fromBlocks S⁻¹ (-(α⁻¹ • (S⁻¹ * Ψᵀ))) (-(α⁻¹ • (Ψ * S⁻¹)))
      (α⁻¹ • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ) + (α⁻¹ * α⁻¹) • (Ψ * S⁻¹ * Ψᵀ))
  have hCinv : (costBoundLMIBlock Q R N L α)⁻¹ = G := by
    refine Matrix.inv_eq_right_inv ?_
    rw [costBoundLMIBlock_def]
    refine Eq.trans ?_ fromBlocks_one
    change fromBlocks N Ψᵀ Ψ (α • 1) * G = fromBlocks 1 0 0 1
    simp only [G, fromBlocks_multiply]
    congr 1
    · calc N * S⁻¹ + Ψᵀ * -(α⁻¹ • (Ψ * S⁻¹))
          = (N - α⁻¹ • (Ψᵀ * Ψ)) * S⁻¹ := by
            rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, sub_mul, smul_mul_assoc,
              ← sub_eq_add_neg]
        _ = S * S⁻¹ := by rw [← hS_eq]
        _ = 1 := Matrix.mul_inv_of_invertible S
    · calc N * -(α⁻¹ • (S⁻¹ * Ψᵀ)) + Ψᵀ * (α⁻¹ • 1 + (α⁻¹ * α⁻¹) • (Ψ * S⁻¹ * Ψᵀ))
          = -(α⁻¹ • ((N - α⁻¹ • (Ψᵀ * Ψ)) * S⁻¹ * Ψᵀ)) + α⁻¹ • Ψᵀ := by
            rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
              Matrix.mul_smul]
            simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, smul_sub, smul_smul,
              neg_sub]
            abel
        _ = -(α⁻¹ • (S * S⁻¹ * Ψᵀ)) + α⁻¹ • Ψᵀ := by rw [← hS_eq]
        _ = 0 := by rw [Matrix.mul_inv_of_invertible S, Matrix.one_mul, neg_add_cancel]
    · calc Ψ * S⁻¹ + (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * -(α⁻¹ • (Ψ * S⁻¹))
          = Ψ * S⁻¹ - (α * α⁻¹) • (Ψ * S⁻¹) := by
            rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
              ← sub_eq_add_neg]
        _ = 0 := by rw [mul_inv_cancel₀ hα.ne', one_smul, sub_self]
    · calc Ψ * -(α⁻¹ • (S⁻¹ * Ψᵀ)) +
            (α • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) * (α⁻¹ • 1 + (α⁻¹ * α⁻¹) • (Ψ * S⁻¹ * Ψᵀ))
          = -(α⁻¹ • (Ψ * S⁻¹ * Ψᵀ)) + (1 + α⁻¹ • (Ψ * S⁻¹ * Ψᵀ)) := by
            rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_add,
              smul_mul_smul_comm, mul_inv_cancel₀ hα.ne', one_smul, Matrix.one_mul,
              smul_mul_smul_comm, Matrix.one_mul, ← mul_assoc α α⁻¹ α⁻¹,
              mul_inv_cancel₀ hα.ne', one_mul]
        _ = 1 := by abel
  rw [hCinv]
  simp only [Y, G, fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero]

/-- Square-root-free two-block reduction of `nominalStabLMIBlock`: for symmetric $N$, $\alpha > 0$,
and $Q, R \succeq 0$, the five-by-five stability LMI holds if and only if
$S = N - \alpha^{-1} (N^\top Q N + L^\top R L) \succ 0$ and the reduced $(n \oplus (n \oplus m))$
block matrix $\mathrm{diag}(N - \eta I, -[N;\ L] S^{-1} [N;\ L]^\top) + \varepsilon D D^\top$ is
positive definite. -/
theorem nominalStabLMIBlock_posDef_iff {n m T : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hNs : N.IsSymm) (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef) :
    (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef ↔
      let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
      S.PosDef ∧
        (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0
            (-(fromRows N L * S⁻¹ * (fromRows N L)ᵀ)) +
          ε • (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ)).PosDef := by
  let D := ltiDataStack Um Xm Xp
  let Y : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ := fromBlocks 0 0 (fromRows N L) 0
  have hYT : Yᵀ = fromBlocks 0 (fromCols N Lᵀ) 0 0 := by
    simp only [Y, fromBlocks_transpose, transpose_zero, transpose_fromRows, hNs.eq]
  have hData :
      ε • (nominalDataOuterStack Um Xm Xp * (nominalDataOuterStack Um Xm Xp)ᵀ) =
        fromBlocks (ε • (D * Dᵀ)) 0 0 0 := by
    simp only [nominalDataOuterStack_def, transpose_fromRows, transpose_zero, fromRows_mul_fromCols,
      Matrix.mul_zero, Matrix.zero_mul, fromBlocks_smul, smul_zero, D]
  have hBlock :
      nominalStabLMIBlock Q R Um Xm Xp N L α η ε =
        fromBlocks (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0 0 + ε • (D * Dᵀ))
          Y Yᵀ (costBoundLMIBlock Q R N L α) := by
    rw [nominalStabLMIBlock_def, nominalStabBaseBlock_def, hData, ← hYT, fromBlocks_add]
    simp only [Y, add_zero]
  rw [hBlock, Matrix.posDef_fromBlocks_transpose_iff_of_posDef₂₂,
    costBoundLMIBlock_posDef_iff hα hQ hR]
  refine and_congr_right fun hS ↦ ?_
  rw [costBoundLMIBlock_inv_quadratic hα hQ hR hS, add_sub_right_comm]
  simp only [D, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, zero_add]

private lemma mulVec_injective_of_left_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {L : Matrix ι₂ ι₁ ℝ} {M : Matrix ι₁ ι₂ ℝ}
    (hLM : L * M = 1) : Function.Injective M.mulVec := by
  intro x y hxy
  calc x = (L * M) *ᵥ x := by rw [hLM, one_mulVec]
    _ = L *ᵥ (M *ᵥ x) := (mulVec_mulVec x L M).symm
    _ = L *ᵥ (M *ᵥ y) := by rw [hxy]
    _ = (L * M) *ᵥ y := mulVec_mulVec y L M
    _ = y := by rw [hLM, one_mulVec]

private lemma fromBlocks_mul_fromRows {l m n p T : Type*} [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix l n ℝ) (C : Matrix p m ℝ) (D : Matrix p n ℝ)
    (X : Matrix m T ℝ) (Y : Matrix n T ℝ) :
    fromBlocks A B C D * fromRows X Y = fromRows (A * X + B * Y) (C * X + D * Y) := by
  ext (i | j) t <;> simp [Matrix.mul_apply, Matrix.add_apply]

private lemma quad_fromRows_neg_schur {n m : Type*} [Fintype n] [Fintype m]
    (M₁₁ : Matrix n n ℝ) (N S_inv : Matrix n n ℝ) (L : Matrix m n ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    M₁₁ + (fromRows Aᵀ Bᵀ)ᵀ * (-(fromRows N L * S_inv * (fromRows N L)ᵀ)) * fromRows Aᵀ Bᵀ =
      M₁₁ - (A * N + B * L) * S_inv * (A * N + B * L)ᵀ := by
  have hAB_NL : (fromRows Aᵀ Bᵀ)ᵀ * fromRows N L = A * N + B * L := by
    rw [transpose_fromRows, transpose_transpose, transpose_transpose, fromCols_mul_fromRows]
  have hNL_AB : (fromRows N L)ᵀ * fromRows Aᵀ Bᵀ = (A * N + B * L)ᵀ := by
    rw [← hAB_NL, transpose_mul, transpose_transpose]
  rw [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
  congr 1
  calc (fromRows Aᵀ Bᵀ)ᵀ * (fromRows N L * S_inv * (fromRows N L)ᵀ) * fromRows Aᵀ Bᵀ
      = ((fromRows Aᵀ Bᵀ)ᵀ * fromRows N L) * S_inv * ((fromRows N L)ᵀ * fromRows Aᵀ Bᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = (A * N + B * L) * S_inv * (A * N + B * L)ᵀ := by rw [hAB_NL, hNL_AB]

/-- Congruence and Schur-complement bridge from `nominalStabLMIBlock` to the closed-loop Lyapunov
Schur block for any consistent system $(A, B) \in \Sigma_{\mathcal{D}}$. -/
theorem lyapunovSchurBlock_posDef_of_nominalStabLMIBlock {n m T : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hN : N.PosDef) (hα : 0 < α) (hη : 0 < η) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hStab : (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef)
    (hAB : (A, B) ∈ ltiConsistentSystems Um Xm Xp) :
    let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
    S.PosDef ∧
      (N - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ).PosDef ∧
      (fromBlocks S (A * N + B * L)ᵀ (A * N + B * L) N).PosDef := by
  have hNs : N.IsSymm := isHermitian_iff_isSymm.mp hN.isHermitian
  obtain ⟨hS, hRed⟩ := (nominalStabLMIBlock_posDef_iff hNs hα hQ hR).mp hStab
  let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
  let Z := ltiSystemStack A B
  have hZ_left : fromCols (1 : Matrix n n ℝ) (0 : Matrix n (n ⊕ m) ℝ) * Z = 1 := by
    simp only [Z, ltiSystemStack_def, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero]
  have hCong := posDef_transpose_mul_mul_of_injective hRed (mulVec_injective_of_left_inv hZ_left)
  have hQuad0 : Zᵀ * (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ) * Z = 0 :=
    mem_ltiConsistentSystems_iff_quad_eq_zero.mp hAB
  have hCong_eq :
      Zᵀ * (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0
          (-(fromRows N L * S⁻¹ * (fromRows N L)ᵀ)) +
        ε • (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ)) * Z =
        (N - η • (1 : Matrix n n ℝ)) - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ := by
    have h1 :
        Zᵀ * (ε • (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ)) * Z = 0 := by
      rw [Matrix.mul_smul, smul_mul, hQuad0, smul_zero]
    rw [Matrix.mul_add, Matrix.add_mul, h1, add_zero]
    simp only [Z, ltiSystemStack_def,
      Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows]
    exact quad_fromRows_neg_schur (N - η • (1 : Matrix n n ℝ)) N S⁻¹ L A B
  rw [hCong_eq] at hCong
  have hη1 : (η • (1 : Matrix n n ℝ)).PosSemidef := (Matrix.PosDef.one.smul hη).posSemidef
  have hSchur : (N - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ).PosDef := by
    have hadd := posDef_add_posSemidef hCong hη1
    have heq :
        (N - η • (1 : Matrix n n ℝ) - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ) +
          η • (1 : Matrix n n ℝ) =
        N - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ := by abel
    rwa [heq] at hadd
  have hBlk : (fromBlocks S (A * N + B * L)ᵀ (A * N + B * L) N).PosDef := by
    have htr :
        fromBlocks S (A * N + B * L)ᵀ (A * N + B * L) N =
          fromBlocks S (A * N + B * L)ᵀ ((A * N + B * L)ᵀ)ᵀ N := by
      rw [transpose_transpose]
    rw [htr, Matrix.posDef_fromBlocks_transpose_iff_of_posDef₁₁, transpose_transpose]
    exact ⟨hS, hSchur⟩
  exact ⟨hS, hSchur, hBlk⟩

/-- Change-of-variables congruence from the $(2 \times 2)$ Lyapunov Schur block to the closed-loop
Stein--Lyapunov inequality $P - (A + B K)^\top P (A + B K) - (Q + K^\top R K) \succ 0$ and Schur
stability of $A + B K$, where $P = \alpha N^{-1}$ and $K = L N^{-1}$. -/
theorem stein_lyapunov_posDef_of_lyapunovSchurBlock {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α : ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hN : N.PosDef) (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hBlk : (fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L))
      (A * N + B * L)ᵀ (A * N + B * L) N).PosDef) :
    let P := α • N⁻¹
    let K := L * N⁻¹
    (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)).PosDef ∧
      (A + B * K).IsSchurStable := by
  let _ : Invertible N := hN.isUnit.invertible
  let P := α • N⁻¹
  let K := L * N⁻¹
  have hNs : N.IsSymm := isHermitian_iff_isSymm.mp hN.isHermitian
  have hNinvs : (N⁻¹).IsSymm := isHermitian_iff_isSymm.mp hN.inv.isHermitian
  have htr :
      fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) (A * N + B * L)ᵀ (A * N + B * L) N =
        fromBlocks (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L))
          (A * N + B * L)ᵀ ((A * N + B * L)ᵀ)ᵀ N := by
    rw [transpose_transpose]
  rw [htr] at hBlk
  have hMid := (Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₂₂ _ _ hN).mp hBlk
  rw [transpose_transpose] at hMid
  have hNinv_inj : Function.Injective (N⁻¹).mulVec :=
    mulVec_injective_of_left_inv (Matrix.mul_inv_of_invertible N)
  have hCong := (posDef_transpose_mul_mul_of_injective hMid hNinv_inj).smul hα
  have hABK : (A * N + B * L) * N⁻¹ = A + B * K := by
    rw [add_mul, Matrix.mul_assoc A N N⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one,
      Matrix.mul_assoc B L N⁻¹]
  have hABKT : N⁻¹ * (A * N + B * L)ᵀ = (A + B * K)ᵀ := by
    calc N⁻¹ * (A * N + B * L)ᵀ
        = ((A * N + B * L) * (N⁻¹)ᵀ)ᵀ := (transpose_mul _ _).symm
      _ = ((A * N + B * L) * N⁻¹)ᵀ := by rw [hNinvs.eq]
      _ = (A + B * K)ᵀ := by rw [hABK]
  have hEq :
      α • ((N⁻¹)ᵀ * ((N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)) -
          (A * N + B * L)ᵀ * N⁻¹ * (A * N + B * L)) * N⁻¹) =
        P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K) := by
    rw [hNinvs.eq, hNs.eq]
    have h1 : N⁻¹ * N * N⁻¹ = N⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have h2 : N⁻¹ * (N * Q * N + Lᵀ * R * L) * N⁻¹ = Q + Kᵀ * R * K := by
      have hKT : N⁻¹ * Lᵀ = Kᵀ := by
        calc N⁻¹ * Lᵀ = (L * (N⁻¹)ᵀ)ᵀ := (transpose_mul _ _).symm
          _ = Kᵀ := by rw [hNinvs.eq]
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc N⁻¹ * (N * Q * N) * N⁻¹
            = (N⁻¹ * N) * Q * (N * N⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Q := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible,
                Matrix.one_mul, Matrix.mul_one]
      · calc N⁻¹ * (Lᵀ * R * L) * N⁻¹
            = (N⁻¹ * Lᵀ) * R * (L * N⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Kᵀ * R * K := by rw [hKT]
    have h3 :
        N⁻¹ * ((A * N + B * L)ᵀ * N⁻¹ * (A * N + B * L)) * N⁻¹ =
          (A + B * K)ᵀ * N⁻¹ * (A + B * K) := by
      calc N⁻¹ * ((A * N + B * L)ᵀ * N⁻¹ * (A * N + B * L)) * N⁻¹
          = (N⁻¹ * (A * N + B * L)ᵀ) * N⁻¹ * ((A * N + B * L) * N⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (A + B * K)ᵀ * N⁻¹ * (A + B * K) := by rw [hABKT, hABK]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, smul_mul, h1, h2, h3, smul_sub, smul_sub, smul_smul,
      mul_inv_cancel₀ hα.ne', one_smul]
    have hP : α • ((A + B * K)ᵀ * N⁻¹ * (A + B * K)) = (A + B * K)ᵀ * P * (A + B * K) := by
      simp only [P, Matrix.mul_smul, smul_mul]
    rw [hP, sub_right_comm]
  rw [hEq] at hCong
  have hQR_psd : (Q + Kᵀ * R * K).PosSemidef := hQ.add (posSemidef_transpose_mul_mul hR K)
  have hSteinPosDef : (steinLinearMap (A + B * K) P).PosDef := by
    have hadd := posDef_add_posSemidef hCong hQR_psd
    have hst :
        (P - (A + B * K)ᵀ * P * (A + B * K) - (Q + Kᵀ * R * K)) + (Q + Kᵀ * R * K) =
          steinLinearMap (A + B * K) P := by
      rw [Matrix.steinLinearMap_apply, sub_add_cancel]
    rwa [hst] at hadd
  have hStable : (A + B * K).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, steinLinearMap (A + B * K) P, hN.inv.smul hα, hSteinPosDef, rfl⟩
  exact ⟨hCong, hStable⟩

/-- Matrix Finsler equivalence for the nominal data-driven Schur block: when $n$ is nonempty,
$N$ is symmetric, $S \succ 0$, and there exists a consistent system $(A_0, B_0) \in
\Sigma_{\mathcal{D}}$ satisfying the strict Schur inequality at margin $\eta$, nonnegativity of
$(N - \eta I) - (A N + B L) S^{-1} (A N + B L)^\top$ across all $(A, B) \in \Sigma_{\mathcal{D}}$
is equivalent to existence of a scalar multiplier $\varepsilon \in \mathbb{R}$ making the stacked
data block positive semidefinite. -/
theorem nominal_finsler_iff {n m T : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [Nonempty n]
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N S : Matrix n n ℝ} {L : Matrix m n ℝ} {η : ℝ}
    (hNs : N.IsSymm) (hS : S.PosDef)
    (hSlater : ∃ AB₀ ∈ ltiConsistentSystems Um Xm Xp,
      ((N - η • (1 : Matrix n n ℝ)) -
        (AB₀.1 * N + AB₀.2 * L) * S⁻¹ * (AB₀.1 * N + AB₀.2 * L)ᵀ).PosDef) :
    (∀ AB ∈ ltiConsistentSystems Um Xm Xp,
      ((N - η • (1 : Matrix n n ℝ)) -
        (AB.1 * N + AB.2 * L) * S⁻¹ * (AB.1 * N + AB.2 * L)ᵀ).PosSemidef) ↔
      ∃ ε : ℝ,
        (fromBlocks (N - η • (1 : Matrix n n ℝ)) 0 0
            (-(fromRows N L * S⁻¹ * (fromRows N L)ᵀ)) +
          ε • (ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ)).PosSemidef := by
  rcases hSlater with ⟨⟨A₀, B₀⟩, hAB₀, hPos₀⟩
  let V : Matrix (n ⊕ m) T ℝ := fromRows (-Xm) (-Um)
  let M₁₁ : Matrix n n ℝ := N - η • (1 : Matrix n n ℝ)
  let M₂₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ := -(fromRows N L * S⁻¹ * (fromRows N L)ᵀ)
  let Ξ₁₁ : Matrix n n ℝ := -(Xp * Xpᵀ)
  let Ξ₁₂ : Matrix n (n ⊕ m) ℝ := -(Xp * Vᵀ)
  let Ξ₂₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ := -(V * Vᵀ)
  let G₀ : Matrix (n ⊕ m) n ℝ := fromRows A₀ᵀ B₀ᵀ
  have hM₁₁ : M₁₁.IsSymm := hNs.sub (isSymm_one.smul η)
  have hM₂₂ : (-M₂₂).PosSemidef := by
    simp only [M₂₂, neg_neg]
    have htr : fromRows N L * S⁻¹ * (fromRows N L)ᵀ =
        ((fromRows N L)ᵀ)ᵀ * S⁻¹ * (fromRows N L)ᵀ := by rw [transpose_transpose]
    rw [htr]
    exact posSemidef_transpose_mul_mul hS.inv.posSemidef (fromRows N L)ᵀ
  have hΞ₂₂ : (-Ξ₂₂).PosSemidef := by
    simpa only [Ξ₂₂, neg_neg] using posSemidef_mul_transpose_self V
  have hXp : Xp = -(G₀ᵀ * V) := by
    have hcons : Xp = A₀ * Xm + B₀ * Um := mem_ltiConsistentSystems_iff.mp hAB₀
    have hmul : G₀ᵀ * V = -(A₀ * Xm + B₀ * Um) := by
      simp only [G₀, V, transpose_fromRows, transpose_transpose, fromCols_mul_fromRows,
        Matrix.mul_neg, neg_add_rev]
      abel
    rw [hmul, neg_neg, hcons]
  have hΞ₂₂_symm : Ξ₂₂.IsSymm := by simp [Ξ₂₂, Matrix.IsSymm, transpose_mul]
  have hΞ₁₂ : Ξ₁₂ = -(G₀ᵀ * Ξ₂₂) := by
    calc Ξ₁₂ = -(-(G₀ᵀ * V) * Vᵀ) := by rw [← hXp]
      _ = G₀ᵀ * (V * Vᵀ) := by rw [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(G₀ᵀ * Ξ₂₂) := by simp only [Ξ₂₂, Matrix.mul_neg, neg_neg]
  have hΞ₁₂T : Ξ₁₂ᵀ = -(Ξ₂₂ * G₀) := by
    rw [hΞ₁₂, transpose_neg, transpose_mul, transpose_transpose, hΞ₂₂_symm.eq]
  have hΞ₁₁_eq : Ξ₁₁ = G₀ᵀ * Ξ₂₂ * G₀ := by
    calc Ξ₁₁ = -(-(G₀ᵀ * V) * (-(G₀ᵀ * V))ᵀ) := by rw [← hXp]
      _ = -(G₀ᵀ * (V * Vᵀ) * G₀) := by
          rw [transpose_neg, transpose_mul, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
            neg_neg]
          simp only [Matrix.mul_assoc]
      _ = G₀ᵀ * Ξ₂₂ * G₀ := by simp only [Ξ₂₂, Matrix.mul_neg, Matrix.neg_mul]
  have hΞ₁₁_pinv : Ξ₁₁ - Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = 0 := by
    have hprod : Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ = G₀ᵀ * Ξ₂₂ * G₀ := by
      calc Ξ₁₂ * Ξ₂₂.pinv * Ξ₁₂ᵀ
          = -(G₀ᵀ * Ξ₂₂) * Ξ₂₂.pinv * -(Ξ₂₂ * G₀) := by rw [hΞ₁₂T, hΞ₁₂]
        _ = (G₀ᵀ * Ξ₂₂) * Ξ₂₂.pinv * (Ξ₂₂ * G₀) := by
            rw [Matrix.neg_mul (G₀ᵀ * Ξ₂₂), Matrix.mul_neg,
              Matrix.neg_mul ((G₀ᵀ * Ξ₂₂) * Ξ₂₂.pinv), neg_neg]
        _ = G₀ᵀ * (Ξ₂₂ * Ξ₂₂.pinv * Ξ₂₂) * G₀ := by simp only [Matrix.mul_assoc]
        _ = G₀ᵀ * Ξ₂₂ * G₀ := by rw [Matrix.mul_pinv_mul_self]
    rw [hΞ₁₁_eq, hprod, sub_self]
  have hG : ∃ G : Matrix (n ⊕ m) n ℝ, (M₁₁ + Gᵀ * M₂₂ * G).PosDef ∧ Ξ₂₂ * G = Ξ₁₂ᵀ := by
    refine ⟨-G₀, ?_, ?_⟩
    · rw [transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        quad_fromRows_neg_schur M₁₁ N S⁻¹ L A₀ B₀]
      exact hPos₀
    · rw [Matrix.mul_neg, hΞ₁₂T]
  have hΞ_block :
      fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ =
        -(ltiDataStack Um Xm Xp * (ltiDataStack Um Xm Xp)ᵀ) := by
    have hT : Ξ₁₂ᵀ = -(V * Xpᵀ) := by
      simp only [Ξ₁₂, transpose_neg, transpose_mul, transpose_transpose]
    rw [hT, ltiDataStack_def, transpose_fromRows, fromRows_mul_fromCols, fromBlocks_neg]
  have hWaarde := lemma_waarde hM₁₁ hM₂₂ hΞ₂₂ hΞ₁₁_pinv hG
  trans (∀ Z : Matrix (n ⊕ m) n ℝ,
      (fromRows (1 : Matrix n n ℝ) Z)ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
          fromRows (1 : Matrix n n ℝ) Z = 0 →
        ((fromRows (1 : Matrix n n ℝ) Z)ᵀ * fromBlocks M₁₁ 0 0 M₂₂ *
          fromRows (1 : Matrix n n ℝ) Z).PosSemidef)
  · constructor
    · intro hAll Z hZ0
      let A : Matrix n n ℝ := (Z.submatrix Sum.inl id)ᵀ
      let B : Matrix n m ℝ := (Z.submatrix Sum.inr id)ᵀ
      have hZ_eq : fromRows Aᵀ Bᵀ = Z := by ext (i | j) k <;> rfl
      have hSys : fromRows (1 : Matrix n n ℝ) Z = ltiSystemStack A B := by
        rw [← hZ_eq, ltiSystemStack_def]
      have hAB : (A, B) ∈ ltiConsistentSystems Um Xm Xp := by
        rw [mem_ltiConsistentSystems_iff_quad_eq_zero]
        rw [hSys, hΞ_block, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero] at hZ0
        exact hZ0
      rw [← hZ_eq, Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows,
        quad_fromRows_neg_schur M₁₁ N S⁻¹ L A B]
      exact hAll (A, B) hAB
    · intro hAll ⟨A, B⟩ hAB
      have h0 :
          (fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ))ᵀ * fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ *
            fromRows (1 : Matrix n n ℝ) (fromRows Aᵀ Bᵀ) = 0 := by
        rw [hΞ_block, Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero, ← ltiSystemStack_def]
        exact mem_ltiConsistentSystems_iff_quad_eq_zero.mp hAB
      have hpsd := hAll (fromRows Aᵀ Bᵀ) h0
      rwa [Matrix.fromRows_one_transpose_mul_fromBlocks_diag_mul_fromRows,
        quad_fromRows_neg_schur M₁₁ N S⁻¹ L A B] at hpsd
  · rw [hWaarde]
    refine exists_congr fun ε ↦ ?_
    rw [hΞ_block, smul_neg, sub_neg_eq_add]

/-- Existence of a positive multiplier $\varepsilon > 0$ making `nominalStabLMIBlock` strictly
positive definite whenever $(A, B) \in \Sigma_{\mathcal{D}}$ satisfies the strict Schur inequality
with margin $\eta$ and the input-state excitation matrix $[-X_-;\ -U_-]$ has positive definite Gram
matrix. -/
theorem exists_eps_nominalStabLMIBlock_posDef {n m T : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η : ℝ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : (A, B) ∈ ltiConsistentSystems Um Xm Xp)
    (hN : N.PosDef) (hα : 0 < α) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hS : (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)).PosDef)
    (hSchur : ((N - η • (1 : Matrix n n ℝ)) -
      (A * N + B * L) * (N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L))⁻¹ * (A * N + B * L)ᵀ).PosDef)
    (hVV : (fromRows (-Xm) (-Um) * (fromRows (-Xm) (-Um))ᵀ).PosDef) :
    ∃ ε > 0, (nominalStabLMIBlock Q R Um Xm Xp N L α η ε).PosDef := by
  have hNs : N.IsSymm := isHermitian_iff_isSymm.mp hN.isHermitian
  let S := N - α⁻¹ • (Nᵀ * Q * N + Lᵀ * R * L)
  let V : Matrix (n ⊕ m) T ℝ := fromRows (-Xm) (-Um)
  let D : Matrix (n ⊕ (n ⊕ m)) T ℝ := ltiDataStack Um Xm Xp
  let M₁₁ : Matrix n n ℝ := N - η • (1 : Matrix n n ℝ)
  let M₂₂ : Matrix (n ⊕ m) (n ⊕ m) ℝ := -(fromRows N L * S⁻¹ * (fromRows N L)ᵀ)
  let F : Matrix n (n ⊕ m) ℝ := fromCols A B
  let U : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ := fromBlocks 1 F 0 1
  let Uinv : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ := fromBlocks 1 (-F) 0 1
  have hUinv_mul : Uinv * U = 1 := by
    simp only [U, Uinv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, add_neg_cancel, fromBlocks_one]
  have hUD : U * D = fromRows 0 V := by
    have hcons : Xp = A * Xm + B * Um := mem_ltiConsistentSystems_iff.mp hAB
    have hFV : F * V = -Xp := by
      simp only [F, V, fromCols_mul_fromRows, Matrix.mul_neg, hcons, neg_add_rev]
      abel
    rw [show D = fromRows Xp V from ltiDataStack_def Um Xm Xp, fromBlocks_mul_fromRows,
      Matrix.one_mul, Matrix.zero_mul, Matrix.one_mul, zero_add, hFV, add_neg_cancel]
  have hM₂₂_symm : M₂₂.IsSymm := by
    have hSinvs : (S⁻¹).IsSymm := isHermitian_iff_isSymm.mp hS.inv.isHermitian
    rw [Matrix.IsSymm]
    simp only [M₂₂, transpose_neg, transpose_mul, transpose_transpose, hSinvs.eq, Matrix.mul_assoc]
  have hP₁₁_eq : M₁₁ + F * M₂₂ * Fᵀ =
      M₁₁ - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ := by
    have hFT : F = (fromRows Aᵀ Bᵀ)ᵀ := by
      rw [transpose_fromRows, transpose_transpose, transpose_transpose]
    rw [hFT, transpose_transpose]
    exact quad_fromRows_neg_schur M₁₁ N S⁻¹ L A B
  let P₁₁ := M₁₁ - (A * N + B * L) * S⁻¹ * (A * N + B * L)ᵀ
  let Y := F * M₂₂
  let R₀ : Matrix (n ⊕ m) (n ⊕ m) ℝ := Yᵀ * P₁₁⁻¹ * Y - M₂₂
  have hR₀_symm : (R₀ + 1).IsSymm := by
    have hP₁₁invs : (P₁₁⁻¹).IsSymm := isHermitian_iff_isSymm.mp hSchur.inv.isHermitian
    have hYPY : (Yᵀ * P₁₁⁻¹ * Y).IsSymm := by
      rw [Matrix.IsSymm]
      simp only [transpose_mul, transpose_transpose, hP₁₁invs.eq, Matrix.mul_assoc]
    exact (hYPY.sub hM₂₂_symm).add isSymm_one
  have hker : ∀ v : n ⊕ m → ℝ, (V * Vᵀ) *ᵥ v = 0 → (R₀ + 1) *ᵥ v = 0 := by
    intro v hv
    have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < v ⬝ᵥ (V * Vᵀ) *ᵥ v := by
        simpa only [star_trivial] using hVV.dotProduct_mulVec_pos hne
      rw [hv, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [hv0, mulVec_zero]
  obtain ⟨ε, hε, hε_psd⟩ :=
    Matrix.PosSemidef.exists_pos_smul_sub_posSemidef_of_ker_subset hVV.posSemidef hR₀_symm hker
  refine ⟨ε, hε, ?_⟩
  rw [nominalStabLMIBlock_posDef_iff hNs hα hQ hR]
  refine ⟨hS, ?_⟩
  have hSchur₂ : ((M₂₂ + ε • (V * Vᵀ)) - Yᵀ * P₁₁⁻¹ * Y).PosDef := by
    refine Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one ?_
    have heq :
        ((M₂₂ + ε • (V * Vᵀ)) - Yᵀ * P₁₁⁻¹ * Y) - 1 = ε • (V * Vᵀ) - (R₀ + 1) := by
      simp only [R₀]
      abel
    rwa [heq]
  have hConjPosDef : (fromBlocks P₁₁ Y Yᵀ (M₂₂ + ε • (V * Vᵀ))).PosDef :=
    (Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₁₁ hSchur Y (M₂₂ + ε • (V * Vᵀ))).mpr hSchur₂
  have hConj_eq :
      U * (fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ)) * Uᵀ =
        fromBlocks P₁₁ Y Yᵀ (M₂₂ + ε • (V * Vᵀ)) := by
    have hUDD : U * (ε • (D * Dᵀ)) * Uᵀ = fromBlocks 0 0 0 (ε • (V * Vᵀ)) := by
      calc U * (ε • (D * Dᵀ)) * Uᵀ
          = ε • ((U * D) * (U * D)ᵀ) := by
            simp only [Matrix.mul_smul, smul_mul, transpose_mul, Matrix.mul_assoc]
        _ = ε • (fromRows (0 : Matrix n T ℝ) V * (fromRows (0 : Matrix n T ℝ) V)ᵀ) := by rw [hUD]
        _ = fromBlocks 0 0 0 (ε • (V * Vᵀ)) := by
            simp only [transpose_fromRows, transpose_zero, fromRows_mul_fromCols, Matrix.zero_mul,
              Matrix.mul_zero, fromBlocks_smul, smul_zero]
    have hUMU : U * fromBlocks M₁₁ 0 0 M₂₂ * Uᵀ = fromBlocks P₁₁ Y Yᵀ M₂₂ := by
      have hYT : M₂₂ * Fᵀ = Yᵀ := by
        simp only [Y, transpose_mul, hM₂₂_symm.eq]
      simp only [U, fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [hP₁₁_eq, hYT]
    rw [Matrix.mul_add, Matrix.add_mul, hUMU, hUDD, fromBlocks_add]
    simp only [add_zero]
  rw [← hConj_eq] at hConjPosDef
  have hUinvT_mul : Uᵀ * Uinvᵀ = 1 := by rw [← transpose_mul, hUinv_mul, transpose_one]
  have hBack := posDef_transpose_mul_mul_of_injective hConjPosDef
    (mulVec_injective_of_left_inv hUinvT_mul)
  have hCancel :
      (Uinvᵀ)ᵀ * (U * (fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ)) * Uᵀ) * Uinvᵀ =
        fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ) := by
    rw [transpose_transpose]
    calc Uinv * (U * (fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ)) * Uᵀ) * Uinvᵀ
        = (Uinv * U) * (fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ)) * (Uinv * U)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = fromBlocks M₁₁ 0 0 M₂₂ + ε • (D * Dᵀ) := by
          rw [hUinv_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rwa [hCancel] at hBack

end SchurAndFinsler

/-! ### 4. Main Nominal Data-Driven MPC Theorem -/

section MainTheorem

/-- **Theorem 3.2: Nominal LMI-based data-driven MPC synthesis**: if $Q \succ 0$, $R \succ 0$, and
$(N, L, \alpha, \eta, \varepsilon)$ is feasible for `IsNominalSdpFeasible`, then the feedback gain
$K = L N^{-1}$ and Lyapunov matrix $P = \alpha N^{-1}$ certify data informativity for nominal MPC
and, for every consistent system $(A, B) \in \Sigma_{\mathcal{D}}$, establish Schur stability of
$A + B K$, asymptotic convergence $x(k) \to 0$, one-step quadratic Lyapunov decrease (strict away
from $0$), state and input constraint satisfaction at all times $k \ge 0$, stage-cost summability,
and strict infinite-horizon cost bound $J \le x_0^\top P x_0 < \alpha$. -/
theorem theorem1_nominal {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsNominalSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε) :
    let K := L * N⁻¹
    let P := α • N⁻¹
    IsInformativeForNominalMPC Q R c d x₀ Um Xm Xp α ∧
    ∀ AB ∈ ltiConsistentSystems Um Xm Xp,
      (AB.1 + AB.2 * K).IsSchurStable ∧
      Tendsto (ltiClosedLoopTrajectory AB.1 AB.2 K x₀) atTop (𝓝 0) ∧
      (∀ k : ℕ,
        let xk := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k
        let xk1 := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1)
        xk1 ⬝ᵥ P *ᵥ xk1 - xk ⬝ᵥ P *ᵥ xk ≤ -stageCost Q R xk (K *ᵥ xk)) ∧
      (∀ k : ℕ,
        let xk := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k
        xk ≠ 0 →
          ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1) ⬝ᵥ P *ᵥ
            ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1) - xk ⬝ᵥ P *ᵥ xk <
            -stageCost Q R xk (K *ᵥ xk)) ∧
      (∀ k : ℕ,
        ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ stateConstraintSet c ∧
        K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ inputConstraintSet d) ∧
      Summable (fun k : ℕ ↦ stageCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)
        (K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)) ∧
      infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
        (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
      infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
        (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) < α := by
  rcases (isNominalSdpFeasible_iff.mp hfeas) with
    ⟨_hNs, hN, hα, hη, _hε, hInit, hStab, _hCost, hConstr⟩
  let K := L * N⁻¹
  let P := α • N⁻¹
  have hP : P.PosDef := hN.inv.smul hα
  have hV0 : x₀ ⬝ᵥ P *ᵥ x₀ < α := ((initialEllipsoidLMIBlock_posDef_iff hα).mp hInit).2
  have hPerSys :
      ∀ AB ∈ ltiConsistentSystems Um Xm Xp,
        (AB.1 + AB.2 * K).IsSchurStable ∧
        Tendsto (ltiClosedLoopTrajectory AB.1 AB.2 K x₀) atTop (𝓝 0) ∧
        (∀ k : ℕ,
          let xk := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k
          let xk1 := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1)
          xk1 ⬝ᵥ P *ᵥ xk1 - xk ⬝ᵥ P *ᵥ xk ≤ -stageCost Q R xk (K *ᵥ xk)) ∧
        (∀ k : ℕ,
          let xk := ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k
          xk ≠ 0 →
            ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1) ⬝ᵥ P *ᵥ
              ltiClosedLoopTrajectory AB.1 AB.2 K x₀ (k + 1) - xk ⬝ᵥ P *ᵥ xk <
              -stageCost Q R xk (K *ᵥ xk)) ∧
        (∀ k : ℕ,
          ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ stateConstraintSet c ∧
          K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k ∈ inputConstraintSet d) ∧
        Summable (fun k : ℕ ↦ stageCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)
          (K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k)) ∧
        infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
          (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ ∧
        infiniteHorizonCost Q R (ltiClosedLoopTrajectory AB.1 AB.2 K x₀)
          (fun k ↦ K *ᵥ ltiClosedLoopTrajectory AB.1 AB.2 K x₀ k) < α := by
    intro ⟨A, B⟩ hAB
    obtain ⟨_hS, _hSchur, hBlk⟩ :=
      lyapunovSchurBlock_posDef_of_nominalStabLMIBlock hN hα hη hQ.posSemidef hR.posSemidef
        hStab hAB
    obtain ⟨hStein, hStable⟩ :=
      stein_lyapunov_posDef_of_lyapunovSchurBlock hN hα hQ.posSemidef hR.posSemidef hBlk
    let x := ltiClosedLoopTrajectory A B K x₀
    have hstep : ∀ k : ℕ,
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k ≤ -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k
      simpa only [x, ltiClosedLoopTrajectory_succ] using
        (lyapunov_step_of_stein_posDef hStein (x k)).1
    have hstrict : ∀ k : ℕ, x k ≠ 0 →
        x (k + 1) ⬝ᵥ P *ᵥ x (k + 1) - x k ⬝ᵥ P *ᵥ x k < -stageCost Q R (x k) (K *ᵥ x k) := by
      intro k hxk
      simpa only [x, ltiClosedLoopTrajectory_succ] using
        (lyapunov_step_of_stein_posDef hStein (x k)).2 hxk
    have hV0' : x 0 ⬝ᵥ P *ᵥ x 0 < α := by simpa only [x, ltiClosedLoopTrajectory_zero] using hV0
    obtain ⟨hellip, hsum, hJ_le, hJ_lt⟩ :=
      infiniteHorizonCost_lt_of_lyapunov_decay hP hQ.posSemidef hR.posSemidef
        (u := fun k ↦ K *ᵥ x k) hV0' hstep
    have hJ_le' : infiniteHorizonCost Q R x (fun k ↦ K *ᵥ x k) ≤ x₀ ⬝ᵥ P *ᵥ x₀ := by
      simpa only [x, ltiClosedLoopTrajectory_zero] using hJ_le
    have htend : Tendsto x atTop (𝓝 0) :=
      tendsto_zero_of_summable_stageCost hQ hR.posSemidef hsum
    have hcon : ∀ k : ℕ, x k ∈ stateConstraintSet c ∧ K *ᵥ x k ∈ inputConstraintSet d :=
      fun k ↦ closedLoop_constraints_of_lmi hN hα hConstr (hellip k)
    exact ⟨hStable, htend, hstep, hstrict, hcon, hsum, hJ_le', hJ_lt⟩
  refine ⟨?_, hPerSys⟩
  rw [isInformativeForNominalMPC_iff]
  refine ⟨hα, K, fun AB hAB ↦ ?_⟩
  obtain ⟨hStable, _htend, _hstep, _hstrict, hcon, hsum, _hJ_le, hJ_lt⟩ := hPerSys AB hAB
  exact mem_mpcCertifiedSystems_iff.mpr ⟨hStable, hcon, hsum, hJ_lt.le⟩

end MainTheorem

/-! ### 5. Online Recursive State Feasibility and Measurement-Append Updates -/

section OnlineUpdates

/-- Online recursive feasibility of the nominal SDP along any consistent closed-loop trajectory:
every closed-loop state $x(k)$ remains feasible for `IsNominalSdpFeasible` with the identical
decision tuple $(N, L, \alpha, \eta, \varepsilon)$. -/
theorem IsNominalSdpFeasible.along_trajectory {n m T ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um : Matrix m T ℝ} {Xm Xp : Matrix n T ℝ}
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsNominalSdpFeasible Q R c d x₀ Um Xm Xp N L α η ε)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {AB : Matrix n n ℝ × Matrix n m ℝ} (hAB : AB ∈ ltiConsistentSystems Um Xm Xp)
    (k : ℕ) :
    IsNominalSdpFeasible Q R c d (ltiClosedLoopTrajectory AB.1 AB.2 (L * N⁻¹) x₀ k)
      Um Xm Xp N L α η ε := by
  rcases (isNominalSdpFeasible_iff.mp hfeas) with
    ⟨hNs, hN, hα, hη, hε, hInit, hStab, hCost, hConstr⟩
  let K := L * N⁻¹
  let P := α • N⁻¹
  let x := ltiClosedLoopTrajectory AB.1 AB.2 K x₀
  have hV0 : x 0 ⬝ᵥ P *ᵥ x 0 < α := by
    simpa only [x, ltiClosedLoopTrajectory_zero] using
      ((initialEllipsoidLMIBlock_posDef_iff hα).mp hInit).2
  obtain ⟨_hS, _hSchur, hBlk⟩ :=
    lyapunovSchurBlock_posDef_of_nominalStabLMIBlock hN hα hη hQ hR hStab hAB
  obtain ⟨hStein, _hStable⟩ :=
    stein_lyapunov_posDef_of_lyapunovSchurBlock hN hα hQ hR hBlk
  have hVk : x k ⬝ᵥ P *ᵥ x k ≤ x 0 ⬝ᵥ P *ᵥ x 0 := by
    induction k with
    | zero => exact le_rfl
    | succ j ih =>
      have hstep :
          x (j + 1) ⬝ᵥ P *ᵥ x (j + 1) - x j ⬝ᵥ P *ᵥ x j ≤
            -stageCost Q R (x j) (K *ᵥ x j) := by
        simpa only [x, ltiClosedLoopTrajectory_succ] using
          (lyapunov_step_of_stein_posDef hStein (x j)).1
      have hsc : 0 ≤ stageCost Q R (x j) (K *ᵥ x j) := stageCost_nonneg hQ hR (x j) (K *ᵥ x j)
      linarith
  have hInit_k : (initialEllipsoidLMIBlock (x k) N).PosDef :=
    (initialEllipsoidLMIBlock_posDef_iff hα).mpr ⟨hN, hVk.trans_lt hV0⟩
  exact isNominalSdpFeasible_iff.mpr ⟨hNs, hN, hα, hη, hε, hInit_k, hStab, hCost, hConstr⟩

/-- Appending additional input-state experiment columns refines the consistent system set by
intersection: $\Sigma_{\mathcal{D}_1 \cup \mathcal{D}_2} =
\Sigma_{\mathcal{D}_1} \cap \Sigma_{\mathcal{D}_2}$. -/
@[simp]
theorem ltiConsistentSystems_fromCols {n m T₁ T₂ : Type*} [Fintype n] [Fintype m]
    (Um₁ : Matrix m T₁ ℝ) (Um₂ : Matrix m T₂ ℝ)
    (Xm₁ : Matrix n T₁ ℝ) (Xm₂ : Matrix n T₂ ℝ)
    (Xp₁ : Matrix n T₁ ℝ) (Xp₂ : Matrix n T₂ ℝ) :
    ltiConsistentSystems (fromCols Um₁ Um₂) (fromCols Xm₁ Xm₂) (fromCols Xp₁ Xp₂) =
      ltiConsistentSystems Um₁ Xm₁ Xp₁ ∩ ltiConsistentSystems Um₂ Xm₂ Xp₂ := by
  ext ⟨A, B⟩
  simp only [mem_ltiConsistentSystems_iff, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i t₁
      have ht := congrFun (congrFun h i) (Sum.inl t₁)
      simpa [Matrix.add_apply, Matrix.mul_apply] using ht
    · ext i t₂
      have ht := congrFun (congrFun h i) (Sum.inr t₂)
      simpa [Matrix.add_apply, Matrix.mul_apply] using ht
  · rintro ⟨h₁, h₂⟩
    ext i (t₁ | t₂)
    · have ht := congrFun (congrFun h₁ i) t₁
      simpa [Matrix.add_apply, Matrix.mul_apply] using ht
    · have ht := congrFun (congrFun h₂ i) t₂
      simpa [Matrix.add_apply, Matrix.mul_apply] using ht

/-- Column-block decomposition of `nominalDataOuterStack` under horizontal concatenation of
experiment matrices. -/
theorem nominalDataOuterStack_fromCols {n m T₁ T₂ : Type*}
    (Um₁ : Matrix m T₁ ℝ) (Um₂ : Matrix m T₂ ℝ)
    (Xm₁ : Matrix n T₁ ℝ) (Xm₂ : Matrix n T₂ ℝ)
    (Xp₁ : Matrix n T₁ ℝ) (Xp₂ : Matrix n T₂ ℝ) :
    nominalDataOuterStack (fromCols Um₁ Um₂) (fromCols Xm₁ Xm₂) (fromCols Xp₁ Xp₂) =
      fromCols (nominalDataOuterStack Um₁ Xm₁ Xp₁) (nominalDataOuterStack Um₂ Xm₂ Xp₂) := by
  ext (r | r) (t₁ | t₂) <;>
    rcases r with i | (i | j) <;>
    simp [nominalDataOuterStack_def, ltiDataStack_def]

/-- Online measurement-append identity for `nominalStabLMIBlock`: appending new experiment columns
$(U_{-,2}, X_{-,2}, X_{+,2})$ updates only the data outer-product term while leaving the base block
unchanged. -/
theorem nominalStabLMIBlock_fromCols {n m T₁ T₂ : Type*}
    [Fintype n] [Fintype m] [Fintype T₁] [Fintype T₂] [DecidableEq n] [DecidableEq m]
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Um₁ : Matrix m T₁ ℝ) (Um₂ : Matrix m T₂ ℝ)
    (Xm₁ : Matrix n T₁ ℝ) (Xm₂ : Matrix n T₂ ℝ)
    (Xp₁ : Matrix n T₁ ℝ) (Xp₂ : Matrix n T₂ ℝ)
    (N : Matrix n n ℝ) (L : Matrix m n ℝ) (α η ε : ℝ) :
    nominalStabLMIBlock Q R (fromCols Um₁ Um₂) (fromCols Xm₁ Xm₂) (fromCols Xp₁ Xp₂)
        N L α η ε =
      nominalStabLMIBlock Q R Um₁ Xm₁ Xp₁ N L α η ε +
        ε • (nominalDataOuterStack Um₂ Xm₂ Xp₂ * (nominalDataOuterStack Um₂ Xm₂ Xp₂)ᵀ) := by
  rw [nominalStabLMIBlock_def, nominalStabLMIBlock_def, nominalDataOuterStack_fromCols,
    transpose_fromCols, fromCols_mul_fromRows, smul_add, add_assoc]

/-- Appending additional experiment columns with $\varepsilon \ge 0$ preserves positive definiteness
of `nominalStabLMIBlock` with the identical decision variables
$(N, L, \alpha, \eta, \varepsilon)$. -/
theorem nominalStabLMIBlock_posDef_fromCols {n m T₁ T₂ : Type*}
    [Fintype n] [Fintype m] [Fintype T₁] [Fintype T₂] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Um₁ : Matrix m T₁ ℝ} (Um₂ : Matrix m T₂ ℝ)
    {Xm₁ : Matrix n T₁ ℝ} (Xm₂ : Matrix n T₂ ℝ)
    {Xp₁ : Matrix n T₁ ℝ} (Xp₂ : Matrix n T₂ ℝ)
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hε : 0 ≤ ε)
    (hStab : (nominalStabLMIBlock Q R Um₁ Xm₁ Xp₁ N L α η ε).PosDef) :
    (nominalStabLMIBlock Q R (fromCols Um₁ Um₂) (fromCols Xm₁ Xm₂) (fromCols Xp₁ Xp₂)
      N L α η ε).PosDef := by
  rw [nominalStabLMIBlock_fromCols]
  exact posDef_add_posSemidef hStab
    ((posSemidef_mul_transpose_self (nominalDataOuterStack Um₂ Xm₂ Xp₂)).smul hε)

/-- Online measurement-append preservation of `IsNominalSdpFeasible`: appending additional
experiment columns over horizon $T_2$ preserves SDP feasibility with the identical decision tuple
$(N, L, \alpha, \eta, \varepsilon)$ and leaves the dimension-free ellipsoid, cost-bound, and
constraint LMI blocks unchanged. -/
theorem IsNominalSdpFeasible.append_data {n m T₁ T₂ ι_x ι_u : Type*}
    [Fintype n] [Fintype m] [Fintype T₁] [Fintype T₂] [DecidableEq n] [DecidableEq m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {c : ι_x → n → ℝ} {d : ι_u → m → ℝ} {x₀ : n → ℝ}
    {Um₁ : Matrix m T₁ ℝ} (Um₂ : Matrix m T₂ ℝ)
    {Xm₁ : Matrix n T₁ ℝ} (Xm₂ : Matrix n T₂ ℝ)
    {Xp₁ : Matrix n T₁ ℝ} (Xp₂ : Matrix n T₂ ℝ)
    {N : Matrix n n ℝ} {L : Matrix m n ℝ} {α η ε : ℝ}
    (hfeas : IsNominalSdpFeasible Q R c d x₀ Um₁ Xm₁ Xp₁ N L α η ε) :
    IsNominalSdpFeasible Q R c d x₀
      (fromCols Um₁ Um₂) (fromCols Xm₁ Xm₂) (fromCols Xp₁ Xp₂) N L α η ε := by
  rcases (isNominalSdpFeasible_iff.mp hfeas) with
    ⟨hNs, hN, hα, hη, hε, hInit, hStab, hCost, hConstr⟩
  exact isNominalSdpFeasible_iff.mpr
    ⟨hNs, hN, hα, hη, hε, hInit,
      nominalStabLMIBlock_posDef_fromCols Um₂ Xm₂ Xp₂ hε.le hStab, hCost, hConstr⟩

end OnlineUpdates

end Papers.arxiv_2303_04777
