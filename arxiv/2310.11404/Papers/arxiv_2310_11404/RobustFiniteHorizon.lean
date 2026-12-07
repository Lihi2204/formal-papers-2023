module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Gramlich, Carsten W. Scherer, Hannah
   Häring, Christian Ebenbauer, "Synthesis of constrained robust feedback policies and model
   predictive control", arXiv:2310.11404v2, https://arxiv.org/abs/2310.11404. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11404.NominalFiniteHorizon

/-!
# Uncertain Finite-Horizon Robust Control and LMI Synthesis

Formalization of Section 3 (Eq. (9), Eq. (11),
Eq. (12), Eq. (10), Eq. (13),
Eq. (14), Proposition 3.1 `prop:PreliminaryRobustInequaities`,
Theorem 3.2 `thm:RobustPeakGainControllerSynthesis`, and Eq. (18)) of
`arXiv:2310.11404v2` (*Synthesis of constrained robust feedback policies and model predictive
control*).

## Main declarations

- `Papers.arxiv_2310_11404.UncertainStepData`: one-step discrete-time LTV system matrices
  `(f_k, A_k, B_k^1, B_k^2, g_k^1, C_k^1, D_k^{11}, D_k^{12}, g_{ki}^2, C_{ki}^2, D_{ki}^{21},
  g_k^3, C_k^3, D_k^{31}, D_k^{32})` with uncertainty channel `(z_k, w_k)`.
- `Papers.arxiv_2310_11404.IsAdmissibleDisturbance`: quadratic multiplier constraint
  `(z_k; w_k)ᵀ M_k (z_k; w_k) ≥ 0` for all `M_k ∈ M` (Eq. (12)).
- `Papers.arxiv_2310_11404.robustCostInequalityMatrix`: outer-product matrix inequality
  Eq. (15) characterizing Eq. (14).
- `Papers.arxiv_2310_11404.robustCostLMI_iff_relaxedRobustCostBound` and
  `Papers.arxiv_2310_11404.prop_preliminary_robust_inequalities`: Proposition 3.1
  (`prop:PreliminaryRobustInequaities`).
- `Papers.arxiv_2310_11404.IsMultiplierBlock`: multiplier cone structural hypothesis
  `M_k.IsSymm ∧ M_k^{11} ≻ 0 ∧ -M_k^{22} ≻ 0` (`main.tex:449`).
- `Papers.arxiv_2310_11404.robustLinearCostMatrix`: convexified LMI
  Eq. (17) for `thm:RobustPeakGainControllerSynthesis`.
- `Papers.arxiv_2310_11404.thm_robust_peak_gain_controller_synthesis`: Theorem 3.2
  (`thm:RobustPeakGainControllerSynthesis`), proved via `dualization_block_shear`.

## Formalization notes

- In Proposition 3.1 (Eq. (15), `main.tex:547-555`), the right outer factor
  places the closed-loop transition rows `(f_k^K, A_k^K, B_k^2; g_k^{1K}, C_k^{1K}, D_k^{12};
  g_k^{3K}, C_k^{3K}, D_k^{32})` in block rows 2–4 instead of block rows 5–7; we align them with
  the middle block matrix ordering `((1, x), w, (1, x^+), y, z)` (`rightShear (robustClShearMap)`).
- In Theorem 3.2 (`thm:RobustPeakGainControllerSynthesis`, `main.tex:612-615`, `665-669`), the
  `(1, 5)` entry of the left dualization factor in the proof is printed as `+1` instead of `-1`
  and the `w`-column of `\widetilde{Q}_k` is printed with `+` instead of `-` on
  `(B_k^2, D_k^{12}, D_k^{32})`; we use `-` so the equivalence holds for all multipliers
  including `M_k^{12} ≠ 0`.
-/

public section

namespace Papers.arxiv_2310_11404

open Matrix
open scoped MatrixOrder

/-! ### 1. Uncertain Discrete-Time LTV System and Trajectories -/

section UncertainSystem

variable {n m l p r s q : ℕ}

/-- One-step system matrices at time `k` for the uncertain LTV system Eq. (9)
and Eq. (10) (`main.tex:464-468`). -/
structure UncertainStepData (n m l p r s q : ℕ) where
  /-- State affine offset `f_k`. -/
  f : Fin n → ℝ
  /-- State transition matrix `A_k`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Control input matrix `B_k^1`. -/
  B1 : Matrix (Fin n) (Fin m) ℝ
  /-- Disturbance input matrix `B_k^2`. -/
  B2 : Matrix (Fin n) (Fin l) ℝ
  /-- Performance output affine offset `g_k^1`. -/
  g1 : Fin p → ℝ
  /-- Performance state output matrix `C_k^1`. -/
  C1 : Matrix (Fin p) (Fin n) ℝ
  /-- Performance control feedthrough `D_k^{11}`. -/
  D11 : Matrix (Fin p) (Fin m) ℝ
  /-- Performance disturbance feedthrough `D_k^{12}`. -/
  D12 : Matrix (Fin p) (Fin l) ℝ
  /-- Constraint output affine offsets `g_{ki}^2` (`i = 1, ..., s`). -/
  g2 : Fin s → Fin r → ℝ
  /-- Constraint state output matrices `C_{ki}^2` (`i = 1, ..., s`). -/
  C2 : Fin s → Matrix (Fin r) (Fin n) ℝ
  /-- Constraint control feedthrough matrices `D_{ki}^{21}` (`i = 1, ..., s`). -/
  D21 : Fin s → Matrix (Fin r) (Fin m) ℝ
  /-- Uncertainty channel affine offset `g_k^3`. -/
  g3 : Fin q → ℝ
  /-- Uncertainty channel state output matrix `C_k^3`. -/
  C3 : Matrix (Fin q) (Fin n) ℝ
  /-- Uncertainty channel control feedthrough `D_k^{31}`. -/
  D31 : Matrix (Fin q) (Fin m) ℝ
  /-- Uncertainty channel disturbance feedthrough `D_k^{32}`. -/
  D32 : Matrix (Fin q) (Fin l) ℝ

/-- Forget the uncertainty channel `(B_k^2, D_k^{12}, g_k^3, C_k^3, D_k^{31}, D_k^{32})` to obtain
the nominal `(x, u) ↦ (x^+, y, v)` step data. -/
def UncertainStepData.toNominal (step : UncertainStepData n m l p r s q) :
    NominalStepData n m p r s where
  f := step.f
  A := step.A
  B1 := step.B1
  g1 := step.g1
  C1 := step.C1
  D11 := step.D11
  g2 := step.g2
  C2 := step.C2
  D21 := step.D21

theorem UncertainStepData.toNominal_def (step : UncertainStepData n m l p r s q) :
    step.toNominal =
      { f := step.f, A := step.A, B1 := step.B1, g1 := step.g1, C1 := step.C1,
        D11 := step.D11, g2 := step.g2, C2 := step.C2, D21 := step.D21 } := by rfl

/-- State trajectory `x_k` of Eq. (9) starting from `x_0 = x₀` under input
sequence `u` and disturbance sequence `w`. -/
def uncertainState (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    let x := uncertainState sys x₀ u w k
    (sys k).f + (sys k).A *ᵥ x + (sys k).B1 *ᵥ u k + (sys k).B2 *ᵥ w k

@[simp]
theorem uncertainState_zero (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) :
    uncertainState sys x₀ u w 0 = x₀ := by rfl

@[simp]
theorem uncertainState_succ (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) :
    uncertainState sys x₀ u w (k + 1) =
      (sys k).f + (sys k).A *ᵥ uncertainState sys x₀ u w k +
        (sys k).B1 *ᵥ u k + (sys k).B2 *ᵥ w k := by rfl

/-- Performance output `y_k = g_k^1 + C_k^1 x_k + D_k^{11} u_k + D_k^{12} w_k`. -/
def uncertainPerfOut (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) : Fin p → ℝ :=
  (sys k).g1 + (sys k).C1 *ᵥ uncertainState sys x₀ u w k +
    (sys k).D11 *ᵥ u k + (sys k).D12 *ᵥ w k

/-- Constraint output `v_{ki} = g_{ki}^2 + C_{ki}^2 x_k + D_{ki}^{21} u_k`. -/
def uncertainConstrOut (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) (i : Fin s) : Fin r → ℝ :=
  (sys k).g2 i + (sys k).C2 i *ᵥ uncertainState sys x₀ u w k + (sys k).D21 i *ᵥ u k

/-- Uncertainty channel output `z_k = g_k^3 + C_k^3 x_k + D_k^{31} u_k + D_k^{32} w_k`. -/
def uncertainChannelOut (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) : Fin q → ℝ :=
  (sys k).g3 + (sys k).C3 *ᵥ uncertainState sys x₀ u w k +
    (sys k).D31 *ᵥ u k + (sys k).D32 *ᵥ w k

/-- Finite-horizon objective of Eq. (10) for a given trajectory `(u, w)`. -/
def uncertainCost (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k) +
    quadForm Pf (augVec (uncertainState sys x₀ u w N))

theorem uncertainCost_def (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) (N : ℕ)
    (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) :
    uncertainCost sys x₀ Pf N u w =
      (∑ k ∈ Finset.range N, uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k) +
        quadForm Pf (augVec (uncertainState sys x₀ u w N)) := by rfl

/-- Quadratic control constraint `u_k ∈ U_k(x_k)` (Eq. (11)) along
`0 ≤ k < N`. -/
@[expose] def IsRobustlyFeasible (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) : Prop :=
  ∀ k < N, ∀ i : Fin s,
    uncertainConstrOut sys x₀ u w k i ⬝ᵥ uncertainConstrOut sys x₀ u w k i ≤ 1

/-- Quadratic multiplier disturbance constraint `w_k ∈ W_k(z_k)`
(Eq. (12), `main.tex:437-448`):
`(z_k; w_k)ᵀ M (z_k; w_k) ≥ 0` for all `M ∈ M_cone`. -/
@[expose] def IsAdmissibleDisturbance (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (z : Fin q → ℝ) (w : Fin l → ℝ) : Prop :=
  ∀ M ∈ M_cone, 0 ≤ quadForm M (Sum.elim z w)

/-- Admissibility of a disturbance sequence `(w_k)_{k=0}^{N-1}` along a trajectory. -/
@[expose] def IsAdmissibleDisturbanceSeq (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (N : ℕ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin l → ℝ) : Prop :=
  ∀ k < N, IsAdmissibleDisturbance M_cone (uncertainChannelOut sys x₀ u w k) (w k)

end UncertainSystem

/-! ### 2. Closed-Loop Operators and Proposition 3.1 -/

section PreliminaryRobustInequalities

variable {n m l p r s q : ℕ}

/-- Closed-loop uncertainty channel matrix `[g_k^{3K}, C_k^{3K}] = [g_k^3, C_k^3] + D_k^{31} K_k`
(`main.tex:520-532`). -/
def clChannelMat (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin q) (Unit ⊕ Fin n) ℝ :=
  fromCols (Matrix.replicateCol Unit step.g3) step.C3 + step.D31 * K

theorem clChannelMat_def (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    clChannelMat step K =
      fromCols (Matrix.replicateCol Unit step.g3) step.C3 + step.D31 * K := by rfl

/-- Full closed-loop state update matrix `[f_k^K, A_k^K, B_k^2]`. -/
def robustClStateVec (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix (Fin n) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  fromCols (clStateMat step.toNominal K) step.B2

theorem robustClStateVec_def (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    robustClStateVec step K = fromCols (clStateMat step.toNominal K) step.B2 := by rfl

/-- Lifted closed-loop state matrix `[[1, 0, 0], [f_k^K, A_k^K, B_k^2]]`. -/
def robustLiftClStateMat (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix (Unit ⊕ Fin n) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  fromCols (liftClStateMat step.toNominal K) (fromRows 0 step.B2)

theorem robustLiftClStateMat_def (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    robustLiftClStateMat step K =
      fromCols (liftClStateMat step.toNominal K) (fromRows 0 step.B2) := by rfl

/-- Full closed-loop performance output matrix `[g_k^{1K}, C_k^{1K}, D_k^{12}]`. -/
def robustClPerfMat (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix (Fin p) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  fromCols (clPerfMat step.toNominal K) step.D12

theorem robustClPerfMat_def (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    robustClPerfMat step K = fromCols (clPerfMat step.toNominal K) step.D12 := by rfl

/-- Full closed-loop uncertainty channel matrix `[g_k^{3K}, C_k^{3K}, D_k^{32}]`. -/
def robustClChannelMat (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix (Fin q) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  fromCols (clChannelMat step K) step.D32

theorem robustClChannelMat_def (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    robustClChannelMat step K = fromCols (clChannelMat step K) step.D32 := by rfl

private lemma mulVec_fromCols {α β γ : Type*} [Fintype β] [Fintype γ]
    (M1 : Matrix α β ℝ) (M2 : Matrix α γ ℝ) (v1 : β → ℝ) (v2 : γ → ℝ) :
    fromCols M1 M2 *ᵥ Sum.elim v1 v2 = M1 *ᵥ v1 + M2 *ᵥ v2 := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma mulVec_fromCols_step_u {α : Type*}
    (g : α → ℝ) (C : Matrix α (Fin n) ℝ) (D : Matrix α (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    fromCols (fromCols (Matrix.replicateCol Unit g) C) D *ᵥ Sum.elim (augVec x) u =
      g + C *ᵥ x + D *ᵥ u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def, add_assoc]

theorem robustClStateVec_mulVec (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) (w : Fin l → ℝ) :
    robustClStateVec step K *ᵥ Sum.elim (augVec x) w =
      step.f + step.A *ᵥ x + step.B1 *ᵥ (K *ᵥ augVec x) + step.B2 *ᵥ w := by
  rw [robustClStateVec, mulVec_fromCols, clStateMat_mulVec_augVec]
  rfl

theorem robustLiftClStateMat_mulVec (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) (w : Fin l → ℝ) :
    robustLiftClStateMat step K *ᵥ Sum.elim (augVec x) w =
      augVec (robustClStateVec step K *ᵥ Sum.elim (augVec x) w) := by
  ext (u0 | i)
  · simp [robustLiftClStateMat, liftClStateMat_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, augVec_def]
  · simp [robustLiftClStateMat, liftClStateMat_def, robustClStateVec, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, augVec_def]

theorem robustClPerfMat_mulVec (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) (w : Fin l → ℝ) :
    robustClPerfMat step K *ᵥ Sum.elim (augVec x) w =
      step.g1 + step.C1 *ᵥ x + step.D11 *ᵥ (K *ᵥ augVec x) + step.D12 *ᵥ w := by
  rw [robustClPerfMat, mulVec_fromCols, clPerfMat_mulVec_augVec]
  rfl

theorem robustClChannelMat_mulVec (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (x : Fin n → ℝ) (w : Fin l → ℝ) :
    robustClChannelMat step K *ᵥ Sum.elim (augVec x) w =
      step.g3 + step.C3 *ᵥ x + step.D31 *ᵥ (K *ᵥ augVec x) + step.D32 *ᵥ w := by
  rw [robustClChannelMat, mulVec_fromCols]
  ext i
  simp [clChannelMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, augVec_def,
    Finset.sum_add_distrib, add_mul]

/-- Closed-loop transition map `E_k` from `((1, x), w)` to `((1, x^+), (y, z))`. -/
def robustClShearMap (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  fromRows (robustLiftClStateMat step K)
    (fromRows (robustClPerfMat step K) (robustClChannelMat step K))

/-- Center block matrix `Ψ(P_k, P_{k+1}, M_k)` of Eq. (15) indexed by
`((1, x), w) ⊕ ((1, x^+), (y, z))` (`main.tex:538-546`). -/
def robustCostMiddleMat (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix (((Unit ⊕ Fin n) ⊕ Fin l) ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)))
      (((Unit ⊕ Fin n) ⊕ Fin l) ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
  fromBlocks
    (fromBlocks (-P_k) 0 0 M_k.toBlocks₂₂)
    (fromBlocks 0 0 0 (fromCols 0 M_k.toBlocks₂₁))
    (fromBlocks 0 0 0 (fromRows 0 M_k.toBlocks₁₂))
    (fromBlocks P_next 0 0 (fromBlocks 1 0 0 M_k.toBlocks₁₁))

theorem robustCostMiddleMat_def (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    robustCostMiddleMat (p := p) P_k P_next M_k =
      fromBlocks
        (fromBlocks (-P_k) 0 0 M_k.toBlocks₂₂)
        (fromBlocks 0 0 0 (fromCols 0 M_k.toBlocks₂₁))
        (fromBlocks 0 0 0 (fromRows 0 M_k.toBlocks₁₂))
        (fromBlocks P_next 0 0 (fromBlocks 1 0 0 M_k.toBlocks₁₁)) := by rfl

/-- Outer-product matrix Eq. (15) (`main.tex:536-556`) characterizing
Eq. (14). -/
def robustCostInequalityMatrix (step : UncertainStepData n m l p r s q)
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ Fin l) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ :=
  (rightShear (robustClShearMap step K))ᵀ *
    robustCostMiddleMat P_k P_next M_k *
    rightShear (robustClShearMap step K)

theorem robustCostInequalityMatrix_def (step : UncertainStepData n m l p r s q)
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    robustCostInequalityMatrix step P_k P_next K M_k =
      (rightShear (robustClShearMap step K))ᵀ *
        robustCostMiddleMat P_k P_next M_k *
        rightShear (robustClShearMap step K) := by rfl

/-- Matrix inequality Eq. (15): `robustCostInequalityMatrix ≤ 0`. -/
def robustCostLMI (step : UncertainStepData n m l p r s q)
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) : Prop :=
  robustCostInequalityMatrix step P_k P_next K M_k ≤ 0

theorem robustCostLMI_def (step : UncertainStepData n m l p r s q)
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    robustCostLMI step P_k P_next K M_k =
      (robustCostInequalityMatrix step P_k P_next K M_k ≤ 0) := by rfl

theorem robustCostInequalityMatrix_isSymm (step : UncertainStepData n m l p r s q)
    {P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hPk : P_k.IsSymm) (hPnext : P_next.IsSymm)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ} (hM : M_k.IsSymm) :
    (robustCostInequalityMatrix step P_k P_next K M_k).IsSymm := by
  have hM11 : M_k.toBlocks₁₁.IsSymm := by
    ext i j; exact congrFun (congrFun hM.eq (Sum.inl i)) (Sum.inl j)
  have hM22 : M_k.toBlocks₂₂.IsSymm := by
    ext i j; exact congrFun (congrFun hM.eq (Sum.inr i)) (Sum.inr j)
  have hmid : (robustCostMiddleMat (p := p) P_k P_next M_k).IsSymm := by
    ext ((a1 | a2) | (a3 | (a4 | a5))) ((b1 | b2) | (b3 | (b4 | b5))) <;>
      simp only [robustCostMiddleMat, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.zero_apply, Matrix.neg_apply]
    · congr 1; exact congrFun (congrFun hPk.eq a1) b1
    · exact congrFun (congrFun hM22.eq a2) b2
    · exact (congrFun (congrFun hM.eq (Sum.inl b5)) (Sum.inr a2)).symm
    · exact congrFun (congrFun hPnext.eq a3) b3
    · simp [Matrix.one_apply, eq_comm]
    · exact (congrFun (congrFun hM.eq (Sum.inr b2)) (Sum.inl a5)).symm
    · exact congrFun (congrFun hM11.eq a5) b5
  simp [robustCostInequalityMatrix, IsSymm, Matrix.transpose_mul, hmid.eq, Matrix.mul_assoc]

theorem quadForm_robustCostInequalityMatrix (step : UncertainStepData n m l p r s q)
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (x : Fin n → ℝ) (w : Fin l → ℝ) :
    quadForm (robustCostInequalityMatrix step P_k P_next K M_k) (Sum.elim (augVec x) w) =
      -lyapEval P_k x +
        lyapEval P_next (robustClStateVec step K *ᵥ Sum.elim (augVec x) w) +
        (robustClPerfMat step K *ᵥ Sum.elim (augVec x) w ⬝ᵥ
          robustClPerfMat step K *ᵥ Sum.elim (augVec x) w) +
        quadForm M_k (Sum.elim (robustClChannelMat step K *ᵥ Sum.elim (augVec x) w) w) := by
  let ξ : (Unit ⊕ Fin n) ⊕ Fin l → ℝ := Sum.elim (augVec x) w
  let x_next : Fin n → ℝ := robustClStateVec step K *ᵥ ξ
  let y : Fin p → ℝ := robustClPerfMat step K *ᵥ ξ
  let z : Fin q → ℝ := robustClChannelMat step K *ᵥ ξ
  have hshear : rightShear (robustClShearMap step K) *ᵥ ξ =
      Sum.elim ξ (Sum.elim (augVec x_next) (Sum.elim y z)) := by
    ext ((u0 | i) | (b | (c | d)))
    · simp [rightShear_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
    · simp [rightShear_def, Matrix.mulVec, dotProduct, Matrix.one_apply]
    · have hb := congrFun (robustLiftClStateMat_mulVec step K x w) b
      simpa [rightShear_def, robustClShearMap, x_next, ξ, Matrix.mulVec, dotProduct] using hb
    · simp [rightShear_def, robustClShearMap, y, ξ, Matrix.mulVec, dotProduct]
    · simp [rightShear_def, robustClShearMap, z, ξ, Matrix.mulVec, dotProduct]
  rw [robustCostInequalityMatrix, quadForm_conjTranspose_mul_mul, hshear]
  change quadForm (robustCostMiddleMat P_k P_next M_k)
      (Sum.elim ξ (Sum.elim (augVec x_next) (Sum.elim y z))) =
    -lyapEval P_k x + lyapEval P_next x_next + (y ⬝ᵥ y) + quadForm M_k (Sum.elim z w)
  simp only [quadForm_def, lyapEval_def, robustCostMiddleMat, ξ, dotProduct, Matrix.mulVec,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
    mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, mul_ite, ite_mul, one_mul,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add]
  abel

private lemma quadForm_smul_right {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    quadForm M (c • v) = c ^ 2 * quadForm M v := by
  simp only [quadForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- A symmetric block matrix on `(Unit ⊕ Fin n) ⊕ Fin l` is positive semidefinite iff its
quadratic form is nonnegative on all lifted vectors `Sum.elim (augVec x) w`. -/
theorem posSemidef_iff_forall_quadForm_augVec_sum_nonneg {n l : ℕ}
    {M : Matrix ((Unit ⊕ Fin n) ⊕ Fin l) ((Unit ⊕ Fin n) ⊕ Fin l) ℝ} (hM : M.IsSymm) :
    M.PosSemidef ↔ ∀ (x : Fin n → ℝ) (w : Fin l → ℝ), 0 ≤ quadForm M (Sum.elim (augVec x) w) := by
  refine ⟨fun hpsd x w ↦ ?_, fun hnonneg ↦ ?_⟩
  · simpa [quadForm_def] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (Sum.elim (augVec x) w)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simpa using hM, fun v ↦ ?_⟩
    by_cases hv0 : v (Sum.inl (Sum.inl ())) = 0
    · let v_eps : ℝ → (Unit ⊕ Fin n) ⊕ Fin l → ℝ :=
        fun ε ↦ v + ε • Sum.elim (augVec (fun _ ↦ 0)) (fun _ ↦ 0)
      have hv_eps_nonneg : ∀ ε > 0, 0 ≤ quadForm M (v_eps ε) := by
        intro ε hε
        have htop : v_eps ε (Sum.inl (Sum.inl ())) = ε := by
          simp [v_eps, hv0, augVec_def]
        let x : Fin n → ℝ := fun i ↦ ε⁻¹ * v_eps ε (Sum.inl (Sum.inr i))
        let w : Fin l → ℝ := fun j ↦ ε⁻¹ * v_eps ε (Sum.inr j)
        have hv_eq : v_eps ε = ε • Sum.elim (augVec x) w := by
          ext ((u0 | i) | j)
          · simp [htop, augVec_def]
          · simp [x, augVec_def, mul_inv_cancel_left₀ hε.ne']
          · simp [w, mul_inv_cancel_left₀ hε.ne']
        rw [hv_eq, quadForm_smul_right]
        exact mul_nonneg (sq_nonneg ε) (hnonneg x w)
      have hcont : Continuous (fun ε : ℝ ↦ quadForm M (v_eps ε)) := by
        simp only [quadForm_def, dotProduct, Matrix.mulVec, v_eps, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        fun_prop
      have htendsto : Filter.Tendsto (fun ε : ℝ ↦ quadForm M (v_eps ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (quadForm M v)) := by
        have h0 : quadForm M (v_eps 0) = quadForm M v := by simp [v_eps]
        rw [← h0]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : 0 ≤ quadForm M v :=
        ge_of_tendsto htendsto (eventually_nhdsWithin_of_forall fun ε hε ↦ hv_eps_nonneg ε hε)
      simpa [quadForm_def] using hlim
    · let t : ℝ := v (Sum.inl (Sum.inl ()))
      let x : Fin n → ℝ := fun i ↦ t⁻¹ * v (Sum.inl (Sum.inr i))
      let w : Fin l → ℝ := fun j ↦ t⁻¹ * v (Sum.inr j)
      have hv_eq : v = t • Sum.elim (augVec x) w := by
        ext ((u0 | i) | j)
        · simp [t, augVec_def]
        · simp [t, x, augVec_def, mul_inv_cancel_left₀ hv0]
        · dsimp [t, w]; simp [mul_inv_cancel_left₀ hv0]
      have hq : quadForm M v = t ^ 2 * quadForm M (Sum.elim (augVec x) w) := by
        conv_lhs => rw [hv_eq]
        rw [quadForm_smul_right]
      simp only [quadForm_def, star_trivial] at hq ⊢
      rw [hq]
      exact mul_nonneg (sq_nonneg t) (by rw [← quadForm_def]; exact hnonneg x w)

/-- Closed-loop state trajectory of Eq. (9) under affine state feedback
`u_k = K_k (1; x_k)` and disturbance sequence `w`. -/
def robustClosedLoopState (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (w : ℕ → Fin l → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 =>
    robustClStateVec (sys k) (K k) *ᵥ
      Sum.elim (augVec (robustClosedLoopState sys x₀ K w k)) (w k)

@[simp]
theorem robustClosedLoopState_zero (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (w : ℕ → Fin l → ℝ) :
    robustClosedLoopState sys x₀ K w 0 = x₀ := by rfl

@[simp]
theorem robustClosedLoopState_succ (sys : ℕ → UncertainStepData n m l p r s q) (x₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ) (w : ℕ → Fin l → ℝ) (k : ℕ) :
    robustClosedLoopState sys x₀ K w (k + 1) =
      robustClStateVec (sys k) (K k) *ᵥ
        Sum.elim (augVec (robustClosedLoopState sys x₀ K w k)) (w k) := by rfl

/-- Single-step equivalence (`Proposition 3.1`, `main.tex:534, 562`): for symmetric `P_k`, `P_next`,
and `M_k`, the matrix inequality Eq. (15) is equivalent to the quadratic
dissipation condition Eq. (14). -/
theorem robustCostLMI_iff_relaxedRobustCostBound (step : UncertainStepData n m l p r s q)
    {P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hPk : P_k.IsSymm) (hPnext : P_next.IsSymm)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ} (hM : M_k.IsSymm) :
    robustCostLMI step P_k P_next K M_k ↔
      ∀ (x : Fin n → ℝ) (w : Fin l → ℝ),
        lyapEval P_next (robustClStateVec step K *ᵥ Sum.elim (augVec x) w) +
          (robustClPerfMat step K *ᵥ Sum.elim (augVec x) w ⬝ᵥ
            robustClPerfMat step K *ᵥ Sum.elim (augVec x) w) +
          quadForm M_k (Sum.elim (robustClChannelMat step K *ᵥ Sum.elim (augVec x) w) w) ≤
        lyapEval P_k x := by
  have hsym := (robustCostInequalityMatrix_isSymm step hPk hPnext K hM).neg
  rw [robustCostLMI_def, Matrix.le_iff, zero_sub,
    posSemidef_iff_forall_quadForm_augVec_sum_nonneg hsym]
  refine forall₂_congr fun x w ↦ ?_
  have hq_neg :
      quadForm (-robustCostInequalityMatrix step P_k P_next K M_k) (Sum.elim (augVec x) w) =
        -quadForm (robustCostInequalityMatrix step P_k P_next K M_k)
          (Sum.elim (augVec x) w) := by
    simp only [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]
  rw [hq_neg, quadForm_robustCostInequalityMatrix]
  constructor <;> intro h <;> linarith

/-- **Proposition 3.1 (`prop:PreliminaryRobustInequaities`, `main.tex:513-599`)**:
1. For each stage `k < N`, the matrix inequality Eq. (15) is equivalent
   to the quadratic dissipation condition Eq. (14).
2. If Eq. (15) (for `M_k ∈ M_cone`), Eq. (6b),
   Eq. (6c), and Eq. (6d) hold, then for every
   admissible disturbance realization `(w_k)_{k=0}^{N-1}` satisfying
   Eq. (12), the affine feedback policy `u_k = K_k (1; x_k)` robustly
   satisfies all control constraints Eq. (11) and guarantees
   `uncertainCost sys x₀ Pf N u w ≤ ν`. -/
theorem prop_preliminary_robust_inequalities (sys : ℕ → UncertainStepData n m l p r s q)
    (x₀ : Fin n → ℝ)
    {Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ} (hPf : Pf.IsSymm)
    (N : ℕ)
    (P : ℕ → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (hP : ∀ k ≤ N, (P k).IsSymm)
    (K : ℕ → Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {ν : ℝ} (hν : 0 < ν)
    (M_cone : Set (Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ))
    (M : ℕ → Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ)
    (hM_symm : ∀ k < N, (M k).IsSymm) :
    (∀ k < N,
      robustCostLMI (sys k) (P k) (P (k + 1)) (K k) (M k) ↔
        ∀ (x : Fin n → ℝ) (w : Fin l → ℝ),
          lyapEval (P (k + 1)) (robustClStateVec (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
            (robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
              robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
            quadForm (M k)
              (Sum.elim (robustClChannelMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) w) ≤
          lyapEval (P k) x) ∧
    ((∀ k < N, M k ∈ M_cone) →
      (∀ k < N, robustCostLMI (sys k) (P k) (P (k + 1)) (K k) (M k)) →
      initialLMI (P 0) x₀ ν →
      terminalLMI (P N) Pf →
      (∀ k < N, constraintLMI (sys k).toNominal (P k) (K k) ν) →
      ∀ w : ℕ → Fin l → ℝ,
        let u : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (robustClosedLoopState sys x₀ K w k)
        IsAdmissibleDisturbanceSeq M_cone sys x₀ N u w →
          IsRobustlyFeasible sys x₀ N u w ∧ uncertainCost sys x₀ Pf N u w ≤ ν) := by
  have heq : ∀ k < N,
      robustCostLMI (sys k) (P k) (P (k + 1)) (K k) (M k) ↔
        ∀ (x : Fin n → ℝ) (w : Fin l → ℝ),
          lyapEval (P (k + 1)) (robustClStateVec (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
            (robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
              robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
            quadForm (M k)
              (Sum.elim (robustClChannelMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) w) ≤
          lyapEval (P k) x := fun k hk ↦
    robustCostLMI_iff_relaxedRobustCostBound (sys k)
      (hP k (Nat.le_of_lt hk)) (hP (k + 1) (Nat.succ_le_of_lt hk)) (K k) (hM_symm k hk)
  refine ⟨heq, fun hM_mem hcost hinit hterm hconstr w ↦ ?_⟩
  have hdiss : ∀ k < N, ∀ (x : Fin n → ℝ) (w : Fin l → ℝ),
      lyapEval (P (k + 1)) (robustClStateVec (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
        (robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w ⬝ᵥ
          robustClPerfMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) +
        quadForm (M k) (Sum.elim (robustClChannelMat (sys k) (K k) *ᵥ Sum.elim (augVec x) w) w) ≤
      lyapEval (P k) x := fun k hk ↦ (heq k hk).mp (hcost k hk)
  dsimp only
  intro hw_adm
  let u : ℕ → Fin m → ℝ := fun k ↦ K k *ᵥ augVec (robustClosedLoopState sys x₀ K w k)
  have hx_eq : ∀ k, uncertainState sys x₀ u w k = robustClosedLoopState sys x₀ K w k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [uncertainState_succ, ih, robustClosedLoopState, robustClStateVec_mulVec]
  have hstep_dec : ∀ k < N,
      lyapEval (P (k + 1)) (uncertainState sys x₀ u w (k + 1)) +
        (uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k) ≤
      lyapEval (P k) (uncertainState sys x₀ u w k) := by
    intro k hk
    have hu_k : u k = K k *ᵥ augVec (uncertainState sys x₀ u w k) := by
      dsimp [u]
      rw [hx_eq k]
    have hx_step : uncertainState sys x₀ u w (k + 1) =
        robustClStateVec (sys k) (K k) *ᵥ
          Sum.elim (augVec (uncertainState sys x₀ u w k)) (w k) := by
      rw [uncertainState_succ, robustClStateVec_mulVec, hu_k]
    have hy_step : uncertainPerfOut sys x₀ u w k =
        robustClPerfMat (sys k) (K k) *ᵥ
          Sum.elim (augVec (uncertainState sys x₀ u w k)) (w k) := by
      rw [uncertainPerfOut, robustClPerfMat_mulVec, hu_k]
    have hz_step : uncertainChannelOut sys x₀ u w k =
        robustClChannelMat (sys k) (K k) *ᵥ
          Sum.elim (augVec (uncertainState sys x₀ u w k)) (w k) := by
      rw [uncertainChannelOut, robustClChannelMat_mulVec, hu_k]
    have hM_nn : 0 ≤ quadForm (M k) (Sum.elim (uncertainChannelOut sys x₀ u w k) (w k)) :=
      hw_adm k hk (M k) (hM_mem k hk)
    have hd := hdiss k hk (uncertainState sys x₀ u w k) (w k)
    rw [← hx_step, ← hy_step, ← hz_step] at hd
    linarith
  have hV_le : ∀ k ≤ N, lyapEval (P k) (uncertainState sys x₀ u w k) ≤ ν := by
    intro k hk
    induction k with
    | zero =>
      exact (prop_preliminary_inequalities (sys 0).toNominal (P 0) (hP 0 (Nat.zero_le N))
        (hP 0 (Nat.zero_le N)) (hP N (le_refl N)) hPf (K 0) x₀ hν).2.1.mp hinit
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hy_nn : 0 ≤ uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k :=
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
      linarith [ih (Nat.le_of_lt hk_lt), hstep_dec k hk_lt]
  refine ⟨fun k hk i ↦ ?_, ?_⟩
  · have hcon := (prop_preliminary_inequalities (sys k).toNominal (P 0) (hP k (Nat.le_of_lt hk))
      (hP k (Nat.le_of_lt hk)) (hP N (le_refl N)) hPf (K k) x₀ hν).2.2.2
      (hconstr k hk) (uncertainState sys x₀ u w k) (hV_le k (Nat.le_of_lt hk)) i
    have hv_eq : uncertainConstrOut sys x₀ u w k i =
        clConstrMat (sys k).toNominal (K k) i *ᵥ augVec (uncertainState sys x₀ u w k) := by
      have hu_k : u k = K k *ᵥ augVec (uncertainState sys x₀ u w k) := by
        dsimp [u]; rw [hx_eq k]
      rw [uncertainConstrOut, clConstrMat_mulVec_augVec, hu_k]
      rfl
    rwa [hv_eq]
  · have hsum_bound : ∀ m ≤ N,
        (∑ k ∈ Finset.range m, uncertainPerfOut sys x₀ u w k ⬝ᵥ uncertainPerfOut sys x₀ u w k) +
          lyapEval (P m) (uncertainState sys x₀ u w m) ≤ ν := by
      intro m hm
      induction m with
      | zero =>
        simpa using hV_le 0 (Nat.zero_le N)
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        linarith [ih (Nat.le_of_lt hm_lt), hstep_dec m hm_lt]
    have hterm_val := (prop_preliminary_inequalities (sys 0).toNominal (P 0) (hP 0 (Nat.zero_le N))
      (hP 0 (Nat.zero_le N)) (hP N (le_refl N)) hPf (K 0) x₀ hν).2.2.1.mp hterm
      (uncertainState sys x₀ u w N)
    have hN := hsum_bound N (le_refl N)
    rw [uncertainCost_def]
    rw [lyapEval_def] at hterm_val hN
    linarith

end PreliminaryRobustInequalities

/-! ### 3. Multiplier Structure and Theorem 3.2 (Robust Controller Synthesis LMI) -/

section RobustSynthesis

variable {n m l p r s q : ℕ}

/-- Structural assumption on multiplier matrices `M_k ∈ M` (`main.tex:449`): `M_k` is symmetric,
its `(1,1)` block `M_k^{11}` is positive definite, and its `(2,2)` block `M_k^{22}` is negative
definite (`(-M_k^{22}).PosDef`). -/
@[expose] def IsMultiplierBlock (M : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) : Prop :=
  M.IsSymm ∧ M.toBlocks₁₁.PosDef ∧ (-M.toBlocks₂₂).PosDef

private lemma posDef_signature {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.signature = (Fintype.card ι : ℤ) := by
  classical
  have hH : A.IsHermitian := by simpa using hA.1
  have heig := hH.posDef_iff_eigenvalues_pos.mp hA
  have hcongr := hH.spectral_theorem
  have hUdet : IsUnit (hH.eigenvectorUnitary : Matrix ι ι ℝ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨_, _, hH.eigenvectorUnitary.2.2, hH.eigenvectorUnitary.2.1⟩, rfl⟩
  rw [hcongr]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.signature_congr hUdet, Matrix.signature_diagonal]
  simp [heig]

theorem IsMultiplierBlock.isUnit {M : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ}
    (hM : IsMultiplierBlock M) : IsUnit M := by
  let _ : Invertible M.toBlocks₁₁ := hM.2.1.isUnit.invertible
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁]
  have hM12 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    ext i j; exact congrFun (congrFun hM.1.eq (Sum.inl j)) (Sum.inr i)
  have hneg_schur : (-(M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)).PosDef := by
    have heq : -(M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) =
        M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ + (-M.toBlocks₂₂) := by
      rw [hM12]
      abel
    rw [heq]
    have hpsd : (M.toBlocks₁₂ᵀ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.2.1.inv.posSemidef.conjTranspose_mul_mul_same M.toBlocks₁₂
    exact Matrix.PosDef.posSemidef_add hpsd hM.2.2
  have hneg_u : IsUnit (-(M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂)) :=
    hneg_schur.isUnit
  simpa using hneg_u.neg

theorem IsMultiplierBlock.signature {M : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ}
    (hM : IsMultiplierBlock M) : M.signature = (q : ℤ) - (l : ℤ) := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hM21 : M.toBlocks₂₁ = Bᵀ := by
    ext i j; exact congrFun (congrFun hM.1.eq (Sum.inl j)) (Sum.inr i)
  let _ : Invertible A := hM.2.1.isUnit.invertible
  let L : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ := fromBlocks 1 0 (Bᵀ * A⁻¹) 1
  let S : Matrix (Fin l) (Fin l) ℝ := D - Bᵀ * A⁻¹ * B
  have hL_unit : IsUnit L := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, isUnit_one⟩
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
  have hM_ldu : L * fromBlocks A 0 0 S * Lᵀ = M := by
    have hA_symm : Aᵀ = A := by simpa using hM.2.1.1.eq
    have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hA_symm]
    have hAinvA : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hM.2.1.isUnit)
    rw [← Matrix.fromBlocks_toBlocks M]
    simp [L, S, A, B, D, hM21, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_mul, hAinv_symm, hAinvA, Matrix.mul_assoc]
  rw [← hM_ldu, Matrix.signature_congr hL_det, Matrix.signature_fromBlocks_zero]
  have hA_sig : A.signature = (q : ℤ) := by
    simpa using posDef_signature hM.2.1
  have hnegS_posDef : (-S).PosDef := by
    have heq : -S = Bᵀ * A⁻¹ * B + (-D) := by dsimp [S]; abel
    rw [heq]
    have hpsd : (Bᵀ * A⁻¹ * B).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.2.1.inv.posSemidef.conjTranspose_mul_mul_same B
    exact Matrix.PosDef.posSemidef_add hpsd hM.2.2
  have hS_sig : S.signature = -(l : ℤ) := by
    have hnegS_sig : (-S).signature = (l : ℤ) := by
      simpa using posDef_signature hnegS_posDef
    rw [Matrix.signature_neg] at hnegS_sig
    omega
  rw [hA_sig, hS_sig]
  ring

private def midPermEquiv (n l p q : ℕ) :
    (((Unit ⊕ Fin n) ⊕ Fin l) ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ≃
      (((Unit ⊕ Fin n) ⊕ ((Unit ⊕ Fin n) ⊕ Fin p)) ⊕ (Fin q ⊕ Fin l)) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr w) => Sum.inr (Sum.inr w)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inr (Sum.inl y)) => Sum.inl (Sum.inr (Sum.inr y))
    | Sum.inr (Sum.inr (Sum.inr z)) => Sum.inr (Sum.inl z)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl b)
    | Sum.inl (Sum.inr (Sum.inr y)) => Sum.inr (Sum.inr (Sum.inl y))
    | Sum.inr (Sum.inl z) => Sum.inr (Sum.inr (Sum.inr z))
    | Sum.inr (Sum.inr w) => Sum.inl (Sum.inr w)
  left_inv x := by rcases x with (a | w) | (b | (y | z)) <;> rfl
  right_inv x := by rcases x with (a | (b | y)) | (z | w) <;> rfl

private lemma robustCostMiddleMat_submatrix_midPerm
    (P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    (robustCostMiddleMat (p := p) P_k P_next M_k).submatrix (midPermEquiv n l p q).symm
        (midPermEquiv n l p q).symm =
      fromBlocks (fromBlocks (-P_k) 0 0 (fromBlocks P_next 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)))
        0 0 M_k := by
  ext ((a1 | (b1 | y1)) | (z1 | w1)) ((a2 | (b2 | y2)) | (z2 | w2)) <;>
    simp [robustCostMiddleMat, midPermEquiv, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

private lemma robustCostMiddleMat_isUnit_inv_sig (p : ℕ)
    {P_k P_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hPk : P_k.PosDef) (hPnext : P_next.PosDef)
    {M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ} (hM : IsMultiplierBlock M_k) :
    IsUnit (robustCostMiddleMat (p := p) P_k P_next M_k) ∧
      (robustCostMiddleMat (p := p) P_k P_next M_k)⁻¹ =
        robustCostMiddleMat (p := p) P_k⁻¹ P_next⁻¹ M_k⁻¹ ∧
      (robustCostMiddleMat (p := p) P_k P_next M_k).signature =
        (Fintype.card ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) : ℤ) -
          (Fintype.card ((Unit ⊕ Fin n) ⊕ Fin l) : ℤ) := by
  let e := midPermEquiv n l p q
  let D_top := fromBlocks (-P_k) 0 0 (fromBlocks P_next 0 0 (1 : Matrix (Fin p) (Fin p) ℝ))
  let D := fromBlocks D_top 0 0 M_k
  have hD_top_unit : IsUnit D_top := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    refine ⟨hPk.isUnit.neg, ?_⟩
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨hPnext.isUnit, isUnit_one⟩
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨hD_top_unit, hM.isUnit⟩
  have hmid_eq : robustCostMiddleMat (p := p) P_k P_next M_k = D.submatrix e e := by
    ext x y
    have h := congrFun (congrFun
      (robustCostMiddleMat_submatrix_midPerm (p := p) P_k P_next M_k) (e x)) (e y)
    simpa [D, D_top, e] using h
  have hmid_unit : IsUnit (robustCostMiddleMat (p := p) P_k P_next M_k) := by
    rw [hmid_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  let _ : Invertible D := hD_unit.invertible
  let _ : Invertible (robustCostMiddleMat (p := p) P_k P_next M_k) := hmid_unit.invertible
  have hD_top_inv : D_top⁻¹ =
      fromBlocks (-P_k⁻¹) 0 0 (fromBlocks P_next⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    have h1 : IsUnit (-P_k) := hPk.isUnit.neg
    have h2 : IsUnit (fromBlocks P_next 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)) := by
      rw [Matrix.isUnit_fromBlocks_zero₁₂]; exact ⟨hPnext.isUnit, isUnit_one⟩
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff (-P_k) 0 _ ⟨fun _ ↦ h2, fun _ ↦ h1⟩]
    have h2_inv : (fromBlocks P_next 0 0 (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
        fromBlocks P_next⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) := by
      rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff P_next 0 _
        ⟨fun _ ↦ isUnit_one, fun _ ↦ hPnext.isUnit⟩]
      simp
    have hneg_inv : (-P_k)⁻¹ = -P_k⁻¹ := by
      have hPk_det : IsUnit P_k.det := (Matrix.isUnit_iff_isUnit_det P_k).mp hPk.isUnit
      apply Matrix.inv_eq_right_inv
      simp [Matrix.mul_nonsing_inv _ hPk_det]
    simp [h2_inv, hneg_inv]
  have hD_inv : D⁻¹ =
      fromBlocks
        (fromBlocks (-P_k⁻¹) 0 0 (fromBlocks P_next⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℝ)))
        0 0 M_k⁻¹ := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff D_top 0 M_k
      ⟨fun _ ↦ hM.isUnit, fun _ ↦ hD_top_unit⟩]
    simp [hD_top_inv]
  have hmid_inv : (robustCostMiddleMat (p := p) P_k P_next M_k)⁻¹ =
      robustCostMiddleMat (p := p) P_k⁻¹ P_next⁻¹ M_k⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hmid_eq]
    have hrhs : robustCostMiddleMat (p := p) P_k⁻¹ P_next⁻¹ M_k⁻¹ = D⁻¹.submatrix e e := by
      ext x y
      have h := congrFun (congrFun
        (robustCostMiddleMat_submatrix_midPerm (p := p) P_k⁻¹ P_next⁻¹ M_k⁻¹) (e x)) (e y)
      simpa [hD_inv, e] using h
    rw [hrhs, ← Matrix.submatrix_mul _ _ _ e _ e.bijective]
    have hDDinv : D * D⁻¹ = 1 := Matrix.mul_inv_of_invertible D
    ext x y
    simp [hDDinv, Matrix.one_apply, e.injective.eq_iff]
  have hPk_sig : (-P_k).signature = -(1 + (n : ℤ)) := by
    have hpos : P_k.signature = 1 + (n : ℤ) := by
      simpa [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] using posDef_signature hPk
    rw [Matrix.signature_neg, hpos]
  have hPnext_sig : P_next.signature = 1 + (n : ℤ) := by
    simpa [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] using posDef_signature hPnext
  have hI_sig : (1 : Matrix (Fin p) (Fin p) ℝ).signature = (p : ℤ) := by
    simpa using posDef_signature (Matrix.PosDef.one (n := Fin p) (R := ℝ))
  have hmid_sig : (robustCostMiddleMat (p := p) P_k P_next M_k).signature =
      (Fintype.card ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) : ℤ) -
        (Fintype.card ((Unit ⊕ Fin n) ⊕ Fin l) : ℤ) := by
    have hsub : (D.submatrix e e).signature = D.signature := by
      have hrew : D.submatrix e.symm.symm e.symm.symm = D.submatrix e e := by rfl
      rw [← hrew]
      exact Matrix.signature_submatrix_equiv_self e.symm D
    rw [hmid_eq, hsub]
    simp only [D, D_top, Matrix.signature_fromBlocks_zero, hPk_sig, hPnext_sig, hI_sig,
      hM.signature, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    push_cast
    ring
  exact ⟨hmid_unit, hmid_inv, hmid_sig⟩

/-- Convexified closed-loop uncertainty channel matrix
`[\tilde{g}_k^{3K}, \widetilde{C}_k^{3K}] = [g_k^3, C_k^3] \widetilde{P}_k +`
`D_k^{31} \widetilde{K}_k` (`main.tex:631-643`). -/
def tildeClChannelMat (step : UncertainStepData n m l p r s q)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) : Matrix (Fin q) (Unit ⊕ Fin n) ℝ :=
  fromCols (Matrix.replicateCol Unit step.g3) step.C3 * P_tilde + step.D31 * K_tilde

theorem tildeClChannelMat_def (step : UncertainStepData n m l p r s q)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    tildeClChannelMat step P_tilde K_tilde =
      fromCols (Matrix.replicateCol Unit step.g3) step.C3 * P_tilde + step.D31 * K_tilde := by rfl

theorem clChannelMat_mul_P_tilde (step : UncertainStepData n m l p r s q)
    (K : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ) :
    clChannelMat step K * P_tilde = tildeClChannelMat step P_tilde (K * P_tilde) := by
  simp [clChannelMat_def step K, tildeClChannelMat_def step, Matrix.add_mul, Matrix.mul_assoc]

/-- Quadratic multiplier block `\widetilde{Q}_k` (`main.tex:611-626`) with corrected `-` sign on the
disturbance feedthrough column `(B_k^2, D_k^{12}, D_k^{32})` matching `L = [-E, I]`. -/
def tildeQ (step : UncertainStepData n m l p r s q)
    (P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ℝ :=
  let U_Q : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromCols (fromRows (fromRows 0 (-step.B2)) (fromRows (-step.D12) (-step.D32))) 1
  let Ψ_Q : Matrix (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)))
      (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
    fromBlocks
      M_tilde.toBlocks₂₂
      (fromCols (0 : Matrix (Fin l) (Unit ⊕ Fin n) ℝ)
        (fromCols (0 : Matrix (Fin l) (Fin p) ℝ) M_tilde.toBlocks₂₁))
      (fromRows (0 : Matrix (Unit ⊕ Fin n) (Fin l) ℝ)
        (fromRows (0 : Matrix (Fin p) (Fin l) ℝ) M_tilde.toBlocks₁₂))
      (fromBlocks P_tilde_next 0 0 (fromBlocks 1 0 0 M_tilde.toBlocks₁₁))
  U_Q * Ψ_Q * U_Qᵀ

theorem tildeQ_def (step : UncertainStepData n m l p r s q)
    (P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    tildeQ (p := p) step P_tilde_next M_tilde =
      let U_Q : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))
          (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
        fromCols (fromRows (fromRows 0 (-step.B2)) (fromRows (-step.D12) (-step.D32))) 1
      let Ψ_Q : Matrix (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)))
          (Fin l ⊕ ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q))) ℝ :=
        fromBlocks
          M_tilde.toBlocks₂₂
          (fromCols (0 : Matrix (Fin l) (Unit ⊕ Fin n) ℝ)
            (fromCols (0 : Matrix (Fin l) (Fin p) ℝ) M_tilde.toBlocks₂₁))
          (fromRows (0 : Matrix (Unit ⊕ Fin n) (Fin l) ℝ)
            (fromRows (0 : Matrix (Fin p) (Fin l) ℝ) M_tilde.toBlocks₁₂))
          (fromBlocks P_tilde_next 0 0 (fromBlocks 1 0 0 M_tilde.toBlocks₁₁))
      U_Q * Ψ_Q * U_Qᵀ := by rfl

/-- Off-diagonal block `[(\tilde{p}_k^{11}, \tilde{p}_k^{12}); (\tilde{f}_k^K, \widetilde{A}_k^K);
(\tilde{g}_k^{1K}, \widetilde{C}_k^{1K}); (\tilde{g}_k^{3K}, \widetilde{C}_k^{3K})]` of
Eq. (17) (`main.tex:648-651`). -/
def robustLinearCostOffDiag (step : UncertainStepData n m l p r s q)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) (Unit ⊕ Fin n) ℝ :=
  fromRows
    (fromRows (P_tilde.submatrix Sum.inl id)
      (tildeClStateMat step.toNominal P_tilde K_tilde))
    (fromRows (tildeClPerfMat step.toNominal P_tilde K_tilde)
      (tildeClChannelMat step P_tilde K_tilde))

theorem robustLinearCostOffDiag_def (step : UncertainStepData n m l p r s q)
    (P_tilde : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ) :
    robustLinearCostOffDiag step P_tilde K_tilde =
      fromRows
        (fromRows (P_tilde.submatrix Sum.inl id)
          (tildeClStateMat step.toNominal P_tilde K_tilde))
        (fromRows (tildeClPerfMat step.toNominal P_tilde K_tilde)
          (tildeClChannelMat step P_tilde K_tilde)) := by rfl

/-- Convexified robust Bellman LMI matrix Eq. (17)
(`main.tex:647-654`). -/
def robustLinearCostMatrix (step : UncertainStepData n m l p r s q)
    (P_tilde P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    Matrix (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n))
      (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n)) ℝ :=
  fromBlocks
    (tildeQ step P_tilde_next M_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)
    (robustLinearCostOffDiag step P_tilde K_tilde)ᵀ
    P_tilde

theorem robustLinearCostMatrix_def (step : UncertainStepData n m l p r s q)
    (P_tilde P_tilde_next : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    (M_tilde : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ) :
    robustLinearCostMatrix step P_tilde P_tilde_next K_tilde M_tilde =
      fromBlocks
        (tildeQ step P_tilde_next M_tilde)
        (robustLinearCostOffDiag step P_tilde K_tilde)
        (robustLinearCostOffDiag step P_tilde K_tilde)ᵀ
        P_tilde := by rfl

/-- **Theorem 3.2 (`thm:RobustPeakGainControllerSynthesis`, `main.tex:603-682`)**:
For `P_tilde, P_tilde_next ≻ 0`, `M_k` satisfying `IsMultiplierBlock M_k` with `M_tilde = M_k⁻¹`,
`P_k = P_tilde⁻¹`, `P_{k+1} = P_tilde_next⁻¹`, `K_k = K_tilde * P_k`, and `ν = ν_tilde⁻¹`, the
bilinear matrix inequalities Eq. (15), Eq. (6b),
Eq. (6c), and Eq. (6d) are equivalent to the
linear matrix inequalities Eq. (17),
Eq. (7b), Eq. (7c), and
Eq. (7d). -/
theorem thm_robust_peak_gain_controller_synthesis (step : UncertainStepData n m l p r s q)
    {P_tilde P_tilde_next P_tilde_N Pf : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ}
    (hP : P_tilde.PosDef) (hPnext : P_tilde_next.PosDef)
    (hPN : P_tilde_N.PosDef) (hPf : Pf.PosDef)
    (K_tilde : Matrix (Fin m) (Unit ⊕ Fin n) ℝ)
    {M_k : Matrix (Fin q ⊕ Fin l) (Fin q ⊕ Fin l) ℝ} (hM : IsMultiplierBlock M_k)
    {ν_tilde : ℝ} (hν : 0 < ν_tilde)
    (x₀ : Fin n → ℝ) :
    let P_k := P_tilde⁻¹
    let P_next := P_tilde_next⁻¹
    let P_N := P_tilde_N⁻¹
    let K_k := K_tilde * P_k
    let M_tilde := M_k⁻¹
    let ν := ν_tilde⁻¹
    (robustCostLMI step P_k P_next K_k M_k ↔
      0 ≤ robustLinearCostMatrix step P_tilde P_tilde_next K_tilde M_tilde) ∧
    (initialLMI P_k x₀ ν ↔
      ∃ Z : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ,
        0 ≤ linearInitialMatrix x₀ P_tilde Z ν_tilde ∧ Z.trace ≤ ν_tilde) ∧
    (terminalLMI P_N Pf ↔ P_tilde_N ≤ Pf⁻¹) ∧
    (constraintLMI step.toNominal P_k K_k ν ↔
      ∀ i : Fin s, 0 ≤ linearConstraintMatrix step.toNominal P_tilde K_tilde ν_tilde i) := by
  have hnom := thm_peak_gain_controller_synthesis step.toNominal hP hPnext hPN hPf K_tilde hν x₀
  refine ⟨?_, hnom.2⟩
  set P_k := P_tilde⁻¹
  set P_next := P_tilde_next⁻¹
  set K_k := K_tilde * P_k
  set M_tilde := M_k⁻¹
  have hPk_posDef : P_k.PosDef := hP.inv
  have hPnext_posDef : P_next.PosDef := hPnext.inv
  have hPk_inv : P_k⁻¹ = P_tilde :=
    Matrix.nonsing_inv_nonsing_inv P_tilde ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  have hPnext_inv : P_next⁻¹ = P_tilde_next :=
    Matrix.nonsing_inv_nonsing_inv P_tilde_next
      ((Matrix.isUnit_iff_isUnit_det _).mp hPnext.isUnit)
  have hmid := robustCostMiddleMat_isUnit_inv_sig p hPk_posDef hPnext_posDef hM
  rw [robustCostLMI, Matrix.le_iff, zero_sub, robustCostInequalityMatrix,
    dualization_block_shear
      (by
        ext ((a1 | a2) | (a3 | (a4 | a5))) ((b1 | b2) | (b3 | (b4 | b5))) <;>
          simp only [robustCostMiddleMat, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
            Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.transpose_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
            Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
            Matrix.zero_apply]
        · simp only [Matrix.neg_apply, neg_inj]
          exact congrFun (congrFun hPk_posDef.1.eq a1) b1
        · exact congrFun (congrFun hM.1.eq (Sum.inr a2)) (Sum.inr b2)
        · exact (congrFun (congrFun hM.1.eq (Sum.inl b5)) (Sum.inr a2)).symm
        · exact congrFun (congrFun hPnext_posDef.1.eq a3) b3
        · simp [Matrix.one_apply, eq_comm]
        · exact (congrFun (congrFun hM.1.eq (Sum.inr b2)) (Sum.inl a5)).symm
        · exact congrFun (congrFun hM.1.eq (Sum.inl a5)) (Sum.inl b5))
      hmid.1 hmid.2.2 (robustClShearMap step K_k),
    hmid.2.1, hPk_inv, hPnext_inv]
  let L_shear := leftShear (robustClShearMap step K_k)
  let Ψ_inv := robustCostMiddleMat (p := p) P_tilde P_tilde_next M_tilde
  let B_unscaled : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) (Unit ⊕ Fin n) ℝ :=
    fromRows
      (fromRows (fromCols (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin n) ℝ))
        (clStateMat step.toNominal K_k))
      (fromRows (clPerfMat step.toNominal K_k) (clChannelMat step K_k))
  have hKP : K_k * P_tilde = K_tilde := by
    dsimp [K_k, P_k]
    rw [Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P_tilde ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
      Matrix.mul_one]
  have hBP : B_unscaled * P_tilde = robustLinearCostOffDiag step P_tilde K_tilde := by
    have h10 : (1 : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ).submatrix Sum.inl id =
        fromCols (1 : Matrix Unit Unit ℝ) (0 : Matrix Unit (Fin n) ℝ) := by
      ext u0 (v0 | j) <;> rfl
    have hL1 : liftClStateMat step.toNominal K_k * P_tilde =
        fromRows (P_tilde.submatrix Sum.inl id)
          (tildeClStateMat step.toNominal P_tilde K_tilde) := by
      rw [liftClStateMat_mul_P_tilde, hKP]
    have hC1 : clPerfMat step.toNominal K_k * P_tilde =
        tildeClPerfMat step.toNominal P_tilde K_tilde := by
      rw [clPerfMat_mul_P_tilde, hKP]
    have hC3 : clChannelMat step K_k * P_tilde =
        tildeClChannelMat step P_tilde K_tilde := by
      rw [clChannelMat_mul_P_tilde, hKP]
    ext ((a1 | a2) | (a3 | a4)) b1
    · have h := congrFun (congrFun hL1 (Sum.inl a1)) b1
      simp only [B_unscaled, robustLinearCostOffDiag, liftClStateMat_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromRows_apply_inl] at h ⊢
      exact h
    · have h := congrFun (congrFun hL1 (Sum.inr a2)) b1
      simp only [B_unscaled, robustLinearCostOffDiag, liftClStateMat_def, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at h ⊢
      exact h
    · have h := congrFun (congrFun hC1 a3) b1
      simp only [B_unscaled, robustLinearCostOffDiag, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at h ⊢
      exact h
    · have h := congrFun (congrFun hC3 a4) b1
      simp only [B_unscaled, robustLinearCostOffDiag, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inr] at h ⊢
      exact h
  have hL_eval :
      L_shear * Ψ_inv * L_shearᵀ =
        tildeQ step P_tilde_next M_tilde - B_unscaled * P_tilde * B_unscaledᵀ := by
    let D_w : Matrix ((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) (Fin l) ℝ :=
      fromRows (fromRows 0 step.B2) (fromRows step.D12 step.D32)
    have hE : robustClShearMap step K_k = fromCols B_unscaled D_w := by
      ext ((a1 | a2) | (a3 | a4)) (b1 | b2) <;>
        simp only [robustClShearMap, B_unscaled, D_w, robustLiftClStateMat, liftClStateMat_def,
          robustClPerfMat, robustClChannelMat, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.zero_apply]
    have hL_blk : L_shear = fromCols (fromCols (-B_unscaled) (-D_w)) 1 := by
      ext ((a1 | a2) | (a3 | a4)) ((b1 | b2) | (b3 | (b4 | b5))) <;>
        simp only [L_shear, leftShear_def, hE, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.neg_apply]
    have hUQ : fromRows (fromRows 0 (-step.B2)) (fromRows (-step.D12) (-step.D32)) = -D_w := by
      ext ((a1 | a2) | (a3 | a4)) b <;>
        simp only [D_w, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
          Matrix.neg_apply, Matrix.zero_apply, neg_zero]
    ext i j
    simp only [hL_blk, Ψ_inv, tildeQ, hUQ, robustCostMiddleMat, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      mul_zero, add_zero, zero_add, Finset.sum_const_zero,
      neg_mul, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
    abel_nf
  let U_schur : Matrix (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n))
      (((Unit ⊕ Fin n) ⊕ (Fin p ⊕ Fin q)) ⊕ (Unit ⊕ Fin n)) ℝ :=
    fromBlocks 1 B_unscaled 0 1
  have hU_unit : IsUnit U_schur := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  have hUT_det : IsUnit U_schurᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U_schur).mp hU_unit
  have hU_congr :
      U_schurᵀᵀ * fromBlocks (L_shear * Ψ_inv * L_shearᵀ) 0 0 P_tilde * U_schurᵀ =
        robustLinearCostMatrix step P_tilde P_tilde_next K_tilde M_tilde := by
    have hPs : P_tildeᵀ = P_tilde := by simpa using hP.1.eq
    have hPBt : P_tilde * B_unscaledᵀ = (robustLinearCostOffDiag step P_tilde K_tilde)ᵀ := by
      rw [← hBP, Matrix.transpose_mul, hPs]
    rw [Matrix.transpose_transpose, hL_eval]
    simp [U_schur, robustLinearCostMatrix, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, hBP, hPBt]
  rw [Matrix.le_iff, sub_zero, ← hU_congr,
    IsUnit.posSemidef_transpose_mul_self_iff (by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact hUT_det)]
  set M11 := L_shear * Ψ_inv * L_shearᵀ
  refine ⟨fun hL ↦ ?_, fun hblk ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hL ⊢
    refine ⟨?_, fun v ↦ ?_⟩
    · have hM11_symm : M11ᵀ = M11 := by simpa [M11, L_shear, Ψ_inv, M_tilde] using hL.1.eq
      have hP_symm : P_tildeᵀ = P_tilde := by simpa using hP.1.eq
      simp [IsSymm, Matrix.fromBlocks_transpose, hM11_symm, hP_symm]
    · let v1 := fun i ↦ v (Sum.inl i)
      let v2 := fun j ↦ v (Sum.inr j)
      have h1 : 0 ≤ star v1 ⬝ᵥ (M11 *ᵥ v1) := hL.2 v1
      have h2 : 0 ≤ star v2 ⬝ᵥ (P_tilde *ᵥ v2) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP.posSemidef).2 v2
      have hsplit : star v ⬝ᵥ (fromBlocks M11 0 0 P_tilde *ᵥ v) =
          star v1 ⬝ᵥ (M11 *ᵥ v1) + star v2 ⬝ᵥ (P_tilde *ᵥ v2) := by
        simp [v1, v2, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hblk ⊢
    refine ⟨?_, fun v1 ↦ ?_⟩
    · ext i j
      exact congrFun (congrFun hblk.1.eq (Sum.inl i)) (Sum.inl j)
    · have h := hblk.2 (Sum.elim v1 0)
      simpa [dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] using h

end RobustSynthesis

end Papers.arxiv_2310_11404
