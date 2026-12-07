module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.LQRCompletion

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Terminal Control Law and Nominal Closed-Loop Value Decrease

Formalization of Lemma 4.3 (`\label{lem:K_f}`) and the nominal-step optimal value decrease
(`\eqref{eq:Vopt_costdec}`) of Robert D. McAllister and Peyman Mohajerin Esfahani,
*Distributionally Robust Model Predictive Control: Closed-loop Guarantees and Scalable
Algorithms*, `arXiv:2309.12758v2` (`paper.tex`, `742-831`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».optimalValue_eq_of_mem_terminalSet`: exact optimal value on
  $\mathbb{X}_f$ under the DARE terminal cost.
- `Papers.«arxiv-2309.12758».lemma_K_f`: terminal control law equivalence
  $\kappa_d(x) = K_f x$ and robust positive invariance of $\mathbb{X}_f$ (`Lemma 4.3`).
- `Papers.«arxiv-2309.12758».optimalValue_nominal_step_le`: nominal closed-loop optimal value
  decrease $V_d^0(A x + B \kappa_d(x)) \le V_d^0(x) - \ell(x, \kappa_d(x))$
  (`\eqref{eq:Vopt_costdec}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 4.3 (`745-780`): `optimalValue_eq_of_mem_terminalSet`, `lemma_K_f`.
- Section 4.3 (`785-831`): `optimalValue_nominal_step_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### 3. Lemma 4.3: Terminal Control Law Equivalence and RPI of $\mathbb{X}_f$ -/

section TerminalLaw

private noncomputable def lqrCandM {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
  Matrix.of fun (k, r) (j, c) ↦
    if (j : ℕ) < (k : ℕ) then (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) r c else 0

private noncomputable def lqrCandV {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x : StateSpace n) : StackedInput N m :=
  WithLp.toLp 2 fun (k, r) ↦ ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) r

private noncomputable def lqrCandPolicy {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) : PolicyParam N m q :=
  (lqrCandM A B G Kf N, lqrCandV A B Kf N x)

private noncomputable def lqrClosedLoopState {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q)
    (k : Fin (N + 1)) : StateSpace n :=
  Fin.induction x (fun i xi ↦ (A + B * Kf).toEuclideanLin xi + G.toEuclideanLin (w i)) k

private lemma lqrCandPolicy_mem_causalPolicySpace {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) :
    lqrCandPolicy A B G Kf N x ∈ causalPolicySpace N m q := by
  rw [mem_causalPolicySpace_iff]; intro i j hij r c
  change lqrCandM A B G Kf N (i, r) (j, c) = 0
  have hnot : ¬ j < i := not_lt.mpr hij; simp [lqrCandM, hnot]

private lemma lqrClosedLoopState_eq_stacked {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q)
    (k : Fin (N + 1)) (s : Fin n) :
    (lqrClosedLoopState A B G Kf x w k).ofLp s =
      (stackedA (A + B * Kf) N *ᵥ x.ofLp +
        stackedG (A + B * Kf) G N *ᵥ (stackSeq w).ofLp) (k, s) := by
  have heq : lqrClosedLoopState A B G Kf x w k =
      openLoopState (A + B * Kf) (0 : Matrix (Fin n) (Fin 0) ℝ) G x
        (policyInput ((0 : Matrix (Fin N × Fin 0) (Fin N × Fin q) ℝ), 0) w) w k := by
    induction k using Fin.induction with
    | zero => simp [lqrClosedLoopState, openLoopState_zero]
    | succ i ih =>
      have hs : lqrClosedLoopState A B G Kf x w i.succ =
          (A + B * Kf).toEuclideanLin (lqrClosedLoopState A B G Kf x w i.castSucc) +
            G.toEuclideanLin (w i) := Fin.induction_succ _ _ i
      have h0 : ∀ v : InputSpace 0, (0 : Matrix (Fin n) (Fin 0) ℝ).toEuclideanLin v = 0 :=
        fun v ↦ by ext r; simp
      rw [hs, openLoopState_castSucc_succ, ih, h0, add_zero]
  rw [heq, openLoopState_eq_stacked]
  have h0m : (0 : StackedInput N 0).ofLp = 0 := by ext p; rfl
  change (stackedA (A + B * Kf) N *ᵥ x.ofLp +
      stackedB (A + B * Kf) (0 : Matrix (Fin n) (Fin 0) ℝ) N *ᵥ (0 : StackedInput N 0).ofLp +
      (stackedB (A + B * Kf) (0 : Matrix (Fin n) (Fin 0) ℝ) N *
        (0 : Matrix (Fin N × Fin 0) (Fin N × Fin q) ℝ) + stackedG (A + B * Kf) G N) *ᵥ
        (stackSeq w).ofLp) (k, s) = _
  rw [h0m, Matrix.mulVec_zero, Matrix.mul_zero, zero_add, add_zero]

private lemma policyInput_lqrCandPolicy_eq {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q)
    (k : Fin N) :
    policyInput (lqrCandPolicy A B G Kf N x) w k =
      Kf.toEuclideanLin (lqrClosedLoopState A B G Kf x w k.castSucc) := by
  ext r
  have hsp := congrArg (fun z : StackedInput N m ↦ z.ofLp (k, r))
    (stackSeq_policyInput (lqrCandPolicy A B G Kf N x) w)
  rw [stackSeq_apply] at hsp
  have hA : ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) r =
      ∑ s : Fin n, Kf r s * (stackedA (A + B * Kf) N *ᵥ x.ofLp) (k.castSucc, s) := by
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, stackedA_apply, Fin.val_castSucc,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hG : ∑ j : Fin N, ∑ c : Fin q,
      (if (j : ℕ) < (k : ℕ) then (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) r c else 0) *
        (w j).ofLp c =
      ∑ s : Fin n, Kf r s *
        (stackedG (A + B * Kf) G N *ᵥ (stackSeq w).ofLp) (k.castSucc, s) := by
    simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row_apply,
      stackedG_apply, stackSeq_apply, Fin.val_castSucc, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Eq.trans Finset.sum_comm
      (Finset.sum_congr rfl fun c _ ↦ ?_) |>.symm
    by_cases hj : (j : ℕ) < (k : ℕ)
    · simp only [hj, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    · simp [hj]
  have hLHS : (policyInput (lqrCandPolicy A B G Kf N x) w k).ofLp r =
      ∑ j : Fin N, ∑ c : Fin q,
        (if (j : ℕ) < (k : ℕ) then (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) r c else 0) *
          (w j).ofLp c + ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) r := by
    rw [hsp, PiLp.add_apply]; congr 1
    simp only [lqrCandPolicy, Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply,
      Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row_apply, stackSeq_apply,
      lqrCandM, Matrix.of_apply]
  have hRHS : (Kf.toEuclideanLin (lqrClosedLoopState A B G Kf x w k.castSucc)).ofLp r =
      ∑ s : Fin n, Kf r s * (stackedA (A + B * Kf) N *ᵥ x.ofLp) (k.castSucc, s) +
        ∑ s : Fin n, Kf r s *
          (stackedG (A + B * Kf) G N *ᵥ (stackSeq w).ofLp) (k.castSucc, s) := by
    rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    change ∑ s : Fin n, Kf r s * (lqrClosedLoopState A B G Kf x w k.castSucc).ofLp s = _
    simp_rw [lqrClosedLoopState_eq_stacked, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hLHS, hRHS, hA, hG, add_comm]

private lemma openLoopState_lqrCandPolicy_eq {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q)
    (k : Fin (N + 1)) :
    openLoopState A B G x (policyInput (lqrCandPolicy A B G Kf N x) w) w k =
      lqrClosedLoopState A B G Kf x w k := by
  induction k using Fin.induction with
  | zero => simp [openLoopState_zero, lqrClosedLoopState]
  | succ k ih =>
    rw [openLoopState_castSucc_succ, ih, policyInput_lqrCandPolicy_eq]
    change A.toEuclideanLin (lqrClosedLoopState A B G Kf x w k.castSucc) +
        B.toEuclideanLin (Kf.toEuclideanLin (lqrClosedLoopState A B G Kf x w k.castSucc)) +
        G.toEuclideanLin (w k) =
      (A + B * Kf).toEuclideanLin (lqrClosedLoopState A B G Kf x w k.castSucc) +
        G.toEuclideanLin (w k)
    rw [← toEuclideanLin_mul_apply]
    ext r; simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct,
      Matrix.row_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma lqrCandPolicy_residuals_eq_zero {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : StateSpace n)
    (w : Fin N → DistSpace q) (k : Fin N) :
    lqrDetResidual A B R P x (lqrCandV A B (dareGain A B R P) N x) k = 0 ∧
      lqrDistResidual A B G R P (lqrCandM A B G (dareGain A B R P) N) w k = 0 := by
  let Kf := dareGain A B R P; refine ⟨?_, ?_⟩
  · have hp0 := policyInput_zero_dist_eq_unstack (lqrCandM A B G Kf N) (lqrCandV A B Kf N x)
    have hpi := hp0 ▸ policyInput_lqrCandPolicy_eq A B G Kf x 0 k
    have ho := hp0 ▸ openLoopState_lqrCandPolicy_eq A B G Kf x 0 k.castSucc
    rw [lqrDetResidual_eq_openLoopState (G := G), ho, ← hpi, sub_self]
  · have hv0 : lqrCandV A B Kf N 0 = 0 := by ext ⟨j, r⟩; simp [lqrCandV]
    have hp0 : lqrCandPolicy A B G Kf N 0 = (lqrCandM A B G Kf N, 0) := by
      simp [lqrCandPolicy, hv0]
    have hpi := hp0 ▸ policyInput_lqrCandPolicy_eq A B G Kf 0 w k
    have ho := hp0 ▸ openLoopState_lqrCandPolicy_eq A B G Kf 0 w k.castSucc
    rw [lqrDistResidual_def, ho, ← hpi, sub_self]

private lemma lqrDistResidualMatrix_lqrCandM_eq_zero {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    lqrDistResidualMatrix A B G R P (lqrCandM A B G (dareGain A B R P) N) = 0 := by
  ext ⟨k, r⟩ ⟨j, c⟩
  let w : Fin N → DistSpace q := fun i ↦ WithLp.toLp 2 fun s : Fin q ↦
    if i = j ∧ s = c then 1 else 0
  have hz := congrArg (fun z : InputSpace m ↦ z.ofLp r)
    (lqrCandPolicy_residuals_eq_zero (N := N) (A := A) (B := B) (G := G) (R := R) (P := P) 0 w k).2
  rw [lqrDistResidual_apply_eq_matrix, PiLp.zero_apply, Matrix.mulVec_apply, dotProduct] at hz
  have hsingle : ∀ p : Fin N × Fin q, (stackSeq w).ofLp p = if p = (j, c) then 1 else 0 := by
    intro ⟨i, s⟩; rw [stackSeq_apply]; simp [w, Prod.ext_iff]
  simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hz
  exact hz

private lemma lqrCandPolicy_mem_feasiblePolicies {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (Kf : Matrix (Fin m) (Fin n) ℝ) (hZ_kf : ∀ y ∈ Xf, (y, Kf.toEuclideanLin y) ∈ Z)
    (hXf_kf : ∀ y ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin y + G.toEuclideanLin w ∈ Xf)
    {x : StateSpace n} (hx : x ∈ Xf) :
    lqrCandPolicy A B G Kf N x ∈ feasiblePolicies A B G Z Xf W N x := by
  rw [mem_feasiblePolicies_iff]
  refine ⟨lqrCandPolicy_mem_causalPolicySpace A B G Kf N x, fun w hwW ↦ ?_⟩
  have hXf_all (k : Fin (N + 1)) : lqrClosedLoopState A B G Kf x w k ∈ Xf := by
    induction k using Fin.induction with
    | zero => simpa [lqrClosedLoopState] using hx
    | succ i ih => exact hXf_kf _ ih (w i) (hwW i)
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [openLoopState_lqrCandPolicy_eq, policyInput_lqrCandPolicy_eq]; exact hZ_kf _ (hXf_all _)
  · rw [openLoopState_lqrCandPolicy_eq]; exact hXf_all (Fin.last N)

/-- For every state $x \in \mathbb{X}_f$ in the DARE terminal set and every $d \in \mathcal{D}$,
$x \in \mathcal{X}$ and $V_d^0(x) = |x|_P^2 + N \delta_d$. -/
theorem optimalValue_eq_of_mem_terminalSet {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W) {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) {x : StateSpace n} (hx : x ∈ Xf) :
    x ∈ feasibleSet A B G Z Xf W N ∧
      optimalValue A B G Q R P Z Xf W N d x =
        terminalCost P x + (N : ℝ) * worstCaseStageTrace G P d := by
  rcases (dareTerminalCost_iff).mp hdare with ⟨hR, _, _, hZ_kf, hXf_kf, _⟩
  have hricc := hdare.riccatiStep_eq
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  let Kf := dareGain A B R P; let θc := lqrCandPolicy A B G Kf N x
  have hθc_feas := lqrCandPolicy_mem_feasiblePolicies (N := N) A B G Kf hZ_kf hXf_kf hx
  have hx_feas : x ∈ feasibleSet A B G Z Xf W N := (mem_feasibleSet_iff).mpr ⟨θc, hθc_feas⟩
  refine ⟨hx_feas, le_antisymm ?_ (optimalValue_ge_dare_lowerBound hreg hcost hdare hd hx_feas)⟩
  have hopt_le : optimalValue A B G Q R P Z Xf W N d x ≤ worstCaseCost A B G Q R P d x θc :=
    (isLeast_optimalValue hreg hd1 hd2 hx_feas).2 ⟨θc, hθc_feas, rfl⟩
  obtain ⟨_, ⟨bfS, hbfS_mem, _, hbfS_eq⟩, _, _⟩ :=
    worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θc
  rcases (mem_horizonGelbrichSet_iff).mp hbfS_mem with ⟨S, hS_ball, rfl⟩
  have heq := expectedCostL_eq_dare_completion (A := A) (B := B) (G := G) hcost hR hricc hd x
    ((mem_feasiblePolicies_iff).mp hθc_feas).1 hS_ball
  have hdet0 : ∑ k : Fin N, quadForm (Matrix.lqrControlHessian B R P)
      (lqrDetResidual A B R P x θc.2 k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    have h0 := (lqrCandPolicy_residuals_eq_zero (N := N) A B G R P x 0 k).1
    change quadForm _ (lqrDetResidual A B R P x (lqrCandV A B Kf N x) k) = 0
    rw [h0, quadForm_apply, map_zero, inner_zero_right]
  have hm0 : lqrDistResidualMatrix A B G R P θc.1 = 0 :=
    lqrDistResidualMatrix_lqrCandM_eq_zero A B G R P
  have htr_le : ∑ k : Fin N, (Gᵀ * P * G * S k).trace ≤ (N : ℝ) * worstCaseStageTrace G P d :=
    calc ∑ k : Fin N, (Gᵀ * P * G * S k).trace
        ≤ ∑ _ : Fin N, worstCaseStageTrace G P d :=
          Finset.sum_le_sum fun k _ ↦ trace_mul_le_worstCaseStageTrace G P hd1 hd2 (hS_ball k)
      _ = (N : ℝ) * worstCaseStageTrace G P d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hbfS_eq, heq, hdet0, hm0] at hopt_le
  simp only [transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] at hopt_le; linarith

/-- **Lemma 4.3 (`\label{lem:K_f}`, `paper.tex:745-780`)**: under Assumptions 2.1(ii), 2.2, and
3.3, for every $x \in \mathbb{X}_f$ and $d \in \mathcal{D}$, any pointwise optimal DRMPC control
law satisfies $\kappa_d(x) = K_f x$; moreover, $\mathbb{X}_f$ is robustly positively invariant for
the closed-loop system. -/
theorem lemma_K_f {n m q N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    (∀ x ∈ Xf, ∀ d ∈ compatibleAmbiguityParams W,
        κ d x = (dareGain A B R P).toEuclideanLin x) ∧
      IsRPI A B G Z Xf W N κ Xf := by
  have hR := ((dareTerminalCost_iff).mp hdare).1
  have hP := ((dareTerminalCost_iff).mp hdare).2.1.posSemidef
  have hXf_kf := ((dareTerminalCost_iff).mp hdare).2.2.2.2.1
  have hS_pos := Matrix.posDef_lqrControlHessian B hR hP
  have hlaw : ∀ x ∈ Xf, ∀ d ∈ compatibleAmbiguityParams W,
      κ d x = (dareGain A B R P).toEuclideanLin x := by
    intro x hx d hd
    obtain ⟨hx_feas, hV_eq⟩ := optimalValue_eq_of_mem_terminalSet hreg hcost hdare hd hx
    obtain ⟨θ₀, hθ₀_opt, hθ₀_u⟩ :=
      (mem_firstInputSet_iff).mp ((isPointwiseOptimalControl_iff).mp hκ d hd x hx_feas)
    obtain ⟨hθ₀_feas, hθ₀_val⟩ := (mem_optimalPolicySet_iff).mp hθ₀_opt
    have hlb := worstCaseCost_ge_dare_lowerBound hcost hdare hd x
      ((mem_feasiblePolicies_iff).mp hθ₀_feas).1
    rw [hθ₀_val, hV_eq] at hlb
    have hsum_nn : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ₀.2 k) :=
      fun k _ ↦ by
        rw [quadForm_eq_dotProduct_mulVec]; exact hS_pos.posSemidef.dotProduct_mulVec_nonneg _
    have hsum_eq0 : ∑ k : Fin N,
        quadForm (Matrix.lqrControlHessian B R P) (lqrDetResidual A B R P x θ₀.2 k) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hsum_nn)
    have h0_eq := (Finset.sum_eq_zero_iff_of_nonneg hsum_nn).mp hsum_eq0 ⟨0, hN⟩ (Finset.mem_univ _)
    rw [quadForm_eq_dotProduct_mulVec] at h0_eq
    have hSv : Matrix.lqrControlHessian B R P *ᵥ (lqrDetResidual A B R P x θ₀.2 ⟨0, hN⟩).ofLp = 0 :=
      hS_pos.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h0_eq)
    have hres_0 : lqrDetResidual A B R P x θ₀.2 ⟨0, hN⟩ = 0 := by
      ext r; exact congrFun (hS_pos.mulVec_injective (by simpa using hSv)) r
    rw [lqrDetResidual_zero hN, ← firstInput_of_pos hN, hθ₀_u, sub_eq_zero] at hres_0
    exact hres_0
  refine ⟨hlaw, (isRPI_iff).mpr ⟨fun x hx ↦ ?_, fun x hx w hw d hd ↦ ?_⟩⟩
  · rcases (dynamicsRegularities_iff).mp hreg with
      ⟨_, _, _, _, _, _, _, h0W, _, _, _, _, _, _, _, _⟩
    exact (optimalValue_eq_of_mem_terminalSet hreg hcost hdare
      (zero_mem_compatibleAmbiguityParams h0W) hx).1
  · rw [closedLoopStep_apply, hlaw x hx d hd, ← toEuclideanLin_mul_apply]
    have hadd : (A + B * dareGain A B R P).toEuclideanLin x =
        A.toEuclideanLin x + (B * dareGain A B R P).toEuclideanLin x := by
      ext r; simp [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    rw [← hadd]; exact hXf_kf x hx w hw

end TerminalLaw

/-! ### 4. Nominal-Step Optimal Value Decrease -/

section NominalStepDecrease

private noncomputable def shiftedCandVCLM {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (θ : PolicyParam N m q) :
    DistSpace q →L[ℝ] StackedInput N m :=
  (Matrix.of fun (k, r) c ↦
    have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    if hk : (k : ℕ) + 1 < N then θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨0, h0⟩, c)
    else ∑ s : Fin n,
      Kf r s * (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨0, h0⟩, c)
    : Matrix (Fin N × Fin m) (Fin q) ℝ).toEuclideanLin.toContinuousLinearMap

private lemma shiftedCandV_eq_add_clm {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) :
    shiftedCandV A B G Kf x θ w0 =
      shiftedCandV A B G Kf x θ 0 + shiftedCandVCLM A B G Kf θ w0 := by
  ext ⟨k, r⟩; rw [PiLp.add_apply, shiftedCandV_apply, shiftedCandV_apply]
  change _ = _ + ((_ : Matrix (Fin N × Fin m) (Fin q) ℝ).toEuclideanLin w0).ofLp (k, r)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    Matrix.of_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  split_ifs <;> rfl

private lemma shiftedCand_prod_affine_aux {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcost : PosSemidefCost Q R P) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (x : StateSpace n) (u0 : InputSpace m) (θ : PolicyParam N m q) :
    ∃ (c0 : EuclideanSpace ℝ (CostOutIdx N n m))
      (L : (DistSpace q × (Fin N → DistSpace q)) →L[ℝ] EuclideanSpace ℝ (CostOutIdx N n m)),
      ∀ (w0 : DistSpace q) (wPlus : Fin N → DistSpace q),
        paramHorizonCost A B G Q R P
          (A.toEuclideanLin x + B.toEuclideanLin u0 + G.toEuclideanLin w0)
          (shiftedCandPolicy A B G Kf x θ w0) wPlus = ‖c0 + L (w0, wPlus)‖ ^ 2 := by
  let Hx := costMatrixHx (m := m) A Q P N; let Hu := costMatrixHu A B Q R P N
  let Hw := costMatrixHw (m := m) A G Q P N
  let L : (DistSpace q × (Fin N → DistSpace q)) →L[ℝ] EuclideanSpace ℝ (CostOutIdx N n m) :=
    ((Hx.toEuclideanLin.toContinuousLinearMap.comp G.toEuclideanLin.toContinuousLinearMap +
        Hu.toEuclideanLin.toContinuousLinearMap.comp (shiftedCandVCLM A B G Kf θ)).comp
      (ContinuousLinearMap.fst ℝ (DistSpace q) (Fin N → DistSpace q))) +
    (((Hu * shiftedCandM A B G Kf θ + Hw).toEuclideanLin.toContinuousLinearMap.comp
        (stackSeqCLM N q)).comp
      (ContinuousLinearMap.snd ℝ (DistSpace q) (Fin N → DistSpace q)))
  let c0 := Hx.toEuclideanLin (A.toEuclideanLin x + B.toEuclideanLin u0) +
    Hu.toEuclideanLin (shiftedCandV A B G Kf x θ 0)
  refine ⟨c0, L, fun w0 wPlus ↦ ?_⟩; rw [paramHorizonCost_eq_norm_sq hcost]; congr 2
  have hL : L (w0, wPlus) = Hx.toEuclideanLin (G.toEuclideanLin w0) +
      Hu.toEuclideanLin (shiftedCandVCLM A B G Kf θ w0) +
      (Hu * shiftedCandM A B G Kf θ + Hw).toEuclideanLin (stackSeq wPlus) := by
    simp [L]
  rw [shiftedCandPolicy_snd, shiftedCandV_eq_add_clm, shiftedCandPolicy_fst, hL]
  simp only [c0, map_add]; abel

private lemma dare_lyap_posSemidef {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hricc : Matrix.riccatiStep A B Q R P = P) :
    let Kf := dareGain A B R P
    (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef := by
  intro Kf; have hjoseph := Matrix.riccatiStep_eq_joseph A B hQ hR hP; rw [hricc] at hjoseph
  have hgain : A + B * Kf = A - B * Matrix.lqrGain A B R P := by
    dsimp only [Kf]; rw [dareGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
  have hRgain : Kfᵀ * R * Kf = (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P := by
    dsimp only [Kf]; rw [dareGain_eq_neg_lqrGain, transpose_neg, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  rw [hgain, hRgain, show P - Q - (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P -
      (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P) = 0 by
    calc P - Q - (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P -
            (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P)
        = P - (Q + (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P +
            (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P)) := by abel
      _ = 0 := sub_eq_zero.mpr hjoseph]
  exact Matrix.PosSemidef.zero

private lemma shiftedCand_worstCaseCost_integral_le {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hcost : PosSemidefCost Q R P) (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} {d : AmbiguityParam q}
    (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) {θ₀ : PolicyParam N m q}
    (hθ₀_opt : θ₀ ∈ optimalPolicySet A B G Q R P Z Xf W N d x) (hθ₀_u : firstInput θ₀ = κ d x)
    {μ : Measure (DistSpace q)} (hμ : μ ∈ gelbrichAmbiguitySet W d) :
    let Kf := dareGain A B R P
    Integrable (fun w ↦ worstCaseCost A B G Q R P d (closedLoopStep A B G κ d x w)
        (shiftedCandPolicy A B G Kf x θ₀ w)) μ ∧
      ∫ w, worstCaseCost A B G Q R P d (closedLoopStep A B G κ d x w)
          (shiftedCandPolicy A B G Kf x θ₀ w) ∂μ ≤
        optimalValue A B G Q R P Z Xf W N d x - stageCost Q R x (κ d x) +
          worstCaseStageTrace G P d := by
  intro Kf; have hP := ((dareTerminalCost_iff).mp hdare).2.1.posSemidef
  have hLyap := dare_lyap_posSemidef (posSemidefCost_iff.mp hcost).1
    ((dareTerminalCost_iff).mp hdare).1 hP hdare.riccatiStep_eq
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨hd1, hd2, hreal⟩
  obtain ⟨hθ₀_feas, hθ₀_val⟩ := (mem_optimalPolicySet_iff).mp hθ₀_opt
  have hθ₀_c := ((mem_feasiblePolicies_iff).mp hθ₀_feas).1
  obtain ⟨bfS_plus, hbfS_mem, hbfS_ind⟩ :=
    remark_independent_worstCaseCov A B G Q R P Kf x θ₀ hd1 hd2
  rcases (mem_horizonGelbrichSet_iff).mp hbfS_mem with ⟨S, hS_ball, rfl⟩
  choose ν hν_zm hν_lp hν_cov using fun k ↦ hreal (S k) (hS_ball k)
  have hν_gb (k : Fin N) : ν k ∈ gelbrichAmbiguitySet W d :=
    (mem_gelbrichAmbiguitySet_iff).mpr ⟨hν_zm k, hν_lp k, hν_cov k ▸ hS_ball k⟩
  let ν_all : Fin (N + 1) → Measure (DistSpace q) := Fin.cases μ ν
  have hν_all_gb : ∀ i, ν_all i ∈ gelbrichAmbiguitySet W d := Fin.cases hμ hν_gb
  have : ∀ i, IsProbabilityMeasure (ν_all i) := fun i ↦
    ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hν_all_gb i)).1).1
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦ ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).1
  have : IsProbabilityMeasure μ :=
    ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp hμ).1).1
  let P_all := Measure.pi ν_all
  let w_of : (Fin (N + 1) → DistSpace q) → Fin N → DistSpace q := fun ω k ↦ ω k.castSucc
  let wPlus_of : (Fin (N + 1) → DistSpace q) → Fin N → DistSpace q := fun ω k ↦ ω k.succ
  have hw_meas : Measurable w_of := (continuous_pi fun k ↦ continuous_apply k.castSucc).measurable
  have hwPlus_meas : Measurable wPlus_of :=
    (continuous_pi fun k ↦ continuous_apply k.succ).measurable
  have hw_map : P_all.map w_of = Measure.pi (fun k : Fin N ↦ ν_all k.castSucc) :=
    pi_map_comp_inj ν_all Fin.castSucc (Fin.castSucc_injective N)
  have hwPlus_map : P_all.map wPlus_of = Measure.pi ν :=
    pi_map_comp_inj ν_all Fin.succ (Fin.succ_injective N)
  have hshift_eq (ω : Fin (N + 1) → DistSpace q) :
      shiftDist (w_of ω) (ω (Fin.last N)) = wPlus_of ω := by
    ext j c; rw [shiftDist_apply]; split_ifs with hj
    · rfl
    · exact congrArg (fun k ↦ (ω k).ofLp c) (Fin.ext (by simp; omega))
  let x1 := closedLoopStep A B G κ d x; let cand := shiftedCandPolicy A B G Kf x θ₀
  have hx1_eq (w0 : DistSpace q) :
      x1 w0 = A.toEuclideanLin x + B.toEuclideanLin (firstInput θ₀) + G.toEuclideanLin w0 := by
    dsimp only [x1]; rw [closedLoopStep_def, hθ₀_u]
  have hind_all := ProbabilityTheory.iIndepFun_pi (μ := ν_all) fun _ ↦ aemeasurable_id
  have hind0_plus : (fun ω : Fin (N + 1) → DistSpace q ↦ ω 0) ⟂ᵢ[P_all] wPlus_of :=
    iIndepFun_comp_set hind_all (fun i ↦ (continuous_apply i).measurable)
      (s := ({0} : Finset (Fin (N + 1)))) (t := Finset.image Fin.succ Finset.univ)
      (Finset.disjoint_singleton_left.mpr fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨k, _, hk⟩; have := congrArg Fin.val hk; simp at this)
      (φ := fun f : ↥({0} : Finset (Fin (N + 1))) → DistSpace q ↦
        f ⟨0, Finset.mem_singleton_self 0⟩)
      (ψ := fun (g : ↥(Finset.image Fin.succ Finset.univ) → DistSpace q) (k : Fin N) ↦
        g ⟨k.succ, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      (continuous_apply _).measurable (continuous_pi fun _ ↦ continuous_apply _).measurable
  have hind_w_last : w_of ⟂ᵢ[P_all] (fun ω : Fin (N + 1) → DistSpace q ↦ ω (Fin.last N)) :=
    iIndepFun_comp_set hind_all (fun i ↦ (continuous_apply i).measurable)
      (s := Finset.image Fin.castSucc Finset.univ) (t := ({Fin.last N} : Finset (Fin (N + 1))))
      (Finset.disjoint_singleton_right.mpr fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
        have := k.isLt; have heq := congrArg Fin.val hk; simp at heq; omega)
      (φ := fun (g : ↥(Finset.image Fin.castSucc Finset.univ) → DistSpace q) (k : Fin N) ↦
        g ⟨k.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
      (ψ := fun f : ↥({Fin.last N} : Finset (Fin (N + 1))) → DistSpace q ↦
        f ⟨Fin.last N, Finset.mem_singleton_self _⟩)
      (continuous_pi fun _ ↦ continuous_apply _).measurable (continuous_apply _).measurable
  have hmap0_plus : P_all.map (fun ω ↦ (ω 0, wPlus_of ω)) = μ.prod (Measure.pi ν) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (continuous_apply 0).measurable.aemeasurable
      hwPlus_meas.aemeasurable).mp hind0_plus, (measurePreserving_eval ν_all 0).map_eq,
      hwPlus_map]; rfl
  obtain ⟨c0, L_prod, haff⟩ := shiftedCand_prod_affine_aux hcost Kf x (firstInput θ₀) θ₀
  have hprod_eq (p : DistSpace q × (Fin N → DistSpace q)) :
      paramHorizonCost A B G Q R P (x1 p.1) (cand p.1) p.2 = ‖c0 + L_prod p‖ ^ 2 :=
    (hx1_eq p.1).symm ▸ haff p.1 p.2
  have hlp_id := memLp_id_pi_aux fun i ↦ ((mem_gelbrichAmbiguitySet_iff).mp (hν_all_gb i)).2.1
  let P_lin : (Fin (N + 1) → DistSpace q) →L[ℝ] DistSpace q × (Fin N → DistSpace q) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ω ↦ (ω 0, wPlus_of ω), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
  have hint_cand : Integrable (fun ω ↦ paramHorizonCost A B G Q R P (x1 (ω 0))
      (cand (ω 0)) (wPlus_of ω)) P_all := by
    simp_rw [fun ω ↦ hprod_eq (ω 0, wPlus_of ω)]
    exact ((memLp_const c0).add ((L_prod.comp P_lin).comp_memLp' hlp_id)).norm.integrable_sq
  have hint_prod : Integrable (fun p : DistSpace q × (Fin N → DistSpace q) ↦
      paramHorizonCost A B G Q R P (x1 p.1) (cand p.1) p.2) (μ.prod (Measure.pi ν)) := by
    rw [← hmap0_plus]
    refine (integrable_map_measure ?_
      ((continuous_apply 0).measurable.prodMk hwPlus_meas).aemeasurable).mpr hint_cand
    simp_rw [hprod_eq]
    exact ((continuous_const.add L_prod.continuous).norm.pow 2).measurable.aestronglyMeasurable
  have hint_worst_μ :
      Integrable (fun w0 ↦ worstCaseCost A B G Q R P d (x1 w0) (cand w0)) μ ∧
      ∫ w0, worstCaseCost A B G Q R P d (x1 w0) (cand w0) ∂μ =
        ∫ ω, paramHorizonCost A B G Q R P (x1 (ω 0)) (cand (ω 0)) (wPlus_of ω) ∂P_all := by
    have hinner (w0 : DistSpace q) :
        (∫ wPlus, paramHorizonCost A B G Q R P (x1 w0) (cand w0) wPlus ∂(Measure.pi ν)) =
          worstCaseCost A B G Q R P d (x1 w0) (cand w0) := by
      rw [(integral_paramHorizonCost_pi hcost (x1 w0) (cand w0) ν hν_gb).2,
        show (fun k ↦ secondMomentMatrix (ν k)) = S from funext hν_cov]
      exact (hbfS_ind (x1 w0) w0).2
    have hl := hint_prod.integral_prod_left; simp_rw [hinner] at hl
    have hmap_int := (integral_map ((continuous_apply 0).measurable.prodMk
      hwPlus_meas).aemeasurable (hmap0_plus.symm ▸ hint_prod.aestronglyMeasurable)).symm
    exact ⟨hl, by rw [hmap_int, hmap0_plus, integral_prod _ hint_prod]; simp_rw [hinner]⟩
  have hint_orig : Integrable (fun ω ↦ paramHorizonCost A B G Q R P x θ₀ (w_of ω)) P_all ∧
      ∫ ω, paramHorizonCost A B G Q R P x θ₀ (w_of ω) ∂P_all ≤
        optimalValue A B G Q R P Z Xf W N d x := by
    have hw_hab : P_all.map w_of ∈ horizonAmbiguitySet W N d :=
      hw_map ▸ horizonAmbiguitySet_of_marginals _ fun k ↦ hν_all_gb k.castSucc
    have hint_map : Integrable (paramHorizonCost A B G Q R P x θ₀) (P_all.map w_of) :=
      hw_map ▸ (integral_paramHorizonCost_pi hcost x θ₀ _ fun k ↦ hν_all_gb k.castSucc).1
    refine ⟨(integrable_map_measure hint_map.aestronglyMeasurable hw_meas.aemeasurable).mp
      hint_map, ?_⟩
    rw [← integral_map hw_meas.aemeasurable hint_map.aestronglyMeasurable, ← hθ₀_val]
    obtain ⟨_, _, hμ_max_is, hμ_max_eq⟩ :=
      (worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ₀).2.2.1
    exact hμ_max_eq ▸ hμ_max_is hw_hab
  let lastN : Fin (N + 1) := Fin.last N; let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hm_last := (continuous_apply lastN).measurable.aemeasurable (μ := P_all)
  have hlast_map : P_all.map (fun ω ↦ ω lastN) = ν lastIdx := by
    rw [(measurePreserving_eval ν_all lastN).map_eq,
      show lastN = lastIdx.succ from by ext; simp [lastN, lastIdx]; omega]; rfl
  let y_of : (Fin (N + 1) → DistSpace q) → StateSpace n :=
    fun ω ↦ openLoopState A B G x (policyInput θ₀ (w_of ω)) (w_of ω) (Fin.last N)
  let Acl := A + B * Kf
  have hint_cross : Integrable (fun ω ↦ 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω),
      ω lastN⟫_ℝ) P_all ∧
      ∫ ω, 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ ∂P_all = 0 := by
    obtain ⟨cy, Ly_w, hy_aff⟩ := openLoopState_policyInput_affine A B G x θ₀ (Fin.last N)
    let w_lin : (Fin (N + 1) → DistSpace q) →L[ℝ] Fin N → DistSpace q :=
      LinearMap.toContinuousLinearMap
        { toFun := w_of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hy_eq (ω : Fin (N + 1) → DistSpace q) : y_of ω = cy + Ly_w (w_of ω) := hy_aff (w_of ω)
    let g_map : (Fin N → DistSpace q) → DistSpace q :=
      fun w ↦ (Gᵀ * P * Acl).toEuclideanLin (cy + Ly_w w)
    have hg_cont : Continuous g_map :=
      (Gᵀ * P * Acl).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_const.add Ly_w.continuous)
    have hz_lp : MemLp (fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (y_of ω)) 2 P_all := by
      rw [show (fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (y_of ω)) =
        fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (cy + Ly_w (w_lin ω)) from
          funext fun ω ↦ by rw [hy_eq]; rfl]
      exact (Gᵀ * P * Acl).toEuclideanLin.toContinuousLinearMap.comp_memLp'
        ((memLp_const cy).add ((Ly_w.comp w_lin).comp_memLp' hlp_id))
    have hzm := (mem_zeroMeanMeasures_iff).mp (hν_zm lastIdx)
    have hlast_zero : ∫ ω, ω lastN ∂P_all = 0 := by
      rw [show (∫ ω, ω lastN ∂P_all) = ∫ ω, id (ω lastN) ∂P_all from rfl,
        ← integral_map hm_last aestronglyMeasurable_id, hlast_map]; exact hzm.2.2.2
    have hZ_eq : (fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (y_of ω)) = fun ω ↦ g_map (w_of ω) :=
      funext fun ω ↦ by simp [g_map, hy_eq]
    exact integral_two_mul_inner_eq_zero hz_lp
      ((memLp_map_measure_iff aestronglyMeasurable_id hm_last).mp (hlast_map ▸ hν_lp lastIdx))
      ((integrable_map_measure aestronglyMeasurable_id hm_last).mp (hlast_map ▸ hzm.2.2.1))
      hlast_zero (hZ_eq ▸ hind_w_last.comp hg_cont.measurable measurable_id)
  have hint_quad : Integrable (fun ω ↦ ⟪ω lastN, (Gᵀ * P * G).toEuclideanLin (ω lastN)⟫_ℝ) P_all ∧
      ∫ ω, ⟪ω lastN, (Gᵀ * P * G).toEuclideanLin (ω lastN)⟫_ℝ ∂P_all ≤
        worstCaseStageTrace G P d := by
    have hq := integral_quadForm_eq_trace_secondMoment (Gᵀ * P * G) (hν_lp lastIdx)
    have hq_map : Integrable (fun w ↦ ⟪w, (Gᵀ * P * G).toEuclideanLin w⟫_ℝ)
        (P_all.map (fun ω ↦ ω lastN)) := hlast_map.symm ▸ hq.1
    refine ⟨(integrable_map_measure hq_map.aestronglyMeasurable hm_last).mp hq_map, ?_⟩
    rw [← integral_map hm_last hq_map.aestronglyMeasurable, hlast_map, hq.2, hν_cov lastIdx]
    exact trace_mul_le_worstCaseStageTrace G P hd1 hd2 (hS_ball _)
  have hP_all_le :
      ∫ ω, paramHorizonCost A B G Q R P (x1 (ω 0)) (cand (ω 0)) (wPlus_of ω) ∂P_all ≤
        ∫ ω, paramHorizonCost A B G Q R P x θ₀ (w_of ω) ∂P_all -
          stageCost Q R x (κ d x) + worstCaseStageTrace G P d := by
    have hpt_le (ω : Fin (N + 1) → DistSpace q) :
        paramHorizonCost A B G Q R P (x1 (ω 0)) (cand (ω 0)) (wPlus_of ω) ≤
          paramHorizonCost A B G Q R P x θ₀ (w_of ω) - stageCost Q R x (κ d x) +
            2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ +
            ⟪ω lastN, (Gᵀ * P * G).toEuclideanLin (ω lastN)⟫_ℝ := by
      have hdiff := paramHorizonCost_shiftedCandPolicy_sub hN A B G Q R P Kf x hθ₀_c
        (w_of ω) (ω lastN)
      rw [show w_of ω ⟨0, hN⟩ = ω 0 from rfl, hshift_eq, ← hx1_eq (ω 0), hθ₀_u] at hdiff
      linarith [single_step_lyap_bound (G := G) hP hLyap (y_of ω) (ω lastN)]
    have hc_int : Integrable (fun _ : Fin (N + 1) → DistSpace q ↦ stageCost Q R x (κ d x)) P_all :=
      integrable_const _
    have hsub_int := hint_orig.1.sub hc_int; have hadd_int := hsub_int.add hint_cross.1
    have hmono := integral_mono hint_cand (hadd_int.add hint_quad.1) hpt_le
    have h1 := integral_add hadd_int hint_quad.1; have h2 := integral_add hsub_int hint_cross.1
    have h3 := integral_sub hint_orig.1 hc_int
    have hc_eq : ∫ _ : Fin (N + 1) → DistSpace q, stageCost Q R x (κ d x) ∂P_all =
        stageCost Q R x (κ d x) := by simp
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono h1 h2 h3; linarith [hint_cross.2, hint_quad.2]
  exact ⟨hint_worst_μ.1, by linarith [hint_worst_μ.2, hP_all_le, hint_orig.2]⟩

/-- Nominal closed-loop optimal value decrease `\eqref{eq:Vopt_costdec}` (`paper.tex:785-831`):
under Assumptions 2.1(ii), 2.2, and 3.3, for every $d \in \mathcal{D}$ and $x \in \mathcal{X}$,
the nominal successor state $\widehat{x}^+ = A x + B \kappa_d(x)$ is feasible and satisfies
$V_d^0(\widehat{x}^+) \le V_d^0(x) - \ell(x, \kappa_d(x))$. -/
theorem optimalValue_nominal_step_le {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hdare : DARETerminalCost A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N) :
    let xhat := A.toEuclideanLin x + B.toEuclideanLin (κ d x)
    xhat ∈ feasibleSet A B G Z Xf W N ∧
      optimalValue A B G Q R P Z Xf W N d xhat ≤
        optimalValue A B G Q R P Z Xf W N d x - stageCost Q R x (κ d x) := by
  intro xhat
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, h0W, _, _, _, _, _, _, _, _⟩
  rcases (dareTerminalCost_iff).mp hdare with ⟨hR, hP_pos, _, hZ_kf, hXf_kf, _⟩
  have hP := hP_pos.posSemidef; have hricc := hdare.riccatiStep_eq
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  have hrpi := feasibleSet_isRPI hN hcost (hdare.terminalCostConstraint hcost) hκ
  have hxhat_feas : xhat ∈ feasibleSet A B G Z Xf W N := by
    rw [show xhat = closedLoopStep A B G κ d x 0 by rw [closedLoopStep_apply, map_zero, add_zero]]
    exact ((isRPI_iff).mp hrpi).2 x hx 0 h0W d hd
  refine ⟨hxhat_feas, ?_⟩
  obtain ⟨θ₀, hθ₀_opt, hθ₀_u⟩ :=
    (mem_firstInputSet_iff).mp ((isPointwiseOptimalControl_iff).mp hκ d hd x hx)
  let Kf := dareGain A B R P; let cand := shiftedCandPolicy A B G Kf x θ₀
  have hcand0_feas : cand 0 ∈ feasiblePolicies A B G Z Xf W N xhat := by
    rw [show xhat = A.toEuclideanLin x + B.toEuclideanLin (firstInput θ₀) + G.toEuclideanLin 0 by
      rw [hθ₀_u, map_zero, add_zero]]
    exact shiftedCandPolicy_mem_feasiblePolicies hN Kf hZ_kf hXf_kf
      ((mem_optimalPolicySet_iff).mp hθ₀_opt).1 h0W
  have hopt_le_cand0 : optimalValue A B G Q R P Z Xf W N d xhat ≤
      worstCaseCost A B G Q R P d xhat (cand 0) :=
    (isLeast_optimalValue hreg hd1 hd2 hxhat_feas).2 ⟨cand 0, hcand0_feas, rfl⟩
  obtain ⟨bfS_plus, _, hbfS_ind⟩ :=
    remark_independent_worstCaseCov A B G Q R P Kf x θ₀ hd1 hd2
  have hwc_0 : worstCaseCost A B G Q R P d xhat (cand 0) =
      expectedCostL A B G Q R P xhat (cand 0) bfS_plus := (hbfS_ind xhat 0).2.symm
  have hwc_w (w : DistSpace q) :
      worstCaseCost A B G Q R P d (closedLoopStep A B G κ d x w) (cand w) =
        expectedCostL A B G Q R P (xhat + G.toEuclideanLin w) (cand w) bfS_plus := by
    rw [closedLoopStep_apply]; exact (hbfS_ind _ w).2.symm
  let M_plus := shiftedCandM A B G Kf θ₀; let c_v := shiftedCandV A B G Kf x θ₀ 0
  let L_v := shiftedCandVCLM A B G Kf θ₀; let S_lqr := Matrix.lqrControlHessian B R P
  have hS_pos := Matrix.posDef_lqrControlHessian B hR hP
  have hS_symm := Matrix.isSymm_lqrControlHessian B hR.isHermitian.isSymm hP.isHermitian.isSymm
  let a_res (k : Fin N) : InputSpace m := lqrDetResidual A B R P xhat c_v k
  let b_res (k : Fin N) : DistSpace q →L[ℝ] InputSpace m := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ lqrDetResidual A B R P (G.toEuclideanLin w) (L_v w) k
      map_add' := fun w₁ w₂ ↦ by rw [map_add, map_add, lqrDetResidual_add]
      map_smul' := fun r w ↦ by rw [map_smul, map_smul, RingHom.id_apply, lqrDetResidual_smul] }
  have hdiff_pt (w : DistSpace q) :
      optimalValue A B G Q R P Z Xf W N d xhat -
          worstCaseCost A B G Q R P d (closedLoopStep A B G κ d x w) (cand w) ≤
        -quadForm P (G.toEuclideanLin w) - 2 * ⟪xhat, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ -
          ∑ k : Fin N, 2 * ⟪a_res k, S_lqr.toEuclideanLin (b_res k w)⟫_ℝ := by
    have hL_diff := expectedCostL_dare_diff (A := A) (B := B) (G := G) hcost hR hricc
      xhat (xhat + G.toEuclideanLin w) M_plus c_v (c_v + L_v w) bfS_plus
    have hcand0_eq : cand 0 = (M_plus, c_v) :=
      Prod.ext (shiftedCandPolicy_fst _ _ _ _ _ _ _) (shiftedCandPolicy_snd _ _ _ _ _ _ _)
    have hcandw_eq : cand w = (M_plus, c_v + L_v w) := Prod.ext
      (shiftedCandPolicy_fst _ _ _ _ _ _ _) (by rw [shiftedCandPolicy_snd, shiftedCandV_eq_add_clm])
    rw [← hcand0_eq, ← hcandw_eq, ← hwc_0, ← hwc_w w] at hL_diff
    have hterm_w : terminalCost P (xhat + G.toEuclideanLin w) = terminalCost P xhat +
        quadForm P (G.toEuclideanLin w) + 2 * ⟪xhat, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ := by
      rw [terminalCost_def, quadForm_add_symmetric hP.isHermitian.isSymm]
    have hres_w (k : Fin N) :
        quadForm (Matrix.lqrControlHessian B R P)
            (lqrDetResidual A B R P (xhat + G.toEuclideanLin w) (c_v + L_v w) k) =
          quadForm S_lqr (a_res k) + quadForm S_lqr (b_res k w) +
            2 * ⟪a_res k, S_lqr.toEuclideanLin (b_res k w)⟫_ℝ := by
      rw [lqrDetResidual_add, quadForm_add_symmetric hS_symm]; rfl
    have hsum_res_nn := sum_quadForm_nonneg hS_pos.posSemidef (fun k ↦ b_res k w)
    simp_rw [hres_w, Finset.sum_add_distrib] at hL_diff
    change _ = terminalCost P xhat - terminalCost P (xhat + G.toEuclideanLin w) +
      ∑ k : Fin N, quadForm S_lqr (a_res k) - _ at hL_diff
    rw [hterm_w] at hL_diff; linarith
  obtain ⟨S_bar, hSbar_mem, _, hSbar_eq⟩ := exists_isMaxOn_worstCaseStageTrace G P hd1 hd2
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨_, _, hreal⟩
  obtain ⟨Q_bar, hQbar_zm, hQbar_lp, hQbar_cov⟩ := hreal S_bar hSbar_mem
  have hQbar_gb : Q_bar ∈ gelbrichAmbiguitySet W d :=
    (mem_gelbrichAmbiguitySet_iff).mpr ⟨hQbar_zm, hQbar_lp, hQbar_cov ▸ hSbar_mem⟩
  rcases (mem_zeroMeanMeasures_iff).mp hQbar_zm with ⟨_, _, hQbar_int, hQbar_zero⟩
  have hquad_int : Integrable (fun w ↦ -quadForm P (G.toEuclideanLin w)) Q_bar ∧
      ∫ w, -quadForm P (G.toEuclideanLin w) ∂Q_bar = -worstCaseStageTrace G P d := by
    simp_rw [quadForm_mul_matrix G P]
    have hq := integral_quadForm_eq_trace_secondMoment (Gᵀ * P * G) hQbar_lp
    exact ⟨hq.1.neg, by rw [integral_neg, hq.2, hQbar_cov, hSbar_eq]⟩
  have hcross1_int : Integrable (fun w ↦ 2 * ⟪xhat, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ)
      Q_bar ∧ ∫ w, 2 * ⟪xhat, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ ∂Q_bar = 0 := by
    have h := integral_const_inner_mat_clm_eq_zero hQbar_int hQbar_zero P
      G.toEuclideanLin.toContinuousLinearMap xhat
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    exact ⟨h.1.const_mul 2, by rw [integral_const_mul, h.2, mul_zero]⟩
  have hcross2_sum :=
    integral_sum_two_mul_inner_clm_eq_zero hQbar_int hQbar_zero S_lqr b_res a_res
  have hcand_dec := shiftedCand_worstCaseCost_integral_le hN hcost hdare hd x hθ₀_opt hθ₀_u
    hQbar_gb
  have hLHS_int : Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d xhat -
      worstCaseCost A B G Q R P d (closedLoopStep A B G κ d x w) (cand w)) Q_bar :=
    (integrable_const _).sub hcand_dec.1
  have hRHS_int : Integrable (fun w ↦ -quadForm P (G.toEuclideanLin w) -
      2 * ⟪xhat, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ -
      ∑ k : Fin N, 2 * ⟪a_res k, S_lqr.toEuclideanLin (b_res k w)⟫_ℝ) Q_bar :=
    (hquad_int.1.sub hcross1_int.1).sub hcross2_sum.1
  have hmono := integral_mono hLHS_int hRHS_int hdiff_pt
  have hL := integral_sub (integrable_const (optimalValue A B G Q R P Z Xf W N d xhat))
    hcand_dec.1
  have hR1 := integral_sub (hquad_int.1.sub hcross1_int.1) hcross2_sum.1
  have hR2 := integral_sub hquad_int.1 hcross1_int.1
  have hVc : ∫ _ : DistSpace q, optimalValue A B G Q R P Z Xf W N d xhat ∂Q_bar =
      optimalValue A B G Q R P Z Xf W N d xhat := by simp
  dsimp only [Pi.sub_apply] at hmono hL hR1 hR2
  linarith [hcand_dec.2, hquad_int.2, hcross1_int.2, hcross2_sum.2]

end NominalStepDecrease

end Papers.arxiv_2309_12758
