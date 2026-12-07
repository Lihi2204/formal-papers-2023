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

public import Papers.arxiv_2309_12758.LongTermStagewise

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Stage-Wise Performance and Mean-Squared ISS for DRMPC

Formalization of Section 3.2 (`Theorem 3.2` and `Corollary 3.3`) and Section 4.2 (`Lemma 4.2`
and `\eqref{eq:theta_f}`) of Robert D. McAllister and Peyman Mohajerin Esfahani,
*Distributionally Robust Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*,
`arXiv:2309.12758v2` (`paper.tex`, `441-465` and `657-740`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».termFeedbackM`, `termFeedbackV`, `termFeedbackPolicy`,
  `termFeedbackPolicy_mem_causalPolicySpace`, `openLoopState_termFeedbackPolicy`,
  `policyInput_termFeedbackPolicy`, `termFeedbackPolicy_mem_feasiblePolicies`,
  `worstCaseCost_termFeedbackPolicy_le`: terminal linear feedback policy $\theta_f(x)$
  (`\eqref{eq:theta_f}`), feasibility on $\mathbb{X}_f$, and worst-case Lyapunov cost bound.
- `Papers.«arxiv-2309.12758».lemma_upperbound`: quadratic upper bound on $V_d^0(x)$ over
  $\mathcal{X}$ (`Lemma 4.2`, `\label{lem:upperbound}`).
- `Papers.«arxiv-2309.12758».integral_optimalValue_closedLoopTraj_le`,
  `Papers.«arxiv-2309.12758».theorem_resie`: iterated Lyapunov bound and distributionally robust
  stage-wise performance bound (`Theorem 3.2`, `\label{thm:resie}`).
- `Papers.«arxiv-2309.12758».corollary_mss`, `Papers.«arxiv-2309.12758».corollary_mss_norm`:
  distributionally robust mean-squared ISS and expected-norm ISS bounds (`Corollary 3.3`,
  `\label{cor:mss}`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 4.2 (`660-707`): `termFeedbackPolicy`, `worstCaseCost_termFeedbackPolicy_le`,
  `lemma_upperbound`.
- Section 3.2 (`447-453`) & Section 4.2 (`711-740`): `theorem_resie`.
- Section 3.2 (`457-464`): `corollary_mss`, `corollary_mss_norm`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### 1. Terminal Linear Feedback Policy (`\eqref{eq:theta_f}`) -/

section TerminalFeedback

/-- Feedback gain matrix $\mathbf{M}_f$ of the terminal linear feedback policy $\theta_f(x)$
with $(k, j)$ block $K_f (A + B K_f)^{k - 1 - j} G$ for $j < k$ and $0$ otherwise
(`\eqref{eq:theta_f}`, `paper.tex:674-679`). -/
def termFeedbackM {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
  Matrix.of fun (k, i) (j, c) ↦
    if (j : ℕ) < (k : ℕ) then (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) i c else 0

theorem termFeedbackM_def {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) :
    termFeedbackM A B G Kf N = Matrix.of fun (k, i) (j, c) ↦
      if (j : ℕ) < (k : ℕ) then (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) i c else 0 := by
  rfl

@[simp, grind =]
theorem termFeedbackM_apply {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (k : Fin N) (i : Fin m) (j : Fin N) (c : Fin q) :
    termFeedbackM A B G Kf N (k, i) (j, c) =
      if (j : ℕ) < (k : ℕ) then
        (Kf * (A + B * Kf) ^ ((k : ℕ) - 1 - (j : ℕ)) * G) i c
      else 0 := by
  rfl

/-- Nominal input vector $\mathbf{v}_f(x)$ of the terminal linear feedback policy $\theta_f(x)$
with $k$-th block $K_f (A + B K_f)^k x$ (`\eqref{eq:theta_f}`, `paper.tex:674-679`). -/
noncomputable def termFeedbackV {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x : StateSpace n) : StackedInput N m :=
  WithLp.toLp 2 fun (k, i) ↦ ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) i

theorem termFeedbackV_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x : StateSpace n) :
    termFeedbackV A B Kf N x =
      WithLp.toLp 2 fun (k, i) ↦ ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) i := by
  rfl

@[simp, grind =]
theorem termFeedbackV_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ)
    (x : StateSpace n) (k : Fin N) (i : Fin m) :
    (termFeedbackV A B Kf N x).ofLp (k, i) = ((Kf * (A + B * Kf) ^ (k : ℕ)) *ᵥ x.ofLp) i := by
  rfl

/-- Terminal linear feedback policy $\theta_f(x) = (\mathbf{M}_f, \mathbf{v}_f(x))$ realizing
the closed-loop terminal law $u(k) = K_f x(k)$ (`\eqref{eq:theta_f}`, `paper.tex:674-679`). -/
noncomputable def termFeedbackPolicy {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) : PolicyParam N m q :=
  (termFeedbackM A B G Kf N, termFeedbackV A B Kf N x)

theorem termFeedbackPolicy_def {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) :
    termFeedbackPolicy A B G Kf N x = (termFeedbackM A B G Kf N, termFeedbackV A B Kf N x) := by
  rfl

@[simp, grind =]
theorem termFeedbackPolicy_fst {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) :
    (termFeedbackPolicy A B G Kf N x).1 = termFeedbackM A B G Kf N := by
  rfl

@[simp, grind =]
theorem termFeedbackPolicy_snd {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (N : ℕ) (x : StateSpace n) :
    (termFeedbackPolicy A B G Kf N x).2 = termFeedbackV A B Kf N x := by
  rfl

/-- Causality of the terminal linear feedback policy: $\theta_f(x) \in \Theta$. -/
theorem termFeedbackPolicy_mem_causalPolicySpace {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) :
    termFeedbackPolicy A B G Kf N x ∈ causalPolicySpace N m q := by
  rw [mem_causalPolicySpace_iff]
  intro i j hij r c
  have hnot : ¬ ((j : ℕ) < (i : ℕ)) := Nat.not_lt.mpr hij
  simp [termFeedbackPolicy_fst, termFeedbackM_apply, hnot]

private noncomputable def termFeedbackState {n q N : ℕ} (Acl : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q)
    (k : Fin (N + 1)) : StateSpace n :=
  WithLp.toLp 2 fun r : Fin n ↦
    ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) r +
      ∑ j : Fin N,
        if (j : ℕ) < (k : ℕ) then
          ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r
        else 0

private lemma termFeedbackState_zero {n q N : ℕ} (Acl : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q) :
    termFeedbackState Acl G x w 0 = x := by
  ext r
  simp [termFeedbackState]

private lemma termFeedbackState_succ {n q N : ℕ} (Acl : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n) (w : Fin N → DistSpace q) (k : Fin N) :
    termFeedbackState Acl G x w k.succ =
      Acl.toEuclideanLin (termFeedbackState Acl G x w k.castSucc) + G.toEuclideanLin (w k) := by
  ext r
  simp only [termFeedbackState, PiLp.add_apply, Matrix.toLpLin_apply, Fin.val_succ,
    Fin.val_castSucc]
  have hA : ∑ s : Fin n, Acl r s * ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) s =
      ((Acl ^ ((k : ℕ) + 1)) *ᵥ x.ofLp) r := by
    have h1 : (Acl *ᵥ ((Acl ^ (k : ℕ)) *ᵥ x.ofLp)) r = ((Acl ^ ((k : ℕ) + 1)) *ᵥ x.ofLp) r := by
      rw [Matrix.mulVec_mulVec, ← pow_succ']
    simpa [Matrix.mulVec_apply, dotProduct] using h1
  have hconv : (∑ s : Fin n, Acl r s *
        ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then
          ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) s else 0) +
      (G *ᵥ (w k).ofLp) r =
      ∑ j : Fin N, if (j : ℕ) < (k : ℕ) + 1 then
        ((Acl ^ ((k : ℕ) + 1 - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ j : Fin N, ∑ s : Fin n, Acl r s *
          (if (j : ℕ) < (k : ℕ) then
            ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) s else 0) =
        ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then
          ((Acl ^ ((k : ℕ) + 1 - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjk
      · have h1 : (Acl *ᵥ ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp)) r =
            ((Acl ^ ((k : ℕ) + 1 - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
            show (k : ℕ) - 1 - (j : ℕ) + 1 = (k : ℕ) + 1 - 1 - (j : ℕ) by omega]
        simpa [Matrix.mulVec_apply, dotProduct] using h1
      · simp
    rw [hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j : Fin N ↦
        if (j : ℕ) < (k : ℕ) + 1 then
          ((Acl ^ ((k : ℕ) + 1 - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0)
        (Finset.mem_univ k)]
    have hk0 : ¬ ((k : ℕ) < (k : ℕ)) := Nat.lt_irrefl _
    have hk1 : (k : ℕ) < (k : ℕ) + 1 := Nat.lt_succ_self _
    have hpow0 : (k : ℕ) + 1 - 1 - (k : ℕ) = 0 := by omega
    simp only [hk0, ↓reduceIte, hk1, hpow0, pow_zero, Matrix.one_mul, zero_add]
    rw [add_comm ((G *ᵥ (w k).ofLp) r)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hiff : ((j : ℕ) < (k : ℕ)) ↔ ((j : ℕ) < (k : ℕ) + 1) := by omega
    simp [hiff]
  calc ((Acl ^ ((k : ℕ) + 1)) *ᵥ x.ofLp) r +
        ∑ j : Fin N, (if (j : ℕ) < (k : ℕ) + 1 then
          ((Acl ^ ((k : ℕ) + 1 - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0)
      = (∑ s : Fin n, Acl r s * ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) s) +
          ((∑ s : Fin n, Acl r s * ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then
            ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) s else 0) +
            (G *ᵥ (w k).ofLp) r) := by rw [← hA, ← hconv]
    _ = (Acl *ᵥ fun s ↦ ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) s + ∑ j : Fin N,
          if (j : ℕ) < (k : ℕ) then
            ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) s else 0) r +
          (G *ᵥ (w k).ofLp) r := by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, mul_add,
          Finset.sum_add_distrib]
        ring

private lemma policyInput_termFeedbackPolicy_eq_state {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n)
    (w : Fin N → DistSpace q) (k : Fin N) :
    policyInput (termFeedbackPolicy A B G Kf N x) w k =
      Kf.toEuclideanLin (termFeedbackState (A + B * Kf) G x w k.castSucc) := by
  let Acl := A + B * Kf
  ext i
  have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (k, i))
    (stackSeq_policyInput (termFeedbackPolicy A B G Kf N x) w)
  rw [stackSeq_apply] at hsp
  have hleft : (policyInput (termFeedbackPolicy A B G Kf N x) w k).ofLp i =
      ((termFeedbackM A B G Kf N).toEuclideanLin (stackSeq w) + termFeedbackV A B Kf N x).ofLp
        (k, i) := by
    simpa [policyInput_def, unstackSeq_apply] using hsp
  rw [hleft]
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, termFeedbackV_apply, termFeedbackState,
    Fin.val_castSucc]
  have hx_eq : ((Kf * Acl ^ (k : ℕ)) *ᵥ x.ofLp) i =
      ∑ r : Fin n, Kf i r * ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) r := by
    have h1 : (Kf *ᵥ ((Acl ^ (k : ℕ)) *ᵥ x.ofLp)) i = ((Kf * Acl ^ (k : ℕ)) *ᵥ x.ofLp) i := by
      rw [Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec_apply, dotProduct] using h1.symm
  have hw_eq :
      ((termFeedbackM A B G Kf N) *ᵥ (stackSeq w).ofLp) (k, i) =
      ∑ r : Fin n, Kf i r * ∑ j : Fin N,
        if (j : ℕ) < (k : ℕ) then
          ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0 := by
    calc ((termFeedbackM A B G Kf N) *ᵥ (stackSeq w).ofLp) (k, i)
        = ∑ j : Fin N, ∑ c : Fin q,
            (if (j : ℕ) < (k : ℕ) then
              (Kf * Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) i c else 0) * (w j).ofLp c := by
            simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, termFeedbackM_apply,
              stackSeq_apply, Acl]
      _ = ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then
            (Kf *ᵥ ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp)) i else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hjk
            · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
              simp [Matrix.mulVec_apply, dotProduct]
            · simp
      _ = ∑ j : Fin N, ∑ r : Fin n, Kf i r *
            (if (j : ℕ) < (k : ℕ) then
              ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hjk
            · simp [Matrix.mulVec_apply, dotProduct]
            · simp
      _ = ∑ r : Fin n, ∑ j : Fin N, Kf i r *
            (if (j : ℕ) < (k : ℕ) then
              ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  change ((termFeedbackM A B G Kf N) *ᵥ (stackSeq w).ofLp) (k, i) +
      ((Kf * Acl ^ (k : ℕ)) *ᵥ x.ofLp) i =
      (Kf *ᵥ fun r ↦ ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) r + ∑ j : Fin N,
        if (j : ℕ) < (k : ℕ) then
          ((Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G) *ᵥ (w j).ofLp) r else 0) i
  rw [hw_eq, hx_eq]
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, mul_add,
    Finset.sum_add_distrib]
  ring

private lemma openLoopState_termFeedbackPolicy_eq_state {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n)
    (w : Fin N → DistSpace q) (k : Fin (N + 1)) :
    openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w k =
      termFeedbackState (A + B * Kf) G x w k := by
  induction k using Fin.induction with
  | zero => rw [openLoopState_zero, termFeedbackState_zero]
  | succ k ih =>
      rw [openLoopState_castSucc_succ, ih, policyInput_termFeedbackPolicy_eq_state,
        termFeedbackState_succ]
      ext r
      simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, Pi.add_apply]

/-- Closed-loop state recursion along the terminal linear feedback policy $\theta_f(x)$:
$x(k+1) = (A + B K_f) x(k) + G w(k)$ (`paper.tex:683`). -/
theorem openLoopState_termFeedbackPolicy {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n)
    (w : Fin N → DistSpace q) (k : Fin N) :
    openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w k.succ =
      (A + B * Kf).toEuclideanLin
        (openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w k.castSucc) +
        G.toEuclideanLin (w k) := by
  rw [openLoopState_termFeedbackPolicy_eq_state, openLoopState_termFeedbackPolicy_eq_state,
    termFeedbackState_succ]

/-- Feedback input identity along the terminal linear feedback policy $\theta_f(x)$:
$u(k) = K_f x(k)$ (`paper.tex:669-679`). -/
theorem policyInput_termFeedbackPolicy {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n)
    (w : Fin N → DistSpace q) (k : Fin N) :
    policyInput (termFeedbackPolicy A B G Kf N x) w k =
      Kf.toEuclideanLin
        (openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w
          k.castSucc) := by
  rw [policyInput_termFeedbackPolicy_eq_state, openLoopState_termFeedbackPolicy_eq_state]

/-- Robust feasibility of the terminal linear feedback policy $\theta_f(x) \in \Pi(x)$ for every
$x \in \mathbb{X}_f$ (`paper.tex:680`). -/
theorem termFeedbackPolicy_mem_feasiblePolicies {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} (Kf : Matrix (Fin m) (Fin n) ℝ)
    (hZ_kf : ∀ y ∈ Xf, (y, Kf.toEuclideanLin y) ∈ Z)
    (hXf_kf : ∀ y ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin y + G.toEuclideanLin w ∈ Xf)
    {x : StateSpace n} (hx : x ∈ Xf) :
    termFeedbackPolicy A B G Kf N x ∈ feasiblePolicies A B G Z Xf W N x := by
  rw [mem_feasiblePolicies_iff]
  refine ⟨termFeedbackPolicy_mem_causalPolicySpace A B G Kf x, fun w hw ↦ ?_⟩
  have hstate_mem (k : Fin (N + 1)) :
      openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w k ∈ Xf := by
    induction k using Fin.induction with
    | zero => simpa [openLoopState_zero] using hx
    | succ k ih =>
        rw [openLoopState_termFeedbackPolicy]
        exact hXf_kf _ ih _ (hw k)
  refine ⟨fun k ↦ ?_, hstate_mem (Fin.last N)⟩
  rw [policyInput_termFeedbackPolicy]
  exact hZ_kf _ (hstate_mem k.castSucc)

/-- Under Assumption 3.1 (`TerminalCostConstraint`), the terminal set $\mathbb{X}_f$ is
contained in the feasible set $\mathcal{X}$. -/
theorem subset_feasibleSet_of_terminalCostConstraint {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    {W : Set (DistSpace q)} (hterm : TerminalCostConstraint A B G Q R P Z Xf W) :
    Xf ⊆ feasibleSet A B G Z Xf W N := by
  rcases (terminalCostConstraint_iff).mp hterm with ⟨_, _, Kf, _, hZ_kf, hXf_kf⟩
  intro x hx
  exact (mem_feasibleSet_iff).mpr ⟨termFeedbackPolicy A B G Kf N x,
    termFeedbackPolicy_mem_feasiblePolicies Kf hZ_kf hXf_kf hx⟩

/-- Worst-case expected cost upper bound for the terminal linear feedback policy $\theta_f(x)$
(`paper.tex:680-688`): $V_d(x, \theta_f(x)) \le V_f(x) + N \delta_d$. -/
theorem worstCaseCost_termFeedbackPolicy_le {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} (hcost : PosSemidefCost Q R P)
    {Kf : Matrix (Fin m) (Fin n) ℝ}
    (hLyap : (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) :
    worstCaseCost A B G Q R P d x (termFeedbackPolicy A B G Kf N x) ≤
      terminalCost P x + (N : ℝ) * worstCaseStageTrace G P d := by
  rcases (posSemidefCost_iff).mp hcost with ⟨_, _, hP⟩
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨hd1, hd2, hreal⟩
  rw [worstCaseCost_def]
  refine csSup_le ((nonempty_horizonGelbrichSet N hd1 hd2).image _) ?_
  rintro _ ⟨bfS, hbfS, rfl⟩
  rcases (mem_horizonGelbrichSet_iff).mp hbfS with ⟨S, hS_ball, rfl⟩
  choose ν hν_zm hν_lp hν_cov using fun k ↦ hreal (S k) (hS_ball k)
  have hν_gb (k : Fin N) : ν k ∈ gelbrichAmbiguitySet W d :=
    (mem_gelbrichAmbiguitySet_iff).mpr ⟨hν_zm k, hν_lp k, hν_cov k ▸ hS_ball k⟩
  have : ∀ k : Fin N, IsProbabilityMeasure (ν k) :=
    fun k ↦ ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).1
  let μ := Measure.pi ν
  have hint_pi := integral_paramHorizonCost_pi (A := A) (B := B) (G := G) hcost x
    (termFeedbackPolicy A B G Kf N x) ν hν_gb
  have hcov_eq : (fun k ↦ secondMomentMatrix (ν k)) = S := funext hν_cov
  dsimp only
  rw [← hcov_eq, ← hint_pi.2]
  let Acl := A + B * Kf
  let xk (w : Fin N → DistSpace q) (k : Fin (N + 1)) : StateSpace n :=
    openLoopState A B G x (policyInput (termFeedbackPolicy A B G Kf N x) w) w k
  have hpt (w : Fin N → DistSpace q) :
      paramHorizonCost A B G Q R P x (termFeedbackPolicy A B G Kf N x) w ≤
        terminalCost P x + ∑ k : Fin N,
          (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
            ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) := by
    have htelesc :
        ∑ k : Fin N, (terminalCost P (xk w k.succ) - terminalCost P (xk w k.castSucc)) =
          terminalCost P (xk w (Fin.last N)) - terminalCost P x := by
      have h1 := Fin.sum_univ_succ fun k : Fin (N + 1) ↦ terminalCost P (xk w k)
      have h2 := Fin.sum_univ_castSucc fun k : Fin (N + 1) ↦ terminalCost P (xk w k)
      have h0 : xk w 0 = x := openLoopState_zero A B G x _ w
      rw [h0] at h1
      rw [Finset.sum_sub_distrib]
      linarith
    have hsum_step :
        ∑ k : Fin N, (terminalCost P (xk w k.succ) - terminalCost P (xk w k.castSucc) +
            stageCost Q R (xk w k.castSucc)
              (policyInput (termFeedbackPolicy A B G Kf N x) w k)) ≤
          ∑ k : Fin N, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
            ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hxk : xk w k.succ = Acl.toEuclideanLin (xk w k.castSucc) + G.toEuclideanLin (w k) :=
        openLoopState_termFeedbackPolicy A B G Kf x w k
      have huk : policyInput (termFeedbackPolicy A B G Kf N x) w k =
          Kf.toEuclideanLin (xk w k.castSucc) :=
        policyInput_termFeedbackPolicy A B G Kf x w k
      rw [hxk, huk]
      exact single_step_lyap_bound (G := G) hP hLyap (xk w k.castSucc) (w k)
    rw [paramHorizonCost_def, detHorizonCost_def]
    rw [Finset.sum_add_distrib, htelesc] at hsum_step
    linarith
  have hm_ev (k : Fin N) : AEMeasurable (fun w : Fin N → DistSpace q ↦ w k) μ :=
    (continuous_apply k).measurable.aemeasurable
  have hlp (k : Fin N) : MemLp (fun w : Fin N → DistSpace q ↦ w k) 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hm_ev k)).mp
      ((measurePreserving_eval ν k).map_eq ▸ hν_lp k)
  have hcross (k : Fin N) :
      Integrable (fun w ↦ 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ) μ ∧
      ∫ w, 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ ∂μ = 0 := by
    have hzm := (mem_zeroMeanMeasures_iff).mp (hν_zm k)
    have hW_int : Integrable (fun w : Fin N → DistSpace q ↦ w k) μ :=
      (integrable_map_measure aestronglyMeasurable_id (hm_ev k)).mp
        ((measurePreserving_eval ν k).map_eq ▸ hzm.2.2.1)
    have hW_zero : ∫ w : Fin N → DistSpace q, w k ∂μ = 0 := by
      rw [show (∫ w : Fin N → DistSpace q, w k ∂μ) = ∫ w, id (w k) ∂μ from rfl,
        ← integral_map (hm_ev k) aestronglyMeasurable_id, (measurePreserving_eval ν k).map_eq]
      exact hzm.2.2.2
    have hxk_eq (w : Fin N → DistSpace q) :
        xk w k.castSucc = WithLp.toLp 2 ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) +
          ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then
            (Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G).toEuclideanLin (w j) else 0 := by
      rw [show xk w k.castSucc = termFeedbackState Acl G x w k.castSucc from
        openLoopState_termFeedbackPolicy_eq_state A B G Kf x w k.castSucc]
      ext r
      have hsum_apply (g : Fin N → StateSpace n) :
          (∑ j : Fin N, g j).ofLp r = ∑ j : Fin N, (g j).ofLp r := by
        simp
      simp only [termFeedbackState, Fin.val_castSucc, PiLp.add_apply, hsum_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · simp only [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
      · simp
    have hZ_lp : MemLp (fun w ↦ (Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc)) 2 μ := by
      have hterm_lp (j : Fin N) :
          MemLp (fun w : Fin N → DistSpace q ↦ if (j : ℕ) < (k : ℕ) then
            (Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G).toEuclideanLin (w j) else 0) 2 μ := by
        split_ifs
        · exact (Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G).toEuclideanLin.toContinuousLinearMap.comp_memLp'
            (hlp j)
        · exact memLp_const 0
      have hxk_lp : MemLp (fun w ↦ xk w k.castSucc) 2 μ := by
        simp_rw [hxk_eq]
        exact (memLp_const _).add (memLp_finsetSum Finset.univ fun j _ ↦ hterm_lp j)
      exact (Gᵀ * P * Acl).toEuclideanLin.toContinuousLinearMap.comp_memLp' hxk_lp
    have hind_k :
        (fun w ↦ (Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc)) ⟂ᵢ[μ] (fun w ↦ w k) := by
      let s : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < (k : ℕ)
      let t : Finset (Fin N) := {k}
      have hst : Disjoint s t :=
        Finset.disjoint_singleton_right.mpr (by simp [s])
      let φ : (↥s → DistSpace q) → DistSpace q := fun f ↦
        (Gᵀ * P * Acl).toEuclideanLin
          (WithLp.toLp 2 ((Acl ^ (k : ℕ)) *ᵥ x.ofLp) +
            ∑ j : ↥s, (Acl ^ ((k : ℕ) - 1 - (j.1 : ℕ)) * G).toEuclideanLin (f j))
      let ψ : (↥t → DistSpace q) → DistSpace q := fun g ↦ g ⟨k, Finset.mem_singleton_self k⟩
      have hφ_cont : Continuous φ := by
        dsimp only [φ]
        fun_prop
      have hψ_cont : Continuous ψ := continuous_apply (⟨k, Finset.mem_singleton_self k⟩ : ↥t)
      have hφ_eq (w : Fin N → DistSpace q) :
          φ (fun j : ↥s ↦ w j.1) = (Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc) := by
        dsimp only [φ]
        rw [hxk_eq w]
        congr 2
        rw [Finset.sum_coe_sort s fun j ↦
            (Acl ^ ((k : ℕ) - 1 - (j : ℕ)) * G).toEuclideanLin (w j),
          Finset.sum_filter]
      rw [show (fun w ↦ (Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc)) =
          fun w ↦ φ (fun j : ↥s ↦ w j.1) from funext fun w ↦ (hφ_eq w).symm]
      exact iIndepFun_comp_set (ProbabilityTheory.iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id)
        (fun i ↦ (continuous_apply i).measurable) hst hφ_cont.measurable hψ_cont.measurable
    exact integral_two_mul_inner_eq_zero hZ_lp (hlp k) hW_int hW_zero hind_k
  have hquad (k : Fin N) :
      Integrable (fun w ↦ ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) μ ∧
      ∫ w, ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ ∂μ ≤ worstCaseStageTrace G P d := by
    have hq := integral_quadForm_eq_trace_secondMoment (Gᵀ * P * G) (hν_lp k)
    have hq_map : Integrable (fun w ↦ ⟪w, (Gᵀ * P * G).toEuclideanLin w⟫_ℝ)
        (μ.map fun w : Fin N → DistSpace q ↦ w k) :=
      (measurePreserving_eval ν k).map_eq.symm ▸ hq.1
    refine ⟨(integrable_map_measure hq_map.aestronglyMeasurable (hm_ev k)).mp hq_map, ?_⟩
    rw [← integral_map (hm_ev k) hq_map.aestronglyMeasurable, (measurePreserving_eval ν k).map_eq,
      hq.2, hν_cov k]
    exact trace_mul_le_worstCaseStageTrace G P hd1 hd2 (hS_ball k)
  have hrhs_int : Integrable (fun w : Fin N → DistSpace q ↦
      terminalCost P x + ∑ k : Fin N,
        (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
          ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ)) μ :=
    (integrable_const _).add (MeasureTheory.integrable_finsetSum _ fun k _ ↦
      (hcross k).1.add (hquad k).1)
  have hmono := integral_mono hint_pi.1 hrhs_int hpt
  have hsum_int :
      ∫ w, ∑ k : Fin N, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
          ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) ∂μ =
        ∑ k : Fin N, ∫ w, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
          ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) ∂μ :=
    MeasureTheory.integral_finsetSum _ fun k _ ↦ (hcross k).1.add (hquad k).1
  rw [integral_add (f := fun _ ↦ terminalCost P x)
      (g := fun w ↦ ∑ k : Fin N, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
        ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ))
      (integrable_const _) (MeasureTheory.integrable_finsetSum _ fun k _ ↦
        (hcross k).1.add (hquad k).1),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hsum_int] at hmono
  have hsum_le :
      ∑ k : Fin N, ∫ w, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
          ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) ∂μ ≤
        (N : ℝ) * worstCaseStageTrace G P d := by
    calc ∑ k : Fin N, ∫ w, (2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (xk w k.castSucc), w k⟫_ℝ +
            ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ) ∂μ
        = ∑ k : Fin N, ∫ w, ⟪w k, (Gᵀ * P * G).toEuclideanLin (w k)⟫_ℝ ∂μ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_add (hcross k).1 (hquad k).1, (hcross k).2, zero_add]
      _ ≤ ∑ _k : Fin N, worstCaseStageTrace G P d :=
          Finset.sum_le_sum fun k _ ↦ (hquad k).2
      _ = (N : ℝ) * worstCaseStageTrace G P d := by simp
  linarith

end TerminalFeedback

/-! ### 2. Lemma 4.2: Quadratic Upper Bound on Optimal Value Function -/

section UpperBound

/-- Operator-norm quadratic upper bound $|y|_M^2 \le \|M\| \, \|y\|^2$. -/
theorem quadForm_le_opNorm_mul_norm_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    quadForm M y ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by
  rw [quadForm_apply]
  calc ⟪y, M.toEuclideanLin y⟫_ℝ
      ≤ ‖y‖ * ‖M.toEuclideanLin y‖ := real_inner_le_norm y _
    _ ≤ ‖y‖ * (‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (M.toEuclideanLin.toContinuousLinearMap.le_opNorm y)
          (norm_nonneg y)
    _ = ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ ^ 2 := by ring

/-- Quadratic upper bound on $V_d^0$ (`Lemma 4.2` without requiring $Q \succ 0$): under
Assumptions 2.1(ii), 2.2, and 3.1, if either $\mathcal{X}$ is bounded or
$\mathbb{X}_f = \mathbb{R}^n$, there exists $c_2 > 0$ such that
$V_d^0(x) \le c_2 |x|^2 + N \max_{\Sigma \in \mathbb{B}_d} \mathrm{tr}(G' P G \Sigma)$
for all $d \in \mathcal{D}$ and $x \in \mathcal{X}$. -/
theorem optimalValue_upperbound_of_bdd_or_univ {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (hbdd_or_univ : Bornology.IsBounded (feasibleSet A B G Z Xf W N) ∨ Xf = Set.univ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        optimalValue A B G Q R P Z Xf W N d x ≤
          c₂ * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d := by
  rcases (terminalCostConstraint_iff).mp hterm with ⟨hP, h0Xf, Kf, hLyap, hZ_kf, hXf_kf⟩
  let cP := ‖P.toEuclideanLin.toContinuousLinearMap‖
  have hXf_bound {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
      {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N) (hxXf : x ∈ Xf) :
      optimalValue A B G Q R P Z Xf W N d x ≤
        cP * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d := by
    have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
    have hV_le : optimalValue A B G Q R P Z Xf W N d x ≤
        worstCaseCost A B G Q R P d x (termFeedbackPolicy A B G Kf N x) :=
      (isLeast_optimalValue hreg hd_mem.1 hd_mem.2.1 hx).2
        ⟨termFeedbackPolicy A B G Kf N x,
          termFeedbackPolicy_mem_feasiblePolicies Kf hZ_kf hXf_kf hxXf, rfl⟩
    have hW_le := worstCaseCost_termFeedbackPolicy_le (A := A) (B := B) (G := G) (N := N)
      hcost hLyap hd x
    have hT_le : terminalCost P x ≤ cP * ‖x‖ ^ 2 := by
      rw [terminalCost_def]; exact quadForm_le_opNorm_mul_norm_sq P x
    linarith
  rcases hbdd_or_univ with hX_bdd | hXf_univ
  · rcases (dynamicsRegularities_iff).mp hreg with
      ⟨hZU, _, _, _, hU_bdd, _, _, _, hW_bdd, _, _, _, _, _, _, _⟩
    obtain ⟨rX₀, hrX₀⟩ := hX_bdd.subset_closedBall (0 : StateSpace n)
    obtain ⟨rU₀, hrU₀⟩ := hU_bdd.subset_closedBall (0 : InputSpace m)
    obtain ⟨rW₀, hrW₀⟩ := hW_bdd.subset_closedBall (0 : DistSpace q)
    let rX := max 0 rX₀
    let rU := max 0 rU₀
    let rW := max 0 rW₀
    have hrX_nn : 0 ≤ rX := le_max_left 0 _
    have hrU_nn : 0 ≤ rU := le_max_left 0 _
    have hrW_nn : 0 ≤ rW := le_max_left 0 _
    have hx_norm {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N) : ‖x‖ ≤ rX := by
      have h := hrX₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact h.trans (le_max_right _ _)
    have hu_norm {u : InputSpace m} (hu : u ∈ U) : ‖u‖ ≤ rU := by
      have h := hrU₀ hu
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact h.trans (le_max_right _ _)
    have hw_norm {w : DistSpace q} (hw : w ∈ W) : ‖w‖ ≤ rW := by
      have h := hrW₀ hw
      rw [Metric.mem_closedBall, dist_zero_right] at h
      exact h.trans (le_max_right _ _)
    let cA := ‖A.toEuclideanLin.toContinuousLinearMap‖
    let cB := ‖B.toEuclideanLin.toContinuousLinearMap‖
    let cG := ‖G.toEuclideanLin.toContinuousLinearMap‖
    let rStep : ℕ → ℝ := Nat.rec rX fun _ r ↦ cA * r + cB * rU + cG * rW
    have hrStep_nn (k : ℕ) : 0 ≤ rStep k := by
      induction k with
      | zero => exact hrX_nn
      | succ k ih => exact add_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) ih)
          (mul_nonneg (norm_nonneg _) hrU_nn)) (mul_nonneg (norm_nonneg _) hrW_nn)
    let MX := ∑ k : Fin (N + 1), rStep k.1
    have hMX_nn : 0 ≤ MX := Finset.sum_nonneg fun k _ ↦ hrStep_nn k.1
    let cQ := ‖Q.toEuclideanLin.toContinuousLinearMap‖
    let cR := ‖R.toEuclideanLin.toContinuousLinearMap‖
    let M₀ := (N : ℝ) * (cQ * MX ^ 2 + cR * rU ^ 2) + cP * MX ^ 2
    have hM₀_nn : 0 ≤ M₀ := by
      have : 0 ≤ cQ := norm_nonneg _
      have : 0 ≤ cR := norm_nonneg _
      have : 0 ≤ cP := norm_nonneg _
      positivity
    have hparam_le {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N)
        {θ : PolicyParam N m q} (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x)
        {w : Fin N → DistSpace q} (hw : ∀ k, w k ∈ W) :
        paramHorizonCost A B G Q R P x θ w ≤ M₀ := by
      have hfeas := ((mem_feasiblePolicies_iff).mp hθ).2 w hw
      have hstate_le (k : Fin (N + 1)) :
          ‖openLoopState A B G x (policyInput θ w) w k‖ ≤ rStep k.1 := by
        induction k using Fin.induction with
        | zero =>
            rw [openLoopState_zero]
            exact hx_norm hx
        | succ k ih =>
            rw [openLoopState_castSucc_succ]
            have huU : policyInput θ w k ∈ U := (Set.mem_prod.mp (hZU (hfeas.1 k))).2
            have h1 := norm_add_le
              (A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc) +
                B.toEuclideanLin (policyInput θ w k))
              (G.toEuclideanLin (w k))
            have h2 := norm_add_le
              (A.toEuclideanLin (openLoopState A B G x (policyInput θ w) w k.castSucc))
              (B.toEuclideanLin (policyInput θ w k))
            have hA := (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
            have hB := (B.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hu_norm huU) (norm_nonneg _))
            have hG := (G.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hw_norm (hw k)) (norm_nonneg _))
            simpa [rStep] using h1.trans (add_le_add (h2.trans (add_le_add hA hB)) hG)
      have hstate_MX (k : Fin (N + 1)) :
          ‖openLoopState A B G x (policyInput θ w) w k‖ ≤ MX :=
        (hstate_le k).trans (Finset.single_le_sum (fun j _ ↦ hrStep_nn j.1) (Finset.mem_univ k))
      have hstage_le (k : Fin N) :
          stageCost Q R (openLoopState A B G x (policyInput θ w) w k.castSucc)
            (policyInput θ w k) ≤ cQ * MX ^ 2 + cR * rU ^ 2 := by
        rw [stageCost_def]
        have huU : policyInput θ w k ∈ U := (Set.mem_prod.mp (hZU (hfeas.1 k))).2
        have hq := (quadForm_le_opNorm_mul_norm_sq Q _).trans
          (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (openLoopState A B G x (policyInput θ w) w
              k.castSucc), hstate_MX k.castSucc]) (hstate_MX k.castSucc)) (norm_nonneg _))
        have hr := (quadForm_le_opNorm_mul_norm_sq R _).trans
          (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (policyInput θ w k), hu_norm huU])
              (hu_norm huU)) (norm_nonneg _))
        exact add_le_add hq hr
      have hterm_le :
          terminalCost P (openLoopState A B G x (policyInput θ w) w (Fin.last N)) ≤
            cP * MX ^ 2 := by
        rw [terminalCost_def]
        exact (quadForm_le_opNorm_mul_norm_sq P _).trans
          (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (openLoopState A B G x (policyInput θ w) w
              (Fin.last N)), hstate_MX (Fin.last N)]) (hstate_MX (Fin.last N))) (norm_nonneg _))
      rw [paramHorizonCost_def, detHorizonCost_def]
      calc (∑ k : Fin N, stageCost Q R (openLoopState A B G x (policyInput θ w) w k.castSucc)
              (policyInput θ w k)) +
            terminalCost P (openLoopState A B G x (policyInput θ w) w (Fin.last N))
          ≤ (∑ _k : Fin N, (cQ * MX ^ 2 + cR * rU ^ 2)) + cP * MX ^ 2 :=
            add_le_add (Finset.sum_le_sum fun k _ ↦ hstage_le k) hterm_le
        _ = M₀ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            M₀]
    have hV_M₀ {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
        {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N) :
        optimalValue A B G Q R P Z Xf W N d x ≤ M₀ := by
      have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
      obtain ⟨θ, hθ⟩ := (mem_feasibleSet_iff).mp hx
      obtain ⟨_, _, ⟨μ, hμ_hab, _, hμ_eq⟩, _⟩ :=
        worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ
      rcases (mem_horizonAmbiguitySet_iff).mp hμ_hab with ⟨hμ_prob, hμ_supp, _, _⟩
      have hW_ae : ∀ᵐ w ∂μ, ∀ k : Fin N, w k ∈ W :=
        (ae_iff.mpr hμ_supp).mono fun w hw k ↦ hw k (Set.mem_univ k)
      have hcont : Continuous (paramHorizonCost A B G Q R P x θ) := by
        have hstack_cont : Continuous (stackSeq : (Fin N → DistSpace q) → StackedDist N q) :=
          ({ toFun := stackSeq
             map_add' := fun _ _ ↦ by ext ⟨k, i⟩; simp [stackSeq_apply]
             map_smul' := fun _ _ ↦ by ext ⟨k, i⟩; simp [stackSeq_apply] } :
            (Fin N → DistSpace q) →ₗ[ℝ] StackedDist N q).continuous_of_finiteDimensional
        rw [show paramHorizonCost A B G Q R P x θ = fun w ↦
            ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
              (costMatrixHu A B Q R P N).toEuclideanLin θ.2 +
              (costMatrixHu A B Q R P N * θ.1 +
                costMatrixHw (m := m) A G Q P N).toEuclideanLin (stackSeq w)‖ ^ 2 by
          ext w; exact paramHorizonCost_eq_norm_sq hcost x θ w]
        exact (continuous_const.add
          ((costMatrixHu A B Q R P N * θ.1 +
            costMatrixHw (m := m) A G Q P N).toEuclideanLin.toContinuousLinearMap.continuous.comp
            hstack_cont)).norm.pow 2
      have hint : Integrable (paramHorizonCost A B G Q R P x θ) μ := by
        refine (integrable_const M₀).mono' hcont.aestronglyMeasurable (hW_ae.mono fun w hw ↦ ?_)
        have hnn : 0 ≤ paramHorizonCost A B G Q R P x θ w := by
          rw [paramHorizonCost_eq_norm_sq hcost]; exact sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        exact hparam_le hx hθ hw
      have hle_M₀ : ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ ≤ M₀ := by
        have h := integral_mono_ae hint (integrable_const M₀)
          (hW_ae.mono fun w hw ↦ hparam_le hx hθ hw)
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
      exact ((isLeast_optimalValue hreg hd_mem.1 hd_mem.2.1 hx).2
        ⟨θ, hθ, rfl⟩).trans (hμ_eq ▸ hle_M₀)
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0Xf)
    refine ⟨max (cP + 1) (M₀ / ρ ^ 2 + 1), by positivity, fun d hd x hx ↦ ?_⟩
    by_cases hxXf : x ∈ Xf
    · have hcP_le : cP ≤ max (cP + 1) (M₀ / ρ ^ 2 + 1) :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
      have h1 := hXf_bound hd hx hxXf
      have h2 : cP * ‖x‖ ^ 2 ≤ max (cP + 1) (M₀ / ρ ^ 2 + 1) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcP_le (sq_nonneg _)
      linarith
    · have hρ_le : ρ ≤ ‖x‖ := by
        by_contra hlt
        push Not at hlt
        exact hxXf (hρ_ball (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      have hsq_le : ρ ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [hρ_pos]) hρ_le
      have hdiv_nn : 0 ≤ M₀ / ρ ^ 2 := div_nonneg hM₀_nn (sq_nonneg ρ)
      have hM₀_eq : M₀ = (M₀ / ρ ^ 2) * ρ ^ 2 := by
        have hρ_ne : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ_pos.ne'
        field_simp
      have hdiv_le : M₀ / ρ ^ 2 ≤ max (cP + 1) (M₀ / ρ ^ 2 + 1) :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      have htr_nn : 0 ≤ (N : ℝ) * worstCaseStageTrace G P d :=
        mul_nonneg (Nat.cast_nonneg N) (worstCaseStageTrace_nonneg G hP
          ((mem_compatibleAmbiguityParams_iff).mp hd).1
          ((mem_compatibleAmbiguityParams_iff).mp hd).2.1)
      have h1 : M₀ ≤ max (cP + 1) (M₀ / ρ ^ 2 + 1) * ‖x‖ ^ 2 := by
        calc M₀ = (M₀ / ρ ^ 2) * ρ ^ 2 := hM₀_eq
          _ ≤ (M₀ / ρ ^ 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_le hdiv_nn
          _ ≤ max (cP + 1) (M₀ / ρ ^ 2 + 1) * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
      exact (hV_M₀ hd hx).trans (h1.trans (le_add_of_nonneg_right htr_nn))
  · refine ⟨cP + 1, by positivity, fun d hd x hx ↦ ?_⟩
    have hxXf : x ∈ Xf := hXf_univ ▸ Set.mem_univ x
    have h1 := hXf_bound hd hx hxXf
    have h2 : cP * ‖x‖ ^ 2 ≤ (cP + 1) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
    linarith

/-- **Lemma 4.2 (`\label{lem:upperbound}`, `paper.tex:660-707`)**: under Assumptions 2.1(ii), 2.2,
3.1, and 3.2, there exists $c_2 > 0$ such that
$V_d^0(x) \le c_2 |x|^2 + N \max_{\Sigma \in \mathbb{B}_d} \mathrm{tr}(G' P G \Sigma)$
for all $d \in \mathcal{D}$ and $x \in \mathcal{X}$. -/
theorem lemma_upperbound {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (htrack : PosDefStageCost A B G Q Z Xf W N) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ d ∈ compatibleAmbiguityParams W,
      ∀ x ∈ feasibleSet A B G Z Xf W N,
        optimalValue A B G Q R P Z Xf W N d x ≤
          c₂ * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d :=
  optimalValue_upperbound_of_bdd_or_univ hreg hcost hterm ((posDefStageCost_iff).mp htrack).2

end UpperBound

/-! ### 3. Theorem 3.2 and Corollary 3.3: Stage-Wise Performance and Mean-Squared ISS -/

section StagewisePerformance

private lemma exists_pos_mul_norm_sq_le_quadForm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ y : StateSpace n, c₁ * ‖y‖ ^ 2 ≤ quadForm Q y := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let S : Set (StateSpace n) := Metric.sphere (0 : StateSpace n) 1
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hn⟩ 1, ?_⟩
      simp [S, EuclideanSpace.single, PiLp.norm_single]
    have hS_comp : IsCompact S := isCompact_sphere (0 : StateSpace n) 1
    have hq_cont : Continuous (quadForm Q) := by
      rw [show quadForm Q = fun y ↦ ⟪y, Q.toEuclideanLin y⟫_ℝ from
        funext fun y ↦ quadForm_def Q y]
      exact continuous_id.inner Q.toEuclideanLin.toContinuousLinearMap.continuous
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hy₀_mem
    have hy₀_ne : y₀.ofLp ≠ 0 := fun h ↦ by
      have : y₀ = 0 := PiLp.ext fun i ↦ congr_fun h i
      simp [this] at hy₀_norm
    have hc₁_pos : 0 < quadForm Q y₀ := by
      rw [quadForm_apply, PiLp.inner_apply]
      have hpos := hQ.dotProduct_mulVec_pos hy₀_ne
      simpa [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.toLpLin_apply,
        dotProduct, mul_comm] using hpos
    refine ⟨quadForm Q y₀, hc₁_pos, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy, quadForm_apply]
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      let z : StateSpace n := ‖y‖⁻¹ • y
      have hz_mem : z ∈ S := by
        simp [S, z, norm_smul, inv_mul_cancel₀ hyn]
      have hle : quadForm Q y₀ ≤ quadForm Q z := hy₀_min hz_mem
      have hscale : quadForm Q z = (‖y‖ ^ 2)⁻¹ * quadForm Q y := by
        simp only [quadForm_apply, z, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hscale] at hle
      have hsq_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hyn
      exact (le_mul_inv_iff₀ hsq_pos).mp (by simpa [mul_comm] using hle)
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have hy0 : y = 0 := Subsingleton.elim y 0
    simp [hy0, quadForm_apply]

private lemma quadForm_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadForm M v := by
  rw [quadForm_apply, PiLp.inner_apply]
  simpa [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm] using hM.dotProduct_mulVec_nonneg v.ofLp

private lemma sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

/-- Iterated Lyapunov bound on the closed-loop expected optimal value $\mathbb{E}_{\mathbb{P}}[
V_d^0(\phi_d(k; x, \mathbf{w}_\infty))]$ under Assumptions 2.1(ii), 2.2, 3.1, and 3.2. -/
theorem integral_optimalValue_closedLoopTraj_le {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d
            (closedLoopTraj A B G κ d k x w)) μ ∧
          ∫ w, optimalValue A B G Q R P Z Xf W N d
            (closedLoopTraj A B G κ d k x w) ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  rcases (posDefStageCost_iff).mp htrack with ⟨hQ, _⟩
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_pos_mul_norm_sq_le_quadForm hQ
  obtain ⟨c₂₀, hc₂₀_pos, hc₂₀_le⟩ := lemma_upperbound hreg hcost hterm htrack
  let c₂ := max c₂₀ (c₁ + 1)
  have hc₁_lt_c₂ : c₁ < c₂ := lt_of_lt_of_le (lt_add_one c₁) (le_max_right _ _)
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁_lt_c₂
  let lam := 1 - c₁ / c₂
  have hratio_pos : 0 < c₁ / c₂ := div_pos hc₁_pos hc₂_pos
  have hratio_lt : c₁ / c₂ < 1 := (div_lt_one hc₂_pos).mpr hc₁_lt_c₂
  have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1_sub_pos : 0 < 1 - lam := sub_pos.mpr hlam_mem.2
  let B₀ := 1 + (N : ℝ) * (c₁ / c₂)
  have hB₀_pos : 0 < B₀ := by positivity
  let γ := (N : ℝ) + B₀ / (1 - lam)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨lam, hlam_mem, c₂, hc₂_pos, γ, hγ_pos, fun k x hx d hd μ hμ ↦ ?_⟩
  have : IsProbabilityMeasure μ := ((mem_infiniteAmbiguitySet_iff).mp hμ).1
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  have hP := (posSemidefCost_iff.mp hcost).2.2
  have hδ_nn : 0 ≤ worstCaseStageTrace G P d := worstCaseStageTrace_nonneg G hP hd1 hd2
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  let V_pos : StateSpace n → ℝ := fun y ↦
    max 0 ((feasibleSet A B G Z Xf W N).indicator (optimalValue A B G Q R P Z Xf W N d) y)
  have hV_eq {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      V_pos y = optimalValue A B G Q R P Z Xf W N d y := by
    dsimp only [V_pos]
    rw [Set.indicator_of_mem hy, max_eq_right (optimalValue_nonneg hreg hcost hd hy)]
  have hV_ae (j : ℕ) : (fun w ↦ V_pos (closedLoopTraj A B G κ d j x w)) =ᵐ[μ]
      fun w ↦ optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d j x w) :=
    (hlyap j).1.mono fun w hw ↦ hV_eq hw
  have hstage_ge (y : StateSpace n) (u : InputSpace m) :
      c₁ * ‖y‖ ^ 2 ≤ stageCost Q R y u := by
    rw [stageCost_def]
    have hu_nn := quadForm_nonneg (posSemidefCost_iff.mp hcost).2.1 u
    linarith [hc₁_le y]
  have hstep_rec (j : ℕ) :
      ∫ w, V_pos (closedLoopTraj A B G κ d (j + 1) x w) ∂μ ≤
        lam * ∫ w, V_pos (closedLoopTraj A B G κ d j x w) ∂μ +
          B₀ * worstCaseStageTrace G P d := by
    have hpt_ae : ∀ᵐ w ∂μ,
        (c₁ / c₂) * V_pos (closedLoopTraj A B G κ d j x w) -
          (N : ℝ) * (c₁ / c₂) * worstCaseStageTrace G P d ≤
          stageCost Q R (closedLoopTraj A B G κ d j x w)
            (κ d (closedLoopTraj A B G κ d j x w)) := by
      refine (hlyap j).1.mono fun w hw ↦ ?_
      have hupp : V_pos (closedLoopTraj A B G κ d j x w) ≤
          c₂ * ‖closedLoopTraj A B G κ d j x w‖ ^ 2 +
            (N : ℝ) * worstCaseStageTrace G P d := by
        rw [hV_eq hw]
        have h1 := hc₂₀_le d hd _ hw
        have h2 : c₂₀ * ‖closedLoopTraj A B G κ d j x w‖ ^ 2 ≤
            c₂ * ‖closedLoopTraj A B G κ d j x w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hupp hratio_pos.le
      have hratio_c₂ : (c₁ / c₂) * c₂ = c₁ := by field_simp
      rw [mul_add, ← mul_assoc, hratio_c₂] at hmul
      have hst := hstage_ge (closedLoopTraj A B G κ d j x w)
        (κ d (closedLoopTraj A B G κ d j x w))
      linarith
    have hint_lhs : Integrable (fun w ↦ (c₁ / c₂) * V_pos (closedLoopTraj A B G κ d j x w) -
        (N : ℝ) * (c₁ / c₂) * worstCaseStageTrace G P d) μ :=
      ((hlyap j).2.1.const_mul (c₁ / c₂)).sub (integrable_const _)
    have hint_int := integral_mono_ae hint_lhs (hlyap j).2.2.1 hpt_ae
    rw [integral_sub ((hlyap j).2.1.const_mul (c₁ / c₂)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_int
    have hdec := (hlyap j).2.2.2
    have hlam_eq : lam * ∫ w, V_pos (closedLoopTraj A B G κ d j x w) ∂μ =
        ∫ w, V_pos (closedLoopTraj A B G κ d j x w) ∂μ -
          (c₁ / c₂) * ∫ w, V_pos (closedLoopTraj A B G κ d j x w) ∂μ := by
      dsimp only [lam]; ring
    have hB_eq : B₀ * worstCaseStageTrace G P d =
        (N : ℝ) * (c₁ / c₂) * worstCaseStageTrace G P d + worstCaseStageTrace G P d := by
      dsimp only [B₀]; ring
    linarith
  have hiter :
      ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ ≤
        lam ^ k * optimalValue A B G Q R P Z Xf W N d x +
          (B₀ / (1 - lam)) * worstCaseStageTrace G P d := by
    induction k with
    | zero =>
        simp only [closedLoopTraj_zero, integral_const, probReal_univ, smul_eq_mul, one_mul,
          pow_zero, hV_eq hx]
        have hrem_nn : 0 ≤ (B₀ / (1 - lam)) * worstCaseStageTrace G P d :=
          mul_nonneg (div_nonneg hB₀_pos.le h1_sub_pos.le) hδ_nn
        linarith
    | succ k ih =>
        have hrec := hstep_rec k
        have hmul := mul_le_mul_of_nonneg_left ih hlam_mem.1.le
        have h1lam_ne : 1 - lam ≠ 0 := h1_sub_pos.ne'
        have hgeom : lam * ((B₀ / (1 - lam)) * worstCaseStageTrace G P d) +
            B₀ * worstCaseStageTrace G P d = (B₀ / (1 - lam)) * worstCaseStageTrace G P d := by
          field_simp; ring
        calc ∫ w, V_pos (closedLoopTraj A B G κ d (k + 1) x w) ∂μ
            ≤ lam * ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ +
                B₀ * worstCaseStageTrace G P d := hrec
          _ ≤ lam * (lam ^ k * optimalValue A B G Q R P Z Xf W N d x +
                (B₀ / (1 - lam)) * worstCaseStageTrace G P d) +
                B₀ * worstCaseStageTrace G P d := add_le_add hmul le_rfl
          _ = lam ^ (k + 1) * optimalValue A B G Q R P Z Xf W N d x +
                (B₀ / (1 - lam)) * worstCaseStageTrace G P d := by
              rw [pow_succ', mul_add, ← mul_assoc, add_assoc, hgeom]
  have hint_V : Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d
      (closedLoopTraj A B G κ d k x w)) μ :=
    (hlyap k).2.1.congr (hV_ae k)
  have hV_x : optimalValue A B G Q R P Z Xf W N d x ≤
      c₂ * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d := by
    have h1 := hc₂₀_le d hd x hx
    have h2 : c₂₀ * ‖x‖ ^ 2 ≤ c₂ * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    linarith
  have hpow_le : lam ^ k ≤ 1 := pow_le_one₀ hlam_mem.1.le hlam_mem.2.le
  have hpow_mul : lam ^ k * ((N : ℝ) * worstCaseStageTrace G P d) ≤
      (N : ℝ) * worstCaseStageTrace G P d :=
    mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg N) hδ_nn) hpow_le
  have hfinal : ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ ≤
      lam ^ k * c₂ * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
    calc ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ
        ≤ lam ^ k * optimalValue A B G Q R P Z Xf W N d x +
            (B₀ / (1 - lam)) * worstCaseStageTrace G P d := hiter
      _ ≤ lam ^ k * (c₂ * ‖x‖ ^ 2 + (N : ℝ) * worstCaseStageTrace G P d) +
            (B₀ / (1 - lam)) * worstCaseStageTrace G P d :=
          add_le_add (mul_le_mul_of_nonneg_left hV_x (pow_nonneg hlam_mem.1.le k)) le_rfl
      _ = lam ^ k * c₂ * ‖x‖ ^ 2 +
            (lam ^ k * ((N : ℝ) * worstCaseStageTrace G P d) +
              (B₀ / (1 - lam)) * worstCaseStageTrace G P d) := by ring
      _ ≤ lam ^ k * c₂ * ‖x‖ ^ 2 +
            ((N : ℝ) * worstCaseStageTrace G P d +
              (B₀ / (1 - lam)) * worstCaseStageTrace G P d) :=
          add_le_add le_rfl (add_le_add hpow_mul le_rfl)
      _ = lam ^ k * c₂ * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
          dsimp only [γ]; ring
  rw [← integral_congr_ae (hV_ae k)]
  exact ⟨hint_V, hfinal⟩

/-- **Theorem 3.2 (`\label{thm:resie}`, `paper.tex:447-453`, proof `711-740`)**: under
Assumptions 2.1(ii), 2.2, 3.1, and 3.2, for any DRMPC control law $\kappa_d$, there exist
$\lambda \in (0, 1)$ and $c, \gamma > 0$ such that
$\mathbb{E}_{\mathbb{P}}[\ell(\phi_d(k; x, \mathbf{w}_\infty), \kappa_d(\phi_d(k; x,
\mathbf{w}_\infty)))] \le \lambda^k c |x|^2 + \gamma \delta_d$
for all $k \ge 0$, $x \in \mathcal{X}$, $d \in \mathcal{D}$, and
$\mathbb{P} \in \mathcal{P}_d^\infty$. -/
theorem theorem_resie {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w))) μ ∧
          ∫ w, stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w)) ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  obtain ⟨lam, hlam, c, hc, γ, hγ, hbound⟩ :=
    integral_optimalValue_closedLoopTraj_le hN hreg hcost hterm htrack hκ
  refine ⟨lam, hlam, c, hc, γ, hγ, fun k x hx d hd μ hμ ↦ ?_⟩
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  obtain ⟨hint_V, hV_le⟩ := hbound k x hx d hd μ hμ
  have hκ_pt := ((isDRMPCControlLaw_iff).mp hκ).1
  have hstage_le_ae : ∀ᵐ w ∂μ,
      stageCost Q R (closedLoopTraj A B G κ d k x w)
        (κ d (closedLoopTraj A B G κ d k x w)) ≤
      optimalValue A B G Q R P Z Xf W N d (closedLoopTraj A B G κ d k x w) :=
    (hlyap k).1.mono fun w hw ↦
      stageCost_le_optimalValue hN hcost hd ((isPointwiseOptimalControl_iff).mp hκ_pt d hd _ hw)
  exact ⟨(hlyap k).2.2.1,
    (integral_mono_ae (hlyap k).2.2.1 hint_V hstage_le_ae).trans hV_le⟩

/-- **Corollary 3.3 (`\label{cor:mss}`, `paper.tex:457-463`)**: under Assumptions 2.1(ii), 2.2,
3.1, and 3.2, the closed-loop DRMPC system is mean-squared input-to-state stable (ISS): there exist
$\lambda \in (0, 1)$ and $c, \gamma > 0$ such that
$\mathbb{E}_{\mathbb{P}}[|\phi_d(k; x, \mathbf{w}_\infty)|^2] \le \lambda^k c |x|^2 + \gamma
\delta_d$ for all $k \ge 0$, $x \in \mathcal{X}$, $d \in \mathcal{D}$, and
$\mathbb{P} \in \mathcal{P}_d^\infty$. -/
theorem corollary_mss {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ ∧
          ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
            lam ^ k * c * ‖x‖ ^ 2 + γ * worstCaseStageTrace G P d := by
  rcases (posDefStageCost_iff).mp htrack with ⟨hQ, _⟩
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_pos_mul_norm_sq_le_quadForm hQ
  obtain ⟨lam, hlam, c₀, hc₀, γ₀, hγ₀, hresie⟩ :=
    theorem_resie hN hreg hcost hterm htrack hκ
  refine ⟨lam, hlam, c₀ / c₁, div_pos hc₀ hc₁_pos, γ₀ / c₁, div_pos hγ₀ hc₁_pos,
    fun k x hx d hd μ hμ ↦ ?_⟩
  obtain ⟨hint_stage, hstage_le⟩ := hresie k x hx d hd μ hμ
  have hκ_d := ((isDRMPCControlLaw_iff).mp hκ).2 d hd
  have hmeas_sq : AEStronglyMeasurable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ :=
    ((continuous_norm.pow 2).measurable.comp
      (measurable_closedLoopTraj A B G hκ_d x k)).aestronglyMeasurable
  have hpt_le (w : ℕ → DistSpace q) :
      ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
        c₁⁻¹ * stageCost Q R (closedLoopTraj A B G κ d k x w)
          (κ d (closedLoopTraj A B G κ d k x w)) := by
    have hu_nn := quadForm_nonneg (posSemidefCost_iff.mp hcost).2.1
      (κ d (closedLoopTraj A B G κ d k x w))
    have h1 : c₁ * ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ≤
        stageCost Q R (closedLoopTraj A B G κ d k x w) (κ d (closedLoopTraj A B G κ d k x w)) := by
      rw [stageCost_def]; linarith [hc₁_le (closedLoopTraj A B G κ d k x w)]
    calc ‖closedLoopTraj A B G κ d k x w‖ ^ 2
        = c₁⁻¹ * (c₁ * ‖closedLoopTraj A B G κ d k x w‖ ^ 2) := by field_simp
      _ ≤ c₁⁻¹ * stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁_pos.le)
  have hint_sq : Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2) μ := by
    refine (hint_stage.const_mul c₁⁻¹).mono' hmeas_sq (ae_of_all μ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_le w
  have hint_le :
      ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ ≤
        c₁⁻¹ * ∫ w, stageCost Q R (closedLoopTraj A B G κ d k x w)
          (κ d (closedLoopTraj A B G κ d k x w)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hint_sq (hint_stage.const_mul c₁⁻¹) hpt_le
  have hfin : c₁⁻¹ * (lam ^ k * c₀ * ‖x‖ ^ 2 + γ₀ * worstCaseStageTrace G P d) =
      lam ^ k * (c₀ / c₁) * ‖x‖ ^ 2 + (γ₀ / c₁) * worstCaseStageTrace G P d := by
    ring
  exact ⟨hint_sq,
    hint_le.trans ((mul_le_mul_of_nonneg_left hstage_le (inv_nonneg.mpr hc₁_pos.le)).trans_eq
      hfin)⟩

/-- Expected-norm ISS corollary (`paper.tex:464`): by Jensen's inequality applied to
`corollary_mss`, $\mathbb{E}_{\mathbb{P}}[|\phi_d(k; x, \mathbf{w}_\infty)|] \le
\lambda^k c |x| + \gamma \sqrt{\delta_d}$. -/
theorem corollary_mss_norm {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    (htrack : PosDefStageCost A B G Q Z Xf W N)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ c > 0, ∃ γ > 0,
      ∀ k : ℕ, ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖) μ ∧
          ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ∂μ ≤
            lam ^ k * c * ‖x‖ + γ * Real.sqrt (worstCaseStageTrace G P d) := by
  obtain ⟨lam₀, hlam₀, c₀, hc₀, γ₀, hγ₀, hmss⟩ :=
    corollary_mss hN hreg hcost hterm htrack hκ
  have hlam_mem : Real.sqrt lam₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hlam₀.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hlam₀.2)⟩
  refine ⟨Real.sqrt lam₀, hlam_mem, Real.sqrt c₀, Real.sqrt_pos.mpr hc₀,
    Real.sqrt γ₀, Real.sqrt_pos.mpr hγ₀, fun k x hx d hd μ hμ ↦ ?_⟩
  obtain ⟨hint_sq, hsq_le⟩ := hmss k x hx d hd μ hμ
  have : IsProbabilityMeasure μ := ((mem_infiniteAmbiguitySet_iff).mp hμ).1
  have hκ_d := ((isDRMPCControlLaw_iff).mp hκ).2 d hd
  have hmeas_norm : AEStronglyMeasurable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖) μ :=
    (continuous_norm.measurable.comp
      (measurable_closedLoopTraj A B G hκ_d x k)).aestronglyMeasurable
  have hlp_norm : MemLp (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hmeas_norm).mpr hint_sq
  have hint_norm : Integrable (fun w ↦ ‖closedLoopTraj A B G κ d k x w‖) μ :=
    hlp_norm.integrable one_le_two
  let E := ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ∂μ
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ norm_nonneg _
  have hjensen : E ^ 2 ≤ ∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ := by
    have hnn : 0 ≤ ∫ w, (‖closedLoopTraj A B G κ d k x w‖ ^ 2 -
        (2 * E) * ‖closedLoopTraj A B G κ d k x w‖ + E ^ 2) ∂μ :=
      integral_nonneg fun w ↦ by
        have : ‖closedLoopTraj A B G κ d k x w‖ ^ 2 -
            (2 * E) * ‖closedLoopTraj A B G κ d k x w‖ + E ^ 2 =
            (‖closedLoopTraj A B G κ d k x w‖ - E) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
    rw [integral_add (f := fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2 -
          (2 * E) * ‖closedLoopTraj A B G κ d k x w‖) (g := fun _ ↦ E ^ 2)
        (hint_sq.sub (hint_norm.const_mul (2 * E))) (integrable_const _),
      integral_sub (f := fun w ↦ ‖closedLoopTraj A B G κ d k x w‖ ^ 2)
        (g := fun w ↦ (2 * E) * ‖closedLoopTraj A B G κ d k x w‖)
        hint_sq (hint_norm.const_mul (2 * E)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
    change 0 ≤ (∫ w, ‖closedLoopTraj A B G κ d k x w‖ ^ 2 ∂μ) - (2 * E) * E + E ^ 2 at hnn
    linarith
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hP := (posSemidefCost_iff.mp hcost).2.2
  have hδ_nn : 0 ≤ worstCaseStageTrace G P d :=
    worstCaseStageTrace_nonneg G hP hd_mem.1 hd_mem.2.1
  have h1 : E ≤ Real.sqrt (lam₀ ^ k * c₀ * ‖x‖ ^ 2 + γ₀ * worstCaseStageTrace G P d) := by
    rw [← Real.sqrt_sq hE_nn]
    exact Real.sqrt_le_sqrt (hjensen.trans hsq_le)
  have h2 : Real.sqrt (lam₀ ^ k * c₀ * ‖x‖ ^ 2 + γ₀ * worstCaseStageTrace G P d) ≤
      Real.sqrt (lam₀ ^ k * c₀ * ‖x‖ ^ 2) + Real.sqrt (γ₀ * worstCaseStageTrace G P d) :=
    sqrt_add_le_sqrt_add
      (mul_nonneg (mul_nonneg (pow_nonneg hlam₀.1.le k) hc₀.le) (sq_nonneg _))
      (mul_nonneg hγ₀.le hδ_nn)
  have h3 : Real.sqrt (lam₀ ^ k * c₀ * ‖x‖ ^ 2) = Real.sqrt lam₀ ^ k * Real.sqrt c₀ * ‖x‖ := by
    rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hlam₀.1.le k) hc₀.le),
      Real.sqrt_mul (pow_nonneg hlam₀.1.le k), sqrt_pow_eq hlam₀.1.le k,
      Real.sqrt_sq (norm_nonneg x)]
  have h4 : Real.sqrt (γ₀ * worstCaseStageTrace G P d) =
      Real.sqrt γ₀ * Real.sqrt (worstCaseStageTrace G P d) :=
    Real.sqrt_mul hγ₀.le _
  exact ⟨hint_norm, h1.trans (h2.trans_eq (by rw [h3, h4]))⟩

end StagewisePerformance

end Papers.arxiv_2309_12758
