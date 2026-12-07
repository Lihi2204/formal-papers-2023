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

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2309_12758.PolicyExistence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Long-Term Performance and Shifted Candidate Policy for DRMPC

Formalization of Section 3.2 (`Theorem 3.1`) and Section 4.1 (`Lemma 4.1` and `Remark 4.1`) of
Robert D. McAllister and Peyman Mohajerin Esfahani, *Distributionally Robust Model Predictive
Control: Closed-loop Guarantees and Scalable Algorithms*, `arXiv:2309.12758v2` (`paper.tex`,
`405-439` and `520-656`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».shiftedCandM`, `shiftedCandV`, `shiftedCandPolicy`, `shiftDist`,
  `remark_independent_worstCaseCov`: shifted candidate policy, shifted disturbance, and
  independence of the candidate worst-case covariance `\eqref{eq:Sigma_plus}` from $w(0)$
  (`Remark 4.1`).
- `Papers.«arxiv-2309.12758».feasibleSet_isRPI`, `Papers.«arxiv-2309.12758».lemma_costdec`:
  robust positive invariance of $\mathcal{X}$ and distributionally robust expected cost
  decrease (`Lemma 4.1`).
- `Papers.«arxiv-2309.12758».theorem_performance`: distributionally robust long-term average
  performance bound (`Theorem 3.1`).

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 4.1 (`526-637`): `shiftedCandPolicy`, `lemma_costdec`,
  `remark_independent_worstCaseCov`.
- Section 3 (`430-436`) & Section 4.1 (`641-655`): `theorem_performance`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder

/-! ### 1. Shifted Candidate Policy and Remark 4.1 -/

section ShiftedCandidate

/-- Feedback gain matrix $\tilde{\mathbf{M}}^+$ of the shifted warm-start candidate policy
(`paper.tex:549-584`). -/
def shiftedCandM {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (θ : PolicyParam N m q) : Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
  Matrix.of fun (k, r) (j, c) ↦
    if hk : (k : ℕ) + 1 < N then
      if hj : (j : ℕ) + 1 < N then θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨(j : ℕ) + 1, hj⟩, c) else 0
    else if hj : (j : ℕ) + 1 < N then
      ∑ s : Fin n, Kf r s *
        (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨(j : ℕ) + 1, hj⟩, c)
    else 0

theorem shiftedCandM_def {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (θ : PolicyParam N m q) :
    shiftedCandM A B G Kf θ = Matrix.of fun (k, r) (j, c) ↦
      if hk : (k : ℕ) + 1 < N then
        if hj : (j : ℕ) + 1 < N then θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨(j : ℕ) + 1, hj⟩, c) else 0
      else if hj : (j : ℕ) + 1 < N then
        ∑ s : Fin n, Kf r s *
          (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨(j : ℕ) + 1, hj⟩, c)
      else 0 := by rfl

@[simp, grind =]
theorem shiftedCandM_apply {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (θ : PolicyParam N m q)
    (k : Fin N) (r : Fin m) (j : Fin N) (c : Fin q) :
    shiftedCandM A B G Kf θ (k, r) (j, c) =
      if hk : (k : ℕ) + 1 < N then
        if hj : (j : ℕ) + 1 < N then θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨(j : ℕ) + 1, hj⟩, c) else 0
      else if hj : (j : ℕ) + 1 < N then
        ∑ s : Fin n, Kf r s *
          (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨(j : ℕ) + 1, hj⟩, c)
      else 0 := by rfl

/-- Nominal input sequence $\tilde{\mathbf{v}}^+(w_0)$ of the shifted warm-start candidate
policy (`paper.tex:563-582`). -/
noncomputable def shiftedCandV {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) : StackedInput N m :=
  WithLp.toLp 2 fun (k, r) ↦
    have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    if hk : (k : ℕ) + 1 < N then
      θ.2.ofLp (⟨(k : ℕ) + 1, hk⟩, r) +
        ∑ c : Fin q, θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨0, h0⟩, c) * w0.ofLp c
    else
      (Kf.toEuclideanLin (WithLp.toLp 2 fun s : Fin n ↦
        (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp) (Fin.last N, s))).ofLp r +
        ∑ c : Fin q, (∑ s : Fin n, Kf r s *
          (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨0, h0⟩, c)) * w0.ofLp c

theorem shiftedCandV_def {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) :
    shiftedCandV A B G Kf x θ w0 = WithLp.toLp 2 fun (k, r) ↦
      have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      if hk : (k : ℕ) + 1 < N then
        θ.2.ofLp (⟨(k : ℕ) + 1, hk⟩, r) +
          ∑ c : Fin q, θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨0, h0⟩, c) * w0.ofLp c
      else
        (Kf.toEuclideanLin (WithLp.toLp 2 fun s : Fin n ↦
          (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp) (Fin.last N, s))).ofLp r +
          ∑ c : Fin q, (∑ s : Fin n, Kf r s *
            (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨0, h0⟩, c)) *
            w0.ofLp c := by rfl

@[simp, grind =]
theorem shiftedCandV_apply {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) (k : Fin N) (r : Fin m) :
    (shiftedCandV A B G Kf x θ w0).ofLp (k, r) =
      have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
      if hk : (k : ℕ) + 1 < N then
        θ.2.ofLp (⟨(k : ℕ) + 1, hk⟩, r) +
          ∑ c : Fin q, θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨0, h0⟩, c) * w0.ofLp c
      else
        (Kf.toEuclideanLin (WithLp.toLp 2 fun s : Fin n ↦
          (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp) (Fin.last N, s))).ofLp r +
          ∑ c : Fin q, (∑ s : Fin n, Kf r s *
            (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨0, h0⟩, c)) *
            w0.ofLp c := by rfl

/-- Shifted warm-start candidate policy $\tilde{\theta}^+(w_0) =
(\tilde{\mathbf{M}}^+, \tilde{\mathbf{v}}^+(w_0))$ (`\eqref{eq:candidate}`,
`paper.tex:537-585`). -/
noncomputable def shiftedCandPolicy {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) : PolicyParam N m q :=
  (shiftedCandM A B G Kf θ, shiftedCandV A B G Kf x θ w0)

theorem shiftedCandPolicy_def {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) :
    shiftedCandPolicy A B G Kf x θ w0 =
      (shiftedCandM A B G Kf θ, shiftedCandV A B G Kf x θ w0) := by rfl

@[simp, grind =]
theorem shiftedCandPolicy_fst {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) : (shiftedCandPolicy A B G Kf x θ w0).1 = shiftedCandM A B G Kf θ := by rfl

@[simp, grind =]
theorem shiftedCandPolicy_snd {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    (w0 : DistSpace q) :
    (shiftedCandPolicy A B G Kf x θ w0).2 = shiftedCandV A B G Kf x θ w0 := by rfl

/-- Shifted $N$-step disturbance trajectory $\mathbf{w}^+ = (w(1), \dots, w(N))$ built from
$\mathbf{w} = (w(0), \dots, w(N-1))$ and $w(N)$ (`paper.tex:589`). -/
def shiftDist {q N : ℕ} (w : Fin N → DistSpace q) (wN : DistSpace q) : Fin N → DistSpace q :=
  fun j : Fin N ↦ if hj : (j : ℕ) + 1 < N then w ⟨(j : ℕ) + 1, hj⟩ else wN

theorem shiftDist_def {q N : ℕ} (w : Fin N → DistSpace q) (wN : DistSpace q) :
    shiftDist w wN =
      fun j : Fin N ↦ if hj : (j : ℕ) + 1 < N then w ⟨(j : ℕ) + 1, hj⟩ else wN := by rfl

@[simp, grind =]
theorem shiftDist_apply {q N : ℕ} (w : Fin N → DistSpace q) (wN : DistSpace q) (j : Fin N) :
    shiftDist w wN j = if hj : (j : ℕ) + 1 < N then w ⟨(j : ℕ) + 1, hj⟩ else wN := by rfl

private def unshiftDist {q N : ℕ} (w0 : DistSpace q) (wPlus : Fin N → DistSpace q) :
    Fin N → DistSpace q :=
  fun j : Fin N ↦ if hj : (j : ℕ) = 0 then w0 else wPlus ⟨(j : ℕ) - 1, by omega⟩

private lemma unshiftDist_zero {q N : ℕ} (hN : 1 ≤ N) (w0 : DistSpace q)
    (wPlus : Fin N → DistSpace q) : unshiftDist w0 wPlus ⟨0, hN⟩ = w0 := by
  simp [unshiftDist]

private lemma shiftDist_unshiftDist {q N : ℕ} (hN : 1 ≤ N) (w0 : DistSpace q)
    (wPlus : Fin N → DistSpace q) :
    shiftDist (unshiftDist w0 wPlus) (wPlus ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) = wPlus := by
  ext j c; rw [shiftDist_apply]; split_ifs with hj
  · simp only [unshiftDist, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]; rfl
  · have hj_eq : (j : ℕ) = N - 1 := by omega
    rw [show (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = j from Fin.ext hj_eq.symm]

/-- Causality preservation: if $\theta \in \Theta$, then $\tilde{\theta}^+(w_0) \in \Theta$. -/
theorem shiftedCandPolicy_mem_causalPolicySpace {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Kf : Matrix (Fin m) (Fin n) ℝ}
    {x : StateSpace n} {θ : PolicyParam N m q} (hθ : θ ∈ causalPolicySpace N m q)
    (w0 : DistSpace q) : shiftedCandPolicy A B G Kf x θ w0 ∈ causalPolicySpace N m q := by
  rw [mem_causalPolicySpace_iff] at hθ ⊢; intro i j hij r c
  rw [shiftedCandPolicy_fst, shiftedCandM_apply]; split_ifs with hi hj hj'
  · exact hθ _ _ (Fin.mk_le_mk.mpr (by omega)) r c
  · rfl
  · exfalso; have hle : (i : ℕ) ≤ j := hij; omega
  · rfl

private lemma policyInput_zero_of_mem_causalPolicySpace {m q N : ℕ} (hN : 1 ≤ N)
    {θ : PolicyParam N m q} (hθ : θ ∈ causalPolicySpace N m q) (w : Fin N → DistSpace q) :
    policyInput θ w ⟨0, hN⟩ = firstInput θ := by
  rw [firstInput_of_pos hN]; rw [mem_causalPolicySpace_iff] at hθ; ext r
  have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (⟨0, hN⟩, r))
    (stackSeq_policyInput θ w)
  rw [stackSeq_apply] at hsp
  simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct,
    Fintype.sum_prod_type, Matrix.row_apply] at hsp
  have h0 : ∑ j : Fin N, ∑ c : Fin q, θ.1 (⟨0, hN⟩, r) (j, c) * (w j).ofLp c = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ by
      rw [hθ ⟨0, hN⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _)) r c, zero_mul]
  simpa [unstackSeq_apply, h0] using hsp

/-- Shifted candidate policy reproduces the tail of the open-loop input sequence for
$k < N - 1$ and applies the terminal controller $K_f x(N)$ at $k = N - 1$
(`paper.tex:540-544, 568-570`). -/
theorem policyInput_shiftedCandPolicy {n m q N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (x : StateSpace n) (θ : PolicyParam N m q) (w : Fin N → DistSpace q) (wN : DistSpace q) :
    (∀ (k : Fin N) (hk : (k : ℕ) + 1 < N),
      policyInput (shiftedCandPolicy A B G Kf x θ (w ⟨0, hN⟩)) (shiftDist w wN) k =
        policyInput θ w ⟨(k : ℕ) + 1, hk⟩) ∧
    (∀ (k : Fin N), (k : ℕ) + 1 = N →
      policyInput (shiftedCandPolicy A B G Kf x θ (w ⟨0, hN⟩)) (shiftDist w wN) k =
        Kf.toEuclideanLin (openLoopState A B G x (policyInput θ w) w (Fin.last N))) := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hdot (f : Fin (N' + 1) → Fin q → ℝ) :
      (∑ j : Fin (N' + 1), ∑ c : Fin q,
        (if hj : (j : ℕ) + 1 < N' + 1 then f ⟨(j : ℕ) + 1, hj⟩ c else 0) *
          (shiftDist w wN j).ofLp c) =
        ∑ j : Fin N', ∑ c : Fin q, f j.succ c * (w j.succ).ofLp c := by
    rw [Fin.sum_univ_castSucc, show ∑ c : Fin q,
        (if hj : ((Fin.last N' : Fin (N' + 1)) : ℕ) + 1 < N' + 1 then
          f ⟨((Fin.last N' : Fin (N' + 1)) : ℕ) + 1, hj⟩ c else 0) *
          (shiftDist w wN (Fin.last N')).ofLp c = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hj : ((j.castSucc : Fin (N' + 1)) : ℕ) + 1 < N' + 1 := by simp [Fin.val_castSucc]
    simp only [hj, ↓reduceDIte, shiftDist_apply]; rfl
  have h0_eq : (⟨0, hN⟩ : Fin (N' + 1)) = 0 := rfl
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · ext r; rw [h0_eq]
    have h1 := congrArg (fun v : StackedInput (N' + 1) m ↦ v.ofLp (k, r))
      (stackSeq_policyInput (shiftedCandPolicy A B G Kf x θ (w 0)) (shiftDist w wN))
    have h2 := congrArg (fun v : StackedInput (N' + 1) m ↦ v.ofLp (⟨(k : ℕ) + 1, hk⟩, r))
      (stackSeq_policyInput θ w)
    rw [stackSeq_apply] at h1 h2; rw [h1, h2]
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct,
      Fintype.sum_prod_type, Matrix.row_apply, shiftedCandPolicy_fst, shiftedCandPolicy_snd,
      shiftedCandM_apply, shiftedCandV_apply, hk, ↓reduceDIte, stackSeq_apply]
    rw [hdot (fun j c ↦ θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (j, c)), Fin.sum_univ_succ,
      show (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (⟨(k : ℕ) + 1, hk⟩ : Fin (N' + 1)).isLt⟩ :
        Fin (N' + 1)) = 0 from rfl]; ring
  · ext r; rw [h0_eq]; have hnot : ¬ ((k : ℕ) + 1 < N' + 1) := by omega
    have h1 := congrArg (fun v : StackedInput (N' + 1) m ↦ v.ofLp (k, r))
      (stackSeq_policyInput (shiftedCandPolicy A B G Kf x θ (w 0)) (shiftDist w wN))
    rw [stackSeq_apply] at h1; rw [h1]
    have hopen : (Kf.toEuclideanLin (openLoopState A B G x (policyInput θ w) w
        (Fin.last (N' + 1)))).ofLp r =
        ∑ s : Fin n, Kf r s * (stackedA A (N' + 1) *ᵥ x.ofLp +
          stackedB A B (N' + 1) *ᵥ θ.2.ofLp +
          (stackedB A B (N' + 1) * θ.1 + stackedG A G (N' + 1)) *ᵥ
            (stackSeq w).ofLp) (Fin.last (N' + 1), s) := by
      rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
      simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [openLoopState_eq_stacked]
    rw [hopen]
    simp only [PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct,
      Fintype.sum_prod_type, Matrix.row_apply, shiftedCandPolicy_fst, shiftedCandPolicy_snd,
      shiftedCandM_apply, shiftedCandV_apply, hnot, ↓reduceDIte, stackSeq_apply]
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hdot (fun j c ↦ ∑ s : Fin n, Kf r s *
      (stackedB A B (N' + 1) * θ.1 + stackedG A G (N' + 1)) (Fin.last (N' + 1), s) (j, c))]
    have hmul_w : ∑ s : Fin n, Kf r s *
        ((stackedB A B (N' + 1) * θ.1 + stackedG A G (N' + 1)) *ᵥ (stackSeq w).ofLp)
          (Fin.last (N' + 1), s) =
        ∑ j : Fin (N' + 1), ∑ c : Fin q,
          (∑ s : Fin n, Kf r s * (stackedB A B (N' + 1) * θ.1 + stackedG A G (N' + 1))
            (Fin.last (N' + 1), s) (j, c)) * (w j).ofLp c := by
      simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row_apply,
        stackSeq_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmul_w, Fin.sum_univ_succ,
      show (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin (N' + 1)) = 0 from rfl]; ring

private lemma toEuclideanLin_mul_apply {n m p : ℕ} (M₁ : Matrix (Fin n) (Fin m) ℝ)
    (M₂ : Matrix (Fin m) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (M₁ * M₂).toEuclideanLin v = M₁.toEuclideanLin (M₂.toEuclideanLin v) := by
  ext r; simp only [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma openLoopState_shiftedCandPolicy_aux {n m q N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (x : StateSpace n) {θ : PolicyParam N m q} (hθ : θ ∈ causalPolicySpace N m q)
    (w : Fin N → DistSpace q) (wN : DistSpace q) (k : Fin (N + 1)) :
    let x1 := A.toEuclideanLin x + B.toEuclideanLin (firstInput θ) + G.toEuclideanLin (w ⟨0, hN⟩)
    let cand := shiftedCandPolicy A B G Kf x θ (w ⟨0, hN⟩)
    openLoopState A B G x1 (policyInput cand (shiftDist w wN)) (shiftDist w wN) k =
      if hk : (k : ℕ) < N then
        openLoopState A B G x (policyInput θ w) w ⟨(k : ℕ) + 1, by omega⟩
      else
        (A + B * Kf).toEuclideanLin
          (openLoopState A B G x (policyInput θ w) w (Fin.last N)) + G.toEuclideanLin wN := by
  intro x1 cand
  induction k using Fin.induction with
  | zero =>
    have hk0 : ((0 : Fin (N + 1)) : ℕ) < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    rw [dite_eq_left hk0, openLoopState_zero,
      show (⟨((0 : Fin (N + 1)) : ℕ) + 1, by omega⟩ : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).succ
        from by ext; simp,
      openLoopState_castSucc_succ, show (⟨0, hN⟩ : Fin N).castSucc = 0 from by ext; simp,
      openLoopState_zero, policyInput_zero_of_mem_causalPolicySpace hN hθ]
  | succ k ih =>
    have hkc : (k.castSucc : ℕ) < N := k.isLt
    rw [dite_eq_left hkc] at ih; rw [openLoopState_castSucc_succ, ih]
    have hu := policyInput_shiftedCandPolicy hN A B G Kf x θ w wN
    by_cases hk1 : (k : ℕ) + 1 < N
    · have hks : (k.succ : ℕ) < N := by simpa using hk1
      rw [dite_eq_left hks,
        show (⟨(k.succ : ℕ) + 1, by omega⟩ : Fin (N + 1)) =
          (⟨(k : ℕ) + 1, hk1⟩ : Fin N).succ from by ext; simp,
        openLoopState_castSucc_succ, hu.1 k hk1,
        show (⟨(k : ℕ) + 1, hk1⟩ : Fin N).castSucc = ⟨(k.castSucc : ℕ) + 1, by omega⟩
          from by ext; simp]
      simp only [shiftDist_apply, hk1, ↓reduceDIte]
    · have hks : ¬ ((k.succ : ℕ) < N) := by simp; omega
      have hlast_eq : (k : ℕ) + 1 = N := by omega
      rw [dite_eq_right hks, hu.2 k hlast_eq,
        show (⟨(k.castSucc : ℕ) + 1, by omega⟩ : Fin (N + 1)) = Fin.last N
          from by ext; simp [hlast_eq]]
      simp only [shiftDist_apply, hk1, ↓reduceDIte]
      rw [map_add, ← toEuclideanLin_mul_apply]; simp only [LinearMap.add_apply]

/-- Shifted state trajectory identity: for $k < N$, the shifted candidate state matches
$x(k + 1)$, and at step $N$ it equals $(A + B K_f) x(N) + G w_N$ (`paper.tex:545, 587`). -/
theorem openLoopState_shiftedCandPolicy {n m q N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ)
    (x : StateSpace n) {θ : PolicyParam N m q} (hθ : θ ∈ causalPolicySpace N m q)
    (w : Fin N → DistSpace q) (wN : DistSpace q) :
    let x1 := A.toEuclideanLin x + B.toEuclideanLin (firstInput θ) + G.toEuclideanLin (w ⟨0, hN⟩)
    let cand := shiftedCandPolicy A B G Kf x θ (w ⟨0, hN⟩)
    (∀ (k : Fin (N + 1)) (hk : (k : ℕ) < N),
      openLoopState A B G x1 (policyInput cand (shiftDist w wN)) (shiftDist w wN) k =
        openLoopState A B G x (policyInput θ w) w ⟨(k : ℕ) + 1, by omega⟩) ∧
    openLoopState A B G x1 (policyInput cand (shiftDist w wN)) (shiftDist w wN) (Fin.last N) =
      (A + B * Kf).toEuclideanLin (openLoopState A B G x (policyInput θ w) w (Fin.last N)) +
        G.toEuclideanLin wN :=
  ⟨fun k hk ↦ by simpa [hk] using openLoopState_shiftedCandPolicy_aux hN A B G Kf x hθ w wN k,
   by simpa [show ¬ ((Fin.last N : ℕ) < N) by simp] using
     openLoopState_shiftedCandPolicy_aux hN A B G Kf x hθ w wN (Fin.last N)⟩

/-- Robust feasibility of the shifted candidate policy $\tilde{\theta}^+(w_0) \in \Pi(x^+)$
for any $w_0 \in \mathbb{W}$ under the terminal gain hypotheses (`paper.tex:587`). -/
theorem shiftedCandPolicy_mem_feasiblePolicies {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} {W : Set (DistSpace q)} (Kf : Matrix (Fin m) (Fin n) ℝ)
    (hZ_kf : ∀ y ∈ Xf, (y, Kf.toEuclideanLin y) ∈ Z)
    (hXf_kf : ∀ y ∈ Xf, ∀ w ∈ W, (A + B * Kf).toEuclideanLin y + G.toEuclideanLin w ∈ Xf)
    {x : StateSpace n} {θ : PolicyParam N m q}
    (hθ : θ ∈ feasiblePolicies A B G Z Xf W N x) {w0 : DistSpace q} (hw0 : w0 ∈ W) :
    shiftedCandPolicy A B G Kf x θ w0 ∈
      feasiblePolicies A B G Z Xf W N
        (A.toEuclideanLin x + B.toEuclideanLin (firstInput θ) + G.toEuclideanLin w0) := by
  rcases mem_feasiblePolicies_iff.mp hθ with ⟨hθc, hfor⟩; rw [mem_feasiblePolicies_iff]
  refine ⟨shiftedCandPolicy_mem_causalPolicySpace hθc w0, fun wPlus hwPlus ↦ ?_⟩
  let w := unshiftDist w0 wPlus; let wN := wPlus ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hwW : ∀ k, w k ∈ W := fun k ↦ by dsimp [w, unshiftDist]; split_ifs; exacts [hw0, hwPlus _]
  have hw0_eq : w ⟨0, hN⟩ = w0 := unshiftDist_zero hN w0 wPlus
  have hshift_eq : shiftDist w wN = wPlus := shiftDist_unshiftDist hN w0 wPlus
  have hfeas := hfor w hwW
  have hstate := openLoopState_shiftedCandPolicy hN A B G Kf x hθc w wN
  have hinput := policyInput_shiftedCandPolicy hN A B G Kf x θ w wN
  rw [hw0_eq, hshift_eq] at hstate hinput
  refine ⟨fun k ↦ ?_, hstate.2 ▸ hXf_kf _ hfeas.2 wN (hwPlus _)⟩
  have hkc : (k.castSucc : ℕ) < N := k.isLt
  by_cases hk : (k : ℕ) + 1 < N
  · rw [hstate.1 k.castSucc hkc, hinput.1 k hk,
      show (⟨(k.castSucc : ℕ) + 1, by omega⟩ : Fin (N + 1)) =
        (⟨(k : ℕ) + 1, hk⟩ : Fin N).castSucc from by ext; simp]
    exact hfeas.1 ⟨(k : ℕ) + 1, hk⟩
  · rw [hstate.1 k.castSucc hkc, hinput.2 k (by omega),
      show (⟨(k.castSucc : ℕ) + 1, by omega⟩ : Fin (N + 1)) = Fin.last N
        from by ext; simp; omega]
    exact hZ_kf _ hfeas.2

/-- Exact deterministic cost difference `\eqref{eq:J_diff}` (`paper.tex:590-591`) between the
shifted candidate trajectory and the original policy trajectory. -/
theorem paramHorizonCost_shiftedCandPolicy_sub {n m q N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) {θ : PolicyParam N m q}
    (hθ : θ ∈ causalPolicySpace N m q) (w : Fin N → DistSpace q) (wN : DistSpace q) :
    let x1 := A.toEuclideanLin x + B.toEuclideanLin (firstInput θ) + G.toEuclideanLin (w ⟨0, hN⟩)
    let cand := shiftedCandPolicy A B G Kf x θ (w ⟨0, hN⟩)
    paramHorizonCost A B G Q R P x1 cand (shiftDist w wN) -
        paramHorizonCost A B G Q R P x θ w =
      -stageCost Q R x (firstInput θ) +
        terminalCost P ((A + B * Kf).toEuclideanLin
          (openLoopState A B G x (policyInput θ w) w (Fin.last N)) + G.toEuclideanLin wN) -
        terminalCost P (openLoopState A B G x (policyInput θ w) w (Fin.last N)) +
        stageCost Q R (openLoopState A B G x (policyInput θ w) w (Fin.last N))
          (Kf.toEuclideanLin (openLoopState A B G x (policyInput θ w) w (Fin.last N))) := by
  intro x1 cand
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hstate := openLoopState_shiftedCandPolicy hN A B G Kf x hθ w wN
  have hinput := policyInput_shiftedCandPolicy hN A B G Kf x θ w wN
  simp only [paramHorizonCost_def, detHorizonCost_def]
  rw [Fin.sum_univ_castSucc (n := N'), Fin.sum_univ_succ (n := N')]
  have hsum_eq :
      ∑ k : Fin N', stageCost Q R
          (openLoopState A B G x1 (policyInput cand (shiftDist w wN)) (shiftDist w wN)
            k.castSucc.castSucc) (policyInput cand (shiftDist w wN) k.castSucc) =
        ∑ k : Fin N', stageCost Q R
          (openLoopState A B G x (policyInput θ w) w k.succ.castSucc)
          (policyInput θ w k.succ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : (k.castSucc : ℕ) + 1 < N' + 1 := by simp [Fin.val_castSucc]
    have hkc : (k.castSucc.castSucc : ℕ) < N' + 1 := k.castSucc.isLt
    rw [hstate.1 k.castSucc.castSucc hkc, hinput.1 k.castSucc hk1,
      show (⟨(k.castSucc.castSucc : ℕ) + 1, by omega⟩ : Fin (N' + 2)) = k.succ.castSucc
        from by ext; simp,
      show (⟨(k.castSucc : ℕ) + 1, hk1⟩ : Fin (N' + 1)) = k.succ from by ext; simp]
  have hkc_last : ((Fin.last N' : Fin (N' + 1)).castSucc : ℕ) < N' + 1 := (Fin.last N').isLt
  rw [hsum_eq, hstate.1 _ hkc_last,
    show (⟨((Fin.last N' : Fin (N' + 1)).castSucc : ℕ) + 1, by omega⟩ : Fin (N' + 2)) =
      Fin.last (N' + 1) from by ext; simp,
    hinput.2 (Fin.last N') (by simp), hstate.2,
    show (0 : Fin (N' + 1)).castSucc = 0 from rfl,
    show (0 : Fin (N' + 1)) = ⟨0, hN⟩ from rfl,
    openLoopState_zero, policyInput_zero_of_mem_causalPolicySpace hN hθ w]; ring

/-- **Remark 4.1 (`\label{rem:independent}`, `\eqref{eq:Sigma_plus}`, `paper.tex:594-597,
635-637`)**: for the shifted candidate policy $\tilde{\theta}^+(w_0)$, the quadratic matrix
$H_u \tilde{\mathbf{M}}^+ + H_w$ is independent of $w_0$ and $x'$, so a single worst-case
covariance $\mathbf{\Sigma}^+ \in \mathbb{B}_d^N$ simultaneously maximizes
$L(x', \tilde{\theta}^+(w_0), \mathbf{\Sigma})$ for all $x' \in \mathbb{R}^n$ and all
$w_0 \in \mathbb{R}^q$. -/
theorem remark_independent_worstCaseCov {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Kf : Matrix (Fin m) (Fin n) ℝ) (x : StateSpace n) (θ : PolicyParam N m q)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    ∃ bfS_plus ∈ horizonGelbrichSet N d,
      ∀ (x' : StateSpace n) (w0 : DistSpace q),
        IsMaxOn (expectedCostL A B G Q R P x' (shiftedCandPolicy A B G Kf x θ w0))
          (horizonGelbrichSet N d) bfS_plus ∧
        expectedCostL A B G Q R P x' (shiftedCandPolicy A B G Kf x θ w0) bfS_plus =
          worstCaseCost A B G Q R P d x' (shiftedCandPolicy A B G Kf x θ w0) := by
  let M_const : Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ :=
    costMatrixHu A B Q R P N * shiftedCandM A B G Kf θ + costMatrixHw (m := m) A G Q P N
  let Q_const := M_constᵀ * M_const
  let obj : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → ℝ := fun bfS ↦ (Q_const * bfS).trace
  have hobj_cont : Continuous obj :=
    ({ toFun := obj, map_add' := fun _ _ ↦ by simp [obj, Matrix.mul_add, Matrix.trace_add],
       map_smul' := fun _ _ ↦ by simp [obj, Matrix.trace_smul] } :
      Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ →ₗ[ℝ] ℝ).continuous_of_finiteDimensional
  have hB_ne := nonempty_horizonGelbrichSet N hd1 hd2
  have hB_comp := isCompact_horizonGelbrichSet N hd2
  obtain ⟨bfS_plus, hbfS_mem, hbfS_max⟩ := hB_comp.exists_isMaxOn hB_ne hobj_cont.continuousOn
  refine ⟨bfS_plus, hbfS_mem, fun x' w0 ↦ ?_⟩
  have hmax : IsMaxOn (expectedCostL A B G Q R P x' (shiftedCandPolicy A B G Kf x θ w0))
      (horizonGelbrichSet N d) bfS_plus := fun bfS hbfS ↦ by
    change expectedCostL A B G Q R P x' _ bfS ≤ expectedCostL A B G Q R P x' _ bfS_plus
    rw [expectedCostL_def, expectedCostL_def]; simp only [shiftedCandPolicy_fst]
    exact add_le_add_right (hbfS_max hbfS) _
  refine ⟨hmax, ?_⟩; rw [worstCaseCost_def]
  exact le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨bfS, hbfS, rfl⟩; exact hmax hbfS⟩ ⟨bfS_plus, hbfS_mem, rfl⟩)
    (csSup_le (hB_ne.image _) fun _ ⟨bfS, hbfS, hEq⟩ ↦ hEq ▸ hmax hbfS)

end ShiftedCandidate

/-! ### 2. Lemma 4.1: Robust Positive Invariance and Expected Cost Decrease -/

section CostDecrease

private lemma trace_mul_nonneg_of_posSemidef {q : ℕ} {X Y : Matrix (Fin q) (Fin q) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  let SX := CFC.sqrt X
  let SY := CFC.sqrt Y
  have hSX_t : SXᵀ = SX := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
  have hSY_t : SYᵀ = SY := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
  have hX_sq : SX * SX = X := CFC.sqrt_mul_sqrt_self X (Matrix.nonneg_iff_posSemidef.mpr hX)
  have hY_sq : SY * SY = Y := CFC.sqrt_mul_sqrt_self Y (Matrix.nonneg_iff_posSemidef.mpr hY)
  have htr : (X * Y).trace = ((SX * SY)ᵀ * (SX * SY)).trace := by
    calc (X * Y).trace
        = ((SX * SX) * (SY * SY)).trace := by rw [hX_sq, hY_sq]
      _ = (SX * (SX * (SY * SY))).trace := by rw [Matrix.mul_assoc]
      _ = ((SX * (SY * SY)) * SX).trace := Matrix.trace_mul_comm SX _
      _ = ((SX * SY) * (SY * SX)).trace := by simp only [Matrix.mul_assoc]
      _ = ((SX * SY) * (SX * SY)ᵀ).trace := by simp only [transpose_mul, hSX_t, hSY_t]
      _ = ((SX * SY)ᵀ * (SX * SY)).trace := Matrix.trace_mul_comm (SX * SY) _
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma continuous_trace_mul {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    Continuous (fun S : Matrix (Fin q) (Fin q) ℝ ↦ (M * S).trace) :=
  ({ toFun := fun S ↦ (M * S).trace
     map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
     map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] } :
    Matrix (Fin q) (Fin q) ℝ →ₗ[ℝ] ℝ).continuous_of_finiteDimensional

/-- Nonnegativity of $\delta_d = \sup_{\Sigma \in \mathbb{B}_d} \mathrm{tr}(G' P G \Sigma)$
for $P \succeq 0$, $\varepsilon \ge 0$, and $\widehat{\Sigma} \succeq 0$. -/
theorem worstCaseStageTrace_nonneg {n q : ℕ} (G : Matrix (Fin n) (Fin q) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    0 ≤ worstCaseStageTrace G P d := by
  have hGPG : (Gᵀ * P * G).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.conjTranspose_mul_mul_same G
  have hbdd : BddAbove ((fun S ↦ (Gᵀ * P * G * S).trace) ''
      MeasureTheory.gelbrichCovBall d.2 d.1) :=
    ((MeasureTheory.isCompact_gelbrichCovBall hd2 d.1).image (continuous_trace_mul _)).bddAbove
  rw [worstCaseStageTrace_def]
  exact (trace_mul_nonneg_of_posSemidef hGPG hd2).trans
    (le_csSup hbdd ⟨d.2, MeasureTheory.self_mem_gelbrichCovBall hd2 hd1, rfl⟩)

/-- Attainment of the worst-case single-stage trace $\delta_d$ on the compact Gelbrich ball. -/
theorem exists_isMaxOn_worstCaseStageTrace {n q : ℕ} (G : Matrix (Fin n) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    ∃ S_star ∈ MeasureTheory.gelbrichCovBall d.2 d.1,
      IsMaxOn (fun S ↦ (Gᵀ * P * G * S).trace) (MeasureTheory.gelbrichCovBall d.2 d.1) S_star ∧
      (Gᵀ * P * G * S_star).trace = worstCaseStageTrace G P d := by
  have hcomp := MeasureTheory.isCompact_gelbrichCovBall hd2 d.1
  have hne : (MeasureTheory.gelbrichCovBall d.2 d.1).Nonempty :=
    ⟨d.2, MeasureTheory.self_mem_gelbrichCovBall hd2 hd1⟩
  obtain ⟨S_star, hS_mem, hS_max⟩ :=
    hcomp.exists_isMaxOn hne (continuous_trace_mul (Gᵀ * P * G)).continuousOn
  refine ⟨S_star, hS_mem, hS_max, ?_⟩; rw [worstCaseStageTrace_def]
  exact le_antisymm
    (le_csSup (hcomp.image (continuous_trace_mul _)).bddAbove ⟨S_star, hS_mem, rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hS_max hS)

/-- Single-stage trace upper bound $\mathrm{tr}(G' P G \Sigma) \le \delta_d$ for all
$\Sigma \in \mathbb{B}_d$. -/
theorem trace_mul_le_worstCaseStageTrace {n q : ℕ} (G : Matrix (Fin n) (Fin q) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef)
    {S : Matrix (Fin q) (Fin q) ℝ} (hS : S ∈ MeasureTheory.gelbrichCovBall d.2 d.1) :
    (Gᵀ * P * G * S).trace ≤ worstCaseStageTrace G P d := by
  obtain ⟨_, _, hmax, heq⟩ := exists_isMaxOn_worstCaseStageTrace G P hd1 hd2
  exact heq ▸ hmax hS

/-- Part 1 of Lemma 4.1 (`\label{lem:costdec}`, `paper.tex:527, 587`): under Assumption 3.1,
the feasible set $\mathcal{X}$ is robustly positively invariant for any pointwise optimal DRMPC
control law $\kappa_d$. -/
theorem feasibleSet_isRPI {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (_hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    IsRPI A B G Z Xf W N κ (feasibleSet A B G Z Xf W N) := by
  rcases (terminalCostConstraint_iff).mp hterm with ⟨_, _, Kf, _, hZ_kf, hXf_kf⟩
  rw [isRPI_iff]
  refine ⟨Set.Subset.rfl, fun x hx w hw d hd ↦ ?_⟩
  obtain ⟨θ, hθ_opt, hθ_u⟩ :=
    (mem_firstInputSet_iff).mp ((isPointwiseOptimalControl_iff).mp hκ d hd x hx)
  rw [closedLoopStep_apply, ← hθ_u, mem_feasibleSet_iff]
  exact ⟨shiftedCandPolicy A B G Kf x θ w,
    shiftedCandPolicy_mem_feasiblePolicies hN Kf hZ_kf hXf_kf
      ((mem_optimalPolicySet_iff).mp hθ_opt).1 hw⟩

private lemma toEuclideanLin_sub_apply {d₁ d₂ : ℕ} (M₁ M₂ : Matrix (Fin d₁) (Fin d₂) ℝ)
    (v : EuclideanSpace ℝ (Fin d₂)) :
    (M₁ - M₂).toEuclideanLin v = M₁.toEuclideanLin v - M₂.toEuclideanLin v := by
  ext r; simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, PiLp.sub_apply, Pi.sub_apply]

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Matrix.toLpLin_apply, dotProduct, mul_comm]

private lemma quadForm_mul_matrix {d₁ d₂ : ℕ} (L : Matrix (Fin d₁) (Fin d₂) ℝ)
    (M : Matrix (Fin d₁) (Fin d₁) ℝ) (x : EuclideanSpace ℝ (Fin d₂)) :
    ⟪L.toEuclideanLin x, M.toEuclideanLin (L.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Lᵀ * M * L).toEuclideanLin x⟫_ℝ := by
  have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint L
  simp only [conjTranspose_eq_transpose_of_trivial] at h1
  rw [← LinearMap.adjoint_inner_right L.toEuclideanLin, ← h1, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply]

theorem single_step_lyap_bound {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Kf : Matrix (Fin m) (Fin n) ℝ}
    (hP : P.PosSemidef)
    (hLyap : (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef)
    (y : StateSpace n) (w : DistSpace q) :
    terminalCost P ((A + B * Kf).toEuclideanLin y + G.toEuclideanLin w) -
        terminalCost P y + stageCost Q R y (Kf.toEuclideanLin y) ≤
      2 * ⟪(Gᵀ * P * (A + B * Kf)).toEuclideanLin y, w⟫_ℝ +
        ⟪w, (Gᵀ * P * G).toEuclideanLin w⟫_ℝ := by
  let Acl := A + B * Kf
  have hPsym : P.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
  have hGadj : G.toEuclideanLin.adjoint = Gᵀ.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint G).symm
  have hcross : ⟪Acl.toEuclideanLin y, P.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ =
      ⟪(Gᵀ * P * Acl).toEuclideanLin y, w⟫_ℝ := by
    rw [← hPsym (Acl.toEuclideanLin y) (G.toEuclideanLin w),
      ← LinearMap.adjoint_inner_left G.toEuclideanLin, hGadj, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, real_inner_comm]
  have hcross2 : ⟪G.toEuclideanLin w, P.toEuclideanLin (Acl.toEuclideanLin y)⟫_ℝ =
      ⟪(Gᵀ * P * Acl).toEuclideanLin y, w⟫_ℝ := by
    rw [← hPsym (G.toEuclideanLin w) (Acl.toEuclideanLin y), real_inner_comm, hcross]
  have hLnn : 0 ≤ ⟪y, (P - Q - Kfᵀ * R * Kf - Aclᵀ * P * Acl).toEuclideanLin y⟫_ℝ := by
    rw [dotProduct_mulVec_eq_inner]; exact hLyap.dotProduct_mulVec_nonneg y.ofLp
  have hexp : terminalCost P (Acl.toEuclideanLin y + G.toEuclideanLin w) =
      ⟪y, (Aclᵀ * P * Acl).toEuclideanLin y⟫_ℝ + 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin y, w⟫_ℝ +
        ⟪w, (Gᵀ * P * G).toEuclideanLin w⟫_ℝ := by
    rw [terminalCost_apply, P.toEuclideanLin.map_add, inner_add_left, inner_add_right,
      inner_add_right, quadForm_mul_matrix Acl P y, quadForm_mul_matrix G P w, hcross, hcross2]
    ring
  have hLyap_eq : ⟪y, (P - Q - Kfᵀ * R * Kf - Aclᵀ * P * Acl).toEuclideanLin y⟫_ℝ =
      terminalCost P y - stageCost Q R y (Kf.toEuclideanLin y) -
        ⟪y, (Aclᵀ * P * Acl).toEuclideanLin y⟫_ℝ := by
    simp only [toEuclideanLin_sub_apply, inner_sub_right, terminalCost_apply, stageCost_apply,
      quadForm_mul_matrix Kf R y]; ring
  linarith

private lemma measurable_indicator_of_lsc_isClosed {n : ℕ} {X : Set (StateSpace n)}
    (hX : IsClosed X) {f : StateSpace n → ℝ} (hf : LowerSemicontinuousOn f X) :
    Measurable (X.indicator f) := by
  refine measurable_of_Iic fun b ↦ ?_
  obtain ⟨v, hv_cl, hv_eq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic).mp hf b
  have hX_inter : MeasurableSet (X ∩ f ⁻¹' Set.Iic b) := hv_eq ▸ (hX.inter hv_cl).measurableSet
  by_cases hb : 0 ≤ b
  · rw [show X.indicator f ⁻¹' Set.Iic b = (X ∩ f ⁻¹' Set.Iic b) ∪ Xᶜ by
      ext x; by_cases hx : x ∈ X <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hb]]
    exact hX_inter.union hX.measurableSet.compl
  · rw [show X.indicator f ⁻¹' Set.Iic b = X ∩ f ⁻¹' Set.Iic b by
      ext x; by_cases hx : x ∈ X <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, hb]]
    exact hX_inter

private lemma measurable_closedLoopStep {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} (d : AmbiguityParam q)
    (hκ : Measurable (κ d)) :
    Measurable (fun p : StateSpace n × DistSpace q ↦ closedLoopStep A B G κ d p.1 p.2) := by
  simp_rw [closedLoopStep_def]
  exact ((A.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst).measurable.add
    (B.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (hκ.comp measurable_fst))).add
    (G.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd).measurable

theorem integral_quadForm_eq_trace_secondMoment {q : ℕ}
    (M : Matrix (Fin q) (Fin q) ℝ) {μ : Measure (DistSpace q)} (hlp : MemLp id 2 μ) :
    Integrable (fun w : DistSpace q ↦ ⟪w, M.toEuclideanLin w⟫_ℝ) μ ∧
      ∫ w, ⟪w, M.toEuclideanLin w⟫_ℝ ∂μ = (M * secondMomentMatrix μ).trace := by
  have hcoord (i : Fin q) : MemLp (fun w : DistSpace q ↦ w.ofLp i) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hlp
  have hint_prod (i j : Fin q) :
      Integrable (fun w : DistSpace q ↦ M i j * (w.ofLp j * w.ofLp i)) μ :=
    ((hcoord j).integrable_mul (hcoord i)).const_mul (M i j)
  have hinner_eq (w : DistSpace q) :
      ⟪w, M.toEuclideanLin w⟫_ℝ = ∑ i : Fin q, ∑ j : Fin q, M i j * (w.ofLp j * w.ofLp i) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner_eq]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod i j, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_prod i j]
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMomentMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (MeasureTheory.integral_finsetSum _ fun j _ ↦
    hint_prod i j).trans (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)

theorem horizonAmbiguitySet_of_marginals {q N : ℕ} {W : Set (DistSpace q)}
    {d : AmbiguityParam q} (μs : Fin N → Measure (DistSpace q))
    (hμs : ∀ k, μs k ∈ gelbrichAmbiguitySet W d) :
    let : ∀ k, IsProbabilityMeasure (μs k) := fun k ↦
      ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hμs k)).1).1
    Measure.pi μs ∈ horizonAmbiguitySet W N d := by
  have : ∀ k, IsProbabilityMeasure (μs k) := fun k ↦
    ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hμs k)).1).1
  rw [mem_horizonAmbiguitySet_iff]
  refine ⟨inferInstance, ?_, ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun k ↦ by rw [(measurePreserving_eval μs k).map_eq]; exact hμs k⟩
  rw [show (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = ⋃ k : Fin N, (Function.eval k) ⁻¹' Wᶜ by
    ext w; simp [Set.mem_pi]]
  refine measure_iUnion_null fun k ↦ ?_
  obtain ⟨T, hWT, hTm, hT0⟩ := exists_measurable_superset_of_null
    ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hμs k)).1).2.1
  exact measure_mono_null (Set.preimage_mono hWT)
    (by rwa [(measurePreserving_eval μs k).measure_preimage hTm.nullMeasurableSet])

theorem integral_paramHorizonCost_pi {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {d : AmbiguityParam q} (hcost : PosSemidefCost Q R P)
    (x : StateSpace n) (θ : PolicyParam N m q) (ν : Fin N → Measure (DistSpace q))
    (hν : ∀ k, ν k ∈ gelbrichAmbiguitySet W d) :
    let : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
      ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hν k)).1).1
    Integrable (paramHorizonCost A B G Q R P x θ) (Measure.pi ν) ∧
      ∫ w, paramHorizonCost A B G Q R P x θ w ∂(Measure.pi ν) =
        expectedCostL A B G Q R P x θ (blockDiagCov fun k ↦ secondMomentMatrix (ν k)) := by
  have : ∀ k, IsProbabilityMeasure (ν k) := fun k ↦
    ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hν k)).1).1
  let μ := Measure.pi ν
  have hm_ev (k : Fin N) : AEMeasurable (fun w : Fin N → DistSpace q ↦ w k) μ :=
    (continuous_apply k).measurable.aemeasurable
  have hind := ProbabilityTheory.iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id
  have hmean (k : Fin N) : Integrable (fun w ↦ w k) μ ∧ ∫ w, w k ∂μ = 0 := by
    have hzm := (mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp (hν k)).1
    have hmap : μ.map (fun w ↦ w k) = ν k := (measurePreserving_eval ν k).map_eq
    exact ⟨(integrable_map_measure aestronglyMeasurable_id (hm_ev k)).mp (hmap ▸ hzm.2.2.1),
      by rw [show (∫ w, w k ∂μ) = ∫ w, id (w k) ∂μ from rfl,
        ← integral_map (hm_ev k) aestronglyMeasurable_id, hmap]; exact hzm.2.2.2⟩
  have hlp (k : Fin N) : MemLp (fun w ↦ w k) 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hm_ev k)).mp
      ((measurePreserving_eval ν k).map_eq ▸ ((mem_gelbrichAmbiguitySet_iff).mp (hν k)).2.1)
  have hint := integral_paramHorizonCost_eq_expectedCostL (A := A) (B := B) (G := G)
    hcost x θ hmean hlp
  have hmat : (Matrix.of fun (i, r) (j, c) ↦ ∫ w, (w i).ofLp r * (w j).ofLp c ∂μ) =
      blockDiagCov fun k ↦ secondMomentMatrix (ν k) := by
    ext ⟨i, r⟩ ⟨j, c⟩; simp only [Matrix.of_apply, blockDiagCov_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, secondMomentMatrix_apply]
      rw [← (measurePreserving_eval ν i).map_eq]
      exact (integral_map (hm_ev i) (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous).measurable).aestronglyMeasurable).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hij_ind := (hind.indepFun hij).comp
        (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
      change (fun w : Fin N → DistSpace q ↦ (w i).ofLp r) ⟂ᵢ[μ]
        (fun w : Fin N → DistSpace q ↦ (w j).ofLp c) at hij_ind
      rw [hij_ind.integral_fun_mul_eq_mul_integral
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
          (continuous_apply i).measurable).aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp
          (continuous_apply j).measurable).aestronglyMeasurable]
      have hi0 := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm (hmean i).1
      rw [(hmean i).2, map_zero] at hi0
      change (∫ w, (EuclideanSpace.proj (𝕜 := ℝ) r) (w i) ∂μ) * _ = 0; rw [hi0, zero_mul]
  exact ⟨hint.1, hint.2.trans (hmat ▸ rfl)⟩

private lemma memLp_id_pi {M q : ℕ} {ν : Fin M → Measure (DistSpace q)}
    [∀ i, IsProbabilityMeasure (ν i)] (hlp : ∀ i, MemLp id 2 (ν i)) :
    MemLp (id : (Fin M → DistSpace q) → Fin M → DistSpace q) 2 (Measure.pi ν) := by
  let ι (i : Fin M) :=
    (LinearMap.single ℝ (fun _ : Fin M ↦ DistSpace q) i).toContinuousLinearMap
  rw [show (id : (Fin M → DistSpace q) → Fin M → DistSpace q) = fun ω ↦ ∑ i, ι i (ω i) by
    ext ω j c; simp [ι]]
  refine memLp_finsetSum Finset.univ fun i _ ↦ (ι i).comp_memLp' ?_
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (continuous_apply i).measurable.aemeasurable).mp
    ((measurePreserving_eval ν i).map_eq ▸ hlp i)

theorem pi_map_comp_inj {α β : Type*} [Fintype α] [Fintype β] {E : Type*}
    [MeasurableSpace E] (ν : α → Measure E) [∀ i, IsProbabilityMeasure (ν i)]
    (f : β → α) (hf : Function.Injective f) :
    (Measure.pi ν).map (fun ω b ↦ ω (f b)) = Measure.pi (fun b ↦ ν (f b)) := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hm : Measurable (fun (ω : α → E) (b : β) ↦ ω (f b)) :=
    measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (f b)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun (ω : α → E) (b : β) ↦ ω (f b)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun a ↦ if h : ∃ b, f b = a then s h.choose else Set.univ) by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h a ↦ by
        split_ifs with ha
        · exact (congrArg (fun z ↦ ω z ∈ s ha.choose) ha.choose_spec).mp (h ha.choose)
        · trivial,
        fun h b ↦ (by
          have hex : ∃ b', f b' = f b := ⟨b, rfl⟩
          have hfb := h (f b); rwa [dite_eq_left hex, hf hex.choose_spec] at hfb)⟩, Measure.pi_pi]
  calc ∏ a : α, ν a (if h : ∃ b, f b = a then s h.choose else Set.univ)
      = ∏ a ∈ Finset.univ.image f,
          ν a (if h : ∃ b, f b = a then s h.choose else Set.univ) :=
        (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ by
          rw [dite_eq_right (fun ⟨b, hb⟩ ↦ ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)),
            measure_univ]).symm
    _ = ∏ b : β, ν (f b) (s b) := by
        rw [Finset.prod_image (fun b₁ _ b₂ _ h ↦ hf h)]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        have hex : ∃ b', f b' = f b := ⟨b, rfl⟩; rw [dite_eq_left hex, hf hex.choose_spec]

theorem iIndepFun_comp_set {Ω ι E F G : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] {μ : Measure Ω}
    {X : ι → Ω → E} (hind : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {s t : Finset ι} (hst : Disjoint s t)
    {φ : (↥s → E) → F} (hφ : Measurable φ) {ψ : (↥t → E) → G} (hψ : Measurable ψ) :
    (fun ω ↦ φ (fun i ↦ X i.1 ω)) ⟂ᵢ[μ] (fun ω ↦ ψ (fun j ↦ X j.1 ω)) :=
  (hind.indepFun_finset s t hst hm).comp hφ hψ

theorem integral_two_mul_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {q : ℕ} {Z W : Ω → DistSpace q}
    (hZ_lp : MemLp Z 2 μ) (hW_lp : MemLp W 2 μ) (hW_int : Integrable W μ)
    (hW_zero : ∫ ω, W ω ∂μ = 0) (hind : Z ⟂ᵢ[μ] W) :
    Integrable (fun ω ↦ 2 * ⟪Z ω, W ω⟫_ℝ) μ ∧ ∫ ω, 2 * ⟪Z ω, W ω⟫_ℝ ∂μ = 0 := by
  have hc_int (c : Fin q) : Integrable (fun ω ↦ (Z ω).ofLp c * (W ω).ofLp c) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hZ_lp).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hW_lp)
  have hc_zero (c : Fin q) : ∫ ω, (Z ω).ofLp c * (W ω).ofLp c ∂μ = 0 := by
    have hind_c := hind.comp (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
    change (fun ω ↦ (Z ω).ofLp c) ⟂ᵢ[μ] (fun ω ↦ (W ω).ofLp c) at hind_c
    rw [hind_c.integral_fun_mul_eq_mul_integral
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hZ_lp).aestronglyMeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hW_lp).aestronglyMeasurable]
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm hW_int
    rw [hW_zero, map_zero] at h0
    change _ * (∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) c) (W ω) ∂μ) = 0; rw [h0, mul_zero]
  have hinner (ω : Ω) : 2 * ⟪Z ω, W ω⟫_ℝ = ∑ c : Fin q, 2 * ((Z ω).ofLp c * (W ω).ofLp c) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hinner]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun c _ ↦ (hc_int c).const_mul 2, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun c _ ↦ (hc_int c).const_mul 2]
  exact Finset.sum_eq_zero fun c _ ↦ by rw [integral_const_mul, hc_zero c, mul_zero]

private noncomputable def stackSeqCLM (N q : ℕ) : (Fin N → DistSpace q) →L[ℝ] StackedDist N q :=
  LinearMap.toContinuousLinearMap
    { toFun := stackSeq
      map_add' := fun _ _ ↦ by ext ⟨k, i⟩; simp [stackSeq_apply]
      map_smul' := fun _ _ ↦ by ext ⟨k, i⟩; simp [stackSeq_apply] }

private lemma shiftedCand_prod_affine {n m q N : ℕ}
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
  let Hx := costMatrixHx (m := m) A Q P N
  let Hu := costMatrixHu A B Q R P N
  let Hw := costMatrixHw (m := m) A G Q P N
  let M0 : Matrix (Fin N × Fin m) (Fin q) ℝ := Matrix.of fun (k, r) c ↦
    have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) k.isLt
    if hk : (k : ℕ) + 1 < N then θ.1 (⟨(k : ℕ) + 1, hk⟩, r) (⟨0, h0⟩, c)
    else ∑ s : Fin n,
      Kf r s * (stackedB A B N * θ.1 + stackedG A G N) (Fin.last N, s) (⟨0, h0⟩, c)
  let L : (DistSpace q × (Fin N → DistSpace q)) →L[ℝ] EuclideanSpace ℝ (CostOutIdx N n m) :=
    ((Hx.toEuclideanLin.toContinuousLinearMap.comp G.toEuclideanLin.toContinuousLinearMap +
        Hu.toEuclideanLin.toContinuousLinearMap.comp M0.toEuclideanLin.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ (DistSpace q) (Fin N → DistSpace q))) +
    (((Hu * shiftedCandM A B G Kf θ + Hw).toEuclideanLin.toContinuousLinearMap.comp
        (stackSeqCLM N q)).comp
      (ContinuousLinearMap.snd ℝ (DistSpace q) (Fin N → DistSpace q)))
  let c0 := Hx.toEuclideanLin (A.toEuclideanLin x + B.toEuclideanLin u0) +
    Hu.toEuclideanLin (shiftedCandV A B G Kf x θ 0)
  refine ⟨c0, L, fun w0 wPlus ↦ ?_⟩
  rw [paramHorizonCost_eq_norm_sq hcost]; congr 2
  have hv_eq : (shiftedCandPolicy A B G Kf x θ w0).2 =
      shiftedCandV A B G Kf x θ 0 + M0.toEuclideanLin w0 := by
    ext ⟨k, r⟩; rw [shiftedCandPolicy_snd, PiLp.add_apply, shiftedCandV_apply]
    simp only [shiftedCandV_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct, M0,
      Matrix.row_apply, Matrix.of_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero]
    split_ifs <;> rfl
  have hL : L (w0, wPlus) = Hx.toEuclideanLin (G.toEuclideanLin w0) +
      Hu.toEuclideanLin (M0.toEuclideanLin w0) +
      (Hu * shiftedCandM A B G Kf θ + Hw).toEuclideanLin (stackSeq wPlus) := rfl
  rw [hv_eq, shiftedCandPolicy_fst, hL]
  simp only [c0, map_add]; abel

/-- **Lemma 4.1 (`\label{lem:costdec}`, `paper.tex:526-631`)**: under Assumptions 2.1(ii), 2.2,
and 3.1, $\mathcal{X}$ is RPI and for every $d \in \mathcal{D}$, $x \in \mathcal{X}$, and
$\mathbb{P} \in \mathcal{P}_d$, the expected optimal value after one closed-loop step satisfies
$\mathbb{E}_{\mathbb{P}}[V_d^0(x^+)] \le V_d^0(x) - \ell(x, \kappa_d(x)) + \delta_d$. -/
theorem lemma_costdec {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsPointwiseOptimalControl A B G Q R P Z Xf W N κ) :
    IsRPI A B G Z Xf W N κ (feasibleSet A B G Z Xf W N) ∧
      ∀ d ∈ compatibleAmbiguityParams W, ∀ x ∈ feasibleSet A B G Z Xf W N,
        ∀ μ ∈ gelbrichAmbiguitySet W d,
          Integrable (fun w ↦ optimalValue A B G Q R P Z Xf W N d
            (closedLoopStep A B G κ d x w)) μ ∧
          ∫ w, optimalValue A B G Q R P Z Xf W N d (closedLoopStep A B G κ d x w) ∂μ ≤
            optimalValue A B G Q R P Z Xf W N d x - stageCost Q R x (κ d x) +
              worstCaseStageTrace G P d := by
  have hrpi := feasibleSet_isRPI hN hcost hterm hκ
  refine ⟨hrpi, fun d hd x hx μ hμ ↦ ?_⟩
  rcases (terminalCostConstraint_iff).mp hterm with ⟨hP, _, Kf, hLyap, hZ_kf, hXf_kf⟩
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨hd1, hd2, hreal⟩
  obtain ⟨θ₀, hθ₀_opt, hθ₀_u⟩ :=
    (mem_firstInputSet_iff).mp ((isPointwiseOptimalControl_iff).mp hκ d hd x hx)
  obtain ⟨hθ₀_feas, hθ₀_val⟩ := (mem_optimalPolicySet_iff).mp hθ₀_opt
  have hθ₀_c := ((mem_feasiblePolicies_iff).mp hθ₀_feas).1
  obtain ⟨bfS_plus, hbfS_mem, hbfS_ind⟩ :=
    remark_independent_worstCaseCov A B G Q R P Kf x θ₀ hd1 hd2
  rcases (mem_horizonGelbrichSet_iff).mp hbfS_mem with ⟨S, hS_ball, rfl⟩
  choose ν hν_zm hν_lp hν_cov using fun k ↦ hreal (S k) (hS_ball k)
  have hν_gb (k : Fin N) : ν k ∈ gelbrichAmbiguitySet W d :=
    (mem_gelbrichAmbiguitySet_iff).mpr ⟨hν_zm k, hν_lp k, hν_cov k ▸ hS_ball k⟩
  let ν_all : Fin (N + 1) → Measure (DistSpace q) := Fin.cases μ ν
  have hν_all_gb (i : Fin (N + 1)) : ν_all i ∈ gelbrichAmbiguitySet W d := by
    induction i using Fin.cases with
    | zero => simpa [ν_all] using hμ
    | succ k => simpa [ν_all] using hν_gb k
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
  let x1 := closedLoopStep A B G κ d x
  have hx1_eq (w0 : DistSpace q) :
      x1 w0 = A.toEuclideanLin x + B.toEuclideanLin (firstInput θ₀) + G.toEuclideanLin w0 := by
    dsimp only [x1]; rw [closedLoopStep_def, hθ₀_u]
  let cand := shiftedCandPolicy A B G Kf x θ₀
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
      hwPlus_map]
    rfl
  obtain ⟨c0, L_prod, haff⟩ := shiftedCand_prod_affine hcost Kf x (firstInput θ₀) θ₀
  have hprod_eq (p : DistSpace q × (Fin N → DistSpace q)) :
      paramHorizonCost A B G Q R P (x1 p.1) (cand p.1) p.2 = ‖c0 + L_prod p‖ ^ 2 :=
    (hx1_eq p.1).symm ▸ haff p.1 p.2
  have hlp_id := memLp_id_pi fun i ↦ ((mem_gelbrichAmbiguitySet_iff).mp (hν_all_gb i)).2.1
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
    have hmap_int :
        ∫ ω, paramHorizonCost A B G Q R P (x1 (ω 0)) (cand (ω 0)) (wPlus_of ω) ∂P_all =
          ∫ p, paramHorizonCost A B G Q R P (x1 p.1) (cand p.1) p.2 ∂(P_all.map fun ω ↦
            (ω 0, wPlus_of ω)) :=
      (integral_map ((continuous_apply 0).measurable.prodMk hwPlus_meas).aemeasurable
        (hmap0_plus.symm ▸ hint_prod.aestronglyMeasurable)).symm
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
  let lastN : Fin (N + 1) := Fin.last N
  let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hm_last : AEMeasurable (fun ω : Fin (N + 1) → DistSpace q ↦ ω lastN) P_all :=
    (continuous_apply lastN).measurable.aemeasurable
  have hlast_map : P_all.map (fun ω ↦ ω lastN) = ν lastIdx := by
    rw [(measurePreserving_eval ν_all lastN).map_eq,
      show lastN = lastIdx.succ from by ext; simp [lastN, lastIdx]; omega]; rfl
  let y_of : (Fin (N + 1) → DistSpace q) → StateSpace n :=
    fun ω ↦ openLoopState A B G x (policyInput θ₀ (w_of ω)) (w_of ω) (Fin.last N)
  let Acl := A + B * Kf
  have hint_cross : Integrable (fun ω ↦ 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω),
      ω lastN⟫_ℝ) P_all ∧
      ∫ ω, 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ ∂P_all = 0 := by
    let cy : StateSpace n := WithLp.toLp 2 fun r ↦
      (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ₀.2.ofLp) (Fin.last N, r)
    let M_y : Matrix (Fin n) (Fin N × Fin q) ℝ := Matrix.of fun r jc ↦
      (stackedB A B N * θ₀.1 + stackedG A G N) (Fin.last N, r) jc
    let Ly_w := M_y.toEuclideanLin.toContinuousLinearMap.comp (stackSeqCLM N q)
    let w_lin : (Fin (N + 1) → DistSpace q) →L[ℝ] Fin N → DistSpace q :=
      LinearMap.toContinuousLinearMap
        { toFun := w_of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hy_eq : y_of = fun ω ↦ cy + Ly_w (w_of ω) := by
      ext ω r; simp [y_of, openLoopState_eq_stacked, cy, Ly_w, M_y, stackSeqCLM,
        Matrix.toLpLin_apply, Matrix.mulVec_apply, dotProduct]
    let g_map : (Fin N → DistSpace q) → DistSpace q :=
      fun w ↦ (Gᵀ * P * Acl).toEuclideanLin (cy + Ly_w w)
    have hg_cont : Continuous g_map :=
      (Gᵀ * P * Acl).toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_const.add Ly_w.continuous)
    have hz_lp : MemLp (fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (y_of ω)) 2 P_all := by
      rw [hy_eq]; exact (Gᵀ * P * Acl).toEuclideanLin.toContinuousLinearMap.comp_memLp'
        ((memLp_const cy).add ((Ly_w.comp w_lin).comp_memLp' hlp_id))
    have hzm := (mem_zeroMeanMeasures_iff).mp (hν_zm lastIdx)
    have hlast_lp : MemLp (fun ω : Fin (N + 1) → DistSpace q ↦ ω lastN) 2 P_all :=
      (memLp_map_measure_iff aestronglyMeasurable_id hm_last).mp (hlast_map ▸ hν_lp lastIdx)
    have hlast_int : Integrable (fun ω : Fin (N + 1) → DistSpace q ↦ ω lastN) P_all :=
      (integrable_map_measure aestronglyMeasurable_id hm_last).mp (hlast_map ▸ hzm.2.2.1)
    have hlast_zero : ∫ ω, ω lastN ∂P_all = 0 := by
      rw [show (∫ ω, ω lastN ∂P_all) = ∫ ω, id (ω lastN) ∂P_all from rfl,
        ← integral_map hm_last aestronglyMeasurable_id, hlast_map]; exact hzm.2.2.2
    have hZ_eq : (fun ω ↦ (Gᵀ * P * Acl).toEuclideanLin (y_of ω)) = fun ω ↦ g_map (w_of ω) := by
      ext ω r; simp [g_map, hy_eq]
    exact integral_two_mul_inner_eq_zero hz_lp hlast_lp hlast_int hlast_zero
      (hZ_eq ▸ hind_w_last.comp hg_cont.measurable measurable_id)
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
    have hc_int :
        Integrable (fun _ : Fin (N + 1) → DistSpace q ↦ stageCost Q R x (κ d x)) P_all :=
      integrable_const _
    have hsub_int : Integrable (fun ω ↦ paramHorizonCost A B G Q R P x θ₀ (w_of ω) -
        stageCost Q R x (κ d x)) P_all := hint_orig.1.sub hc_int
    have hadd_int : Integrable (fun ω ↦ paramHorizonCost A B G Q R P x θ₀ (w_of ω) -
        stageCost Q R x (κ d x) + 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ)
        P_all := hsub_int.add hint_cross.1
    have hmono := integral_mono hint_cand (hadd_int.add hint_quad.1) hpt_le
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (f := fun ω ↦ paramHorizonCost A B G Q R P x θ₀ (w_of ω) -
          stageCost Q R x (κ d x) + 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ)
        (g := fun ω ↦ ⟪ω lastN, (Gᵀ * P * G).toEuclideanLin (ω lastN)⟫_ℝ) hadd_int hint_quad.1,
      integral_add (f := fun ω ↦ paramHorizonCost A B G Q R P x θ₀ (w_of ω) -
          stageCost Q R x (κ d x))
        (g := fun ω ↦ 2 * ⟪(Gᵀ * P * Acl).toEuclideanLin (y_of ω), ω lastN⟫_ℝ)
          hsub_int hint_cross.1,
      integral_sub hint_orig.1 hc_int, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hint_cross.2, add_zero] at hmono
    linarith [hint_quad.2]
  have hx1_cont : Continuous x1 := by
    have h_eq : x1 = fun w0 ↦ A.toEuclideanLin x + B.toEuclideanLin (κ d x) +
        G.toEuclideanLin w0 := funext fun w0 ↦ closedLoopStep_def _ _ _ _ _ _ _
    rw [h_eq]; exact continuous_const.add G.toEuclideanLin.toContinuousLinearMap.continuous
  have hW_ae : ∀ᵐ w0 ∂μ, w0 ∈ W :=
    ae_iff.mpr ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp hμ).1).2.1
  have hrpi_step := ((isRPI_iff).mp hrpi).2
  have hV_aesm : AEStronglyMeasurable (fun w0 ↦ optimalValue A B G Q R P Z Xf W N d (x1 w0)) μ :=
    ((measurable_indicator_of_lsc_isClosed (isClosed_feasibleSet A B G hreg)
      (lowerSemicontinuousOn_optimalValue hreg hd1 hd2)).comp
        hx1_cont.measurable).aestronglyMeasurable.congr
      (hW_ae.mono fun w0 hw0 ↦ Set.indicator_of_mem (hrpi_step x hx w0 hw0 d hd) _)
  have hV_le_ae : ∀ᵐ w0 ∂μ, optimalValue A B G Q R P Z Xf W N d (x1 w0) ≤
      worstCaseCost A B G Q R P d (x1 w0) (cand w0) :=
    hW_ae.mono fun w0 hw0 ↦ by
      refine (isLeast_optimalValue hreg hd1 hd2 (hrpi_step x hx w0 hw0 d hd)).2 ⟨cand w0, ?_, rfl⟩
      change cand w0 ∈ feasiblePolicies A B G Z Xf W N (x1 w0)
      rw [hx1_eq w0]; exact shiftedCandPolicy_mem_feasiblePolicies hN Kf hZ_kf hXf_kf hθ₀_feas hw0
  have hint_V : Integrable (fun w0 ↦ optimalValue A B G Q R P Z Xf W N d (x1 w0)) μ :=
    hint_worst_μ.1.mono' hV_aesm (hW_ae.mp (hV_le_ae.mono fun w0 hle hw0 ↦ by
      rw [Real.norm_of_nonneg (optimalValue_nonneg hreg hcost hd (hrpi_step x hx w0 hw0 d hd))]
      exact hle))
  exact ⟨hint_V, by linarith [integral_mono_ae hint_V hint_worst_μ.1 hV_le_ae,
    hint_worst_μ.2, hP_all_le, hint_orig.2]⟩

end CostDecrease

/-! ### 3. Theorem 3.1: Distributionally Robust Long-Term Performance -/

section Performance

theorem stageCost_nonneg {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcost : PosSemidefCost Q R P) (x : StateSpace n) (u : InputSpace m) :
    0 ≤ stageCost Q R x u := by
  rcases (posSemidefCost_iff).mp hcost with ⟨hQ, hR, _⟩
  rw [stageCost_apply, dotProduct_mulVec_eq_inner, dotProduct_mulVec_eq_inner]
  exact add_nonneg (hQ.dotProduct_mulVec_nonneg x.ofLp) (hR.dotProduct_mulVec_nonneg u.ofLp)

theorem stageCost_le_optimalValue {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hcost : PosSemidefCost Q R P) {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {x : StateSpace n} {u : InputSpace m}
    (hu : u ∈ firstInputSet (optimalPolicySet A B G Q R P Z Xf W N d x)) :
    stageCost Q R x u ≤ optimalValue A B G Q R P Z Xf W N d x := by
  obtain ⟨θ, hθ_opt, rfl⟩ := (mem_firstInputSet_iff).mp hu
  obtain ⟨hθ_feas, hθ_val⟩ := (mem_optimalPolicySet_iff).mp hθ_opt
  have hθ_c := ((mem_feasiblePolicies_iff).mp hθ_feas).1
  rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨hd1, hd2, hreal⟩
  rcases (posSemidefCost_iff).mp hcost with ⟨_, _, hP⟩
  obtain ⟨ν, hν_zm, hν_lp, hν_cov⟩ := hreal d.2 (MeasureTheory.self_mem_gelbrichCovBall hd2 hd1)
  have hν_gb : ν ∈ gelbrichAmbiguitySet W d := (mem_gelbrichAmbiguitySet_iff).mpr
    ⟨hν_zm, hν_lp, hν_cov.symm ▸ MeasureTheory.self_mem_gelbrichCovBall hd2 hd1⟩
  have : IsProbabilityMeasure ν := ((mem_zeroMeanMeasures_iff).mp hν_zm).1
  let μ_N := Measure.pi fun _ : Fin N ↦ ν
  have hpt (w : Fin N → DistSpace q) :
      stageCost Q R x (firstInput θ) ≤ paramHorizonCost A B G Q R P x θ w := by
    obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    subst hN'; rw [paramHorizonCost_def, detHorizonCost_def, Fin.sum_univ_succ]
    have h0 : stageCost Q R (openLoopState A B G x (policyInput θ w) w
        (0 : Fin (N' + 1)).castSucc) (policyInput θ w 0) = stageCost Q R x (firstInput θ) := by
      rw [show (0 : Fin (N' + 1)).castSucc = 0 from rfl, openLoopState_zero,
        show (0 : Fin (N' + 1)) = ⟨0, hN⟩ from rfl,
        policyInput_zero_of_mem_causalPolicySpace hN hθ_c w]
    have hsum0 : 0 ≤ ∑ k : Fin N', stageCost Q R
        (openLoopState A B G x (policyInput θ w) w k.succ.castSucc) (policyInput θ w k.succ) :=
      Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg hcost _ _
    have hterm0 : 0 ≤ terminalCost P
        (openLoopState A B G x (policyInput θ w) w (Fin.last (N' + 1))) := by
      rw [terminalCost_apply, dotProduct_mulVec_eq_inner]; exact hP.dotProduct_mulVec_nonneg _
    linarith
  have hint := (integral_paramHorizonCost_pi (A := A) (B := B) (G := G) hcost x θ
    (fun _ ↦ ν) (fun _ ↦ hν_gb)).1
  have hmono : stageCost Q R x (firstInput θ) ≤ ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ_N := by
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const _) hint hpt
  obtain ⟨_, _, hmax_is, hmax_eq⟩ :=
    (worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ).2.2.1
  exact hmono.trans ((hmax_is (horizonAmbiguitySet_of_marginals _ fun _ ↦ hν_gb)).trans
    (hmax_eq.trans hθ_val).le)

private noncomputable def prefixTraj {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (x : StateSpace n) : (k : ℕ) → (Fin k → DistSpace q) → StateSpace n
  | 0, _ => x
  | k + 1, v => closedLoopStep A B G κ d
      (prefixTraj A B G κ d x k fun i ↦ v i.castSucc) (v (Fin.last k))

private lemma prefixTraj_eq_closedLoopTraj {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (κ : AmbiguityParam q → StateSpace n → InputSpace m) (d : AmbiguityParam q)
    (x : StateSpace n) (w : ℕ → DistSpace q) :
    ∀ k : ℕ, prefixTraj A B G κ d x k (fun i ↦ w i.1) = closedLoopTraj A B G κ d k x w
  | 0 => by rw [prefixTraj, closedLoopTraj_zero]
  | k + 1 => by
      rw [prefixTraj, closedLoopTraj_succ, ← prefixTraj_eq_closedLoopTraj A B G κ d x w k]; rfl

private lemma measurable_prefixTraj {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} {d : AmbiguityParam q}
    (hκ : Measurable (κ d)) (x : StateSpace n) : ∀ k : ℕ, Measurable (prefixTraj A B G κ d x k)
  | 0 => measurable_const
  | k + 1 => (measurable_closedLoopStep A B G d hκ).comp
      (((measurable_prefixTraj A B G hκ x k).comp
        (measurable_pi_iff.mpr fun i ↦ (continuous_apply i.castSucc).measurable)).prodMk
        (continuous_apply (Fin.last k)).measurable)

theorem measurable_closedLoopTraj {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m} {d : AmbiguityParam q}
    (hκ : Measurable (κ d)) (x : StateSpace n) (k : ℕ) :
    Measurable (closedLoopTraj A B G κ d k x) := by
  rw [show closedLoopTraj A B G κ d k x = fun w ↦ prefixTraj A B G κ d x k (fun i ↦ w i.1) by
    funext w; exact (prefixTraj_eq_closedLoopTraj A B G κ d x w k).symm]
  exact (measurable_prefixTraj A B G hκ x k).comp
    (measurable_pi_iff.mpr fun i ↦ (continuous_apply i.1).measurable)

theorem closedLoopTraj_lyap {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ)
    {x : StateSpace n} (hx : x ∈ feasibleSet A B G Z Xf W N)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
    {μ : Measure (ℕ → DistSpace q)} (hμ : μ ∈ infiniteAmbiguitySet W d) :
    let V_pos : StateSpace n → ℝ :=
      fun y ↦ max 0 ((feasibleSet A B G Z Xf W N).indicator (optimalValue A B G Q R P Z Xf W N d) y)
    ∀ k : ℕ,
      (∀ᵐ w ∂μ, closedLoopTraj A B G κ d k x w ∈ feasibleSet A B G Z Xf W N) ∧
      Integrable (fun w ↦ V_pos (closedLoopTraj A B G κ d k x w)) μ ∧
      Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
        (κ d (closedLoopTraj A B G κ d k x w))) μ ∧
      ∫ w, V_pos (closedLoopTraj A B G κ d (k + 1) x w) ∂μ ≤
        ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ -
          ∫ w, stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w)) ∂μ + worstCaseStageTrace G P d := by
  intro V_pos
  rcases (isDRMPCControlLaw_iff).mp hκ with ⟨hκ_pt, hκ_m⟩
  have hκ_d : Measurable (κ d) := hκ_m d hd
  have hd1 := ((mem_compatibleAmbiguityParams_iff).mp hd).1
  have hd2 := ((mem_compatibleAmbiguityParams_iff).mp hd).2.1
  have hrpi := feasibleSet_isRPI hN hcost hterm hκ_pt
  have hrpi_step := ((isRPI_iff).mp hrpi).2
  rcases (mem_infiniteAmbiguitySet_iff).mp hμ with ⟨_, hsupp, hind, hmarg⟩
  have hW_ae : ∀ᵐ w ∂μ, ∀ k : ℕ, w k ∈ W :=
    (ae_iff.mpr hsupp).mono fun w hw k ↦ hw k (Set.mem_univ k)
  have hX_ae (k : ℕ) : ∀ᵐ w ∂μ, closedLoopTraj A B G κ d k x w ∈ feasibleSet A B G Z Xf W N :=
    hW_ae.mono fun w hw ↦ by
      induction k with
      | zero => simpa [closedLoopTraj_zero] using hx
      | succ k ih => rw [closedLoopTraj_succ]; exact hrpi_step _ ih _ (hw k) d hd
  have hV_meas : Measurable V_pos := measurable_const.max (measurable_indicator_of_lsc_isClosed
    (isClosed_feasibleSet A B G hreg) (lowerSemicontinuousOn_optimalValue hreg hd1 hd2))
  have hV_eq {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
      V_pos y = optimalValue A B G Q R P Z Xf W N d y := by
    dsimp only [V_pos]
    rw [Set.indicator_of_mem hy, max_eq_right (optimalValue_nonneg hreg hcost hd hy)]
  have hstep (k : ℕ) (hVk : Integrable (fun w ↦ V_pos (closedLoopTraj A B G κ d k x w)) μ) :
      Integrable (fun w ↦ V_pos (closedLoopTraj A B G κ d (k + 1) x w)) μ ∧
      Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
        (κ d (closedLoopTraj A B G κ d k x w))) μ ∧
      ∫ w, V_pos (closedLoopTraj A B G κ d (k + 1) x w) ∂μ ≤
        ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ -
          ∫ w, stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w)) ∂μ + worstCaseStageTrace G P d := by
    let Xk := closedLoopTraj A B G κ d k x
    have hXk_m : Measurable Xk := measurable_closedLoopTraj A B G hκ_d x k
    let lk := fun y : StateSpace n ↦ stageCost Q R y (κ d y)
    have hlk_cont : Continuous (fun p : StateSpace n × InputSpace m ↦ stageCost Q R p.1 p.2) := by
      simp_rw [stageCost_apply]
      exact (continuous_fst.inner
        (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_fst)).add
        (continuous_snd.inner
          (R.toEuclideanLin.toContinuousLinearMap.continuous.comp continuous_snd))
    have hlk_m : Measurable lk := hlk_cont.measurable.comp (measurable_id.prodMk hκ_d)
    have hlk_int : Integrable (fun w ↦ lk (Xk w)) μ := by
      refine hVk.mono' (hlk_m.comp hXk_m).aestronglyMeasurable ((hX_ae k).mono fun w hw ↦ ?_)
      rw [Real.norm_of_nonneg (stageCost_nonneg hcost _ _), hV_eq hw]
      exact stageCost_le_optimalValue hN hcost hd
        ((isPointwiseOptimalControl_iff).mp hκ_pt d hd _ hw)
    let νk := μ.map Xk; let μk := μ.map fun w : ℕ → DistSpace q ↦ w k
    have hμk_mem : μk ∈ gelbrichAmbiguitySet W d := hmarg k
    have : IsProbabilityMeasure νk :=
      (MeasureTheory.Measure.isProbabilityMeasure_map_iff hXk_m.aemeasurable).mpr ‹_›
    have : IsProbabilityMeasure μk :=
      ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp hμk_mem).1).1
    have hind_k : Xk ⟂ᵢ[μ] (fun w ↦ w k) := by
      have h_eq : Xk = fun w ↦ prefixTraj A B G κ d x k fun i ↦ w i.1 :=
        funext fun w ↦ (prefixTraj_eq_closedLoopTraj A B G κ d x w k).symm
      rw [h_eq]
      exact iIndepFun_comp_set hind (fun i ↦ (continuous_apply i).measurable)
        (Finset.disjoint_singleton_right.mpr (by simp))
        (φ := fun f : ↥(Finset.range k) → DistSpace q ↦
          prefixTraj A B G κ d x k fun i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩)
        (ψ := fun g : ↥({k} : Finset ℕ) → DistSpace q ↦ g ⟨k, Finset.mem_singleton_self k⟩)
        ((measurable_prefixTraj A B G hκ_d x k).comp
          (measurable_pi_iff.mpr fun i ↦ (continuous_apply _).measurable))
        (continuous_apply _).measurable
    have hmap_prod : μ.map (fun w ↦ (Xk w, w k)) = νk.prod μk :=
      (indepFun_iff_map_prod_eq_prod_map_map hXk_m.aemeasurable
        (continuous_apply k).measurable.aemeasurable).mp hind_k
    have hVk_map : Integrable V_pos νk :=
      (integrable_map_measure hV_meas.aestronglyMeasurable hXk_m.aemeasurable).mpr hVk
    have hlk_map : Integrable lk νk :=
      (integrable_map_measure hlk_m.aestronglyMeasurable hXk_m.aemeasurable).mpr hlk_int
    have hX_ae_ν : ∀ᵐ y ∂νk, y ∈ feasibleSet A B G Z Xf W N :=
      (ae_map_iff hXk_m.aemeasurable (isClosed_feasibleSet A B G hreg).measurableSet).mpr (hX_ae k)
    let F : StateSpace n × DistSpace q → ℝ := fun p ↦ V_pos (closedLoopStep A B G κ d p.1 p.2)
    have hF_m : Measurable F := hV_meas.comp (measurable_closedLoopStep A B G d hκ_d)
    have hμk_W : ∀ᵐ w' ∂μk, w' ∈ W :=
      ae_iff.mpr ((mem_zeroMeanMeasures_iff).mp ((mem_gelbrichAmbiguitySet_iff).mp hμk_mem).1).2.1
    have hdec_y {y : StateSpace n} (hy : y ∈ feasibleSet A B G Z Xf W N) :
        Integrable (fun w' ↦ F (y, w')) μk ∧
        ∫ w', F (y, w') ∂μk ≤ V_pos y - lk y + worstCaseStageTrace G P d := by
      have hdec := (lemma_costdec hN hreg hcost hterm hκ_pt).2 d hd y hy μk hμk_mem
      have hae : (fun w' ↦ F (y, w')) =ᵐ[μk]
          fun w' ↦ optimalValue A B G Q R P Z Xf W N d (closedLoopStep A B G κ d y w') :=
        hμk_W.mono fun w' hw' ↦ hV_eq (hrpi_step y hy w' hw' d hd)
      refine ⟨hdec.1.congr hae.symm, ?_⟩
      rw [integral_congr_ae hae]; linarith [hdec.2, hV_eq hy]
    have hlint_lt : ∫⁻ w, ENNReal.ofReal (V_pos (closedLoopTraj A B G κ d (k + 1) x w)) ∂μ < ⊤ := by
      have heq_f : (fun w ↦ ENNReal.ofReal (V_pos (closedLoopTraj A B G κ d (k + 1) x w))) =
          fun w ↦ (ENNReal.ofReal ∘ F) (Xk w, w k) := by
        ext w; simp [F, closedLoopTraj_succ, Xk]
      rw [heq_f, ← MeasureTheory.lintegral_map (ENNReal.measurable_ofReal.comp hF_m)
        (hXk_m.prodMk (continuous_apply k).measurable), hmap_prod,
        MeasureTheory.lintegral_prod _ (ENNReal.measurable_ofReal.comp hF_m).aemeasurable]
      have hinner_le : (fun y ↦ ∫⁻ w', ENNReal.ofReal (F (y, w')) ∂μk) ≤ᵐ[νk]
          fun y ↦ ENNReal.ofReal (V_pos y + worstCaseStageTrace G P d) :=
        hX_ae_ν.mono fun y hy ↦ by
          have hy_dec := hdec_y hy
          dsimp only
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hy_dec.1
            (ae_of_all _ fun _ ↦ le_max_left 0 _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hy_dec.2, stageCost_nonneg hcost y (κ d y)])
      have htop_int : Integrable (fun y ↦ V_pos y + worstCaseStageTrace G P d) νk :=
        hVk_map.add (integrable_const _)
      have hne_top := (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        htop_int.aestronglyMeasurable (ae_of_all _ fun y ↦ add_nonneg (le_max_left 0 _)
          (worstCaseStageTrace_nonneg G (posSemidefCost_iff.mp hcost).2.2 hd1 hd2))).mpr htop_int
      exact (lintegral_mono_ae hinner_le).trans_lt (lt_top_iff_ne_top.mpr hne_top)
    have hVk1 : Integrable (fun w ↦ V_pos (closedLoopTraj A B G κ d (k + 1) x w)) μ :=
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        (hV_meas.comp (measurable_closedLoopTraj A B G hκ_d x (k + 1))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ le_max_left 0 _)).mp hlint_lt.ne
    have hF_prod_int : Integrable F (νk.prod μk) := by
      rw [← hmap_prod]
      refine (integrable_map_measure hF_m.aestronglyMeasurable
        (hXk_m.prodMk (continuous_apply k).measurable).aemeasurable).mpr ?_
      change Integrable (fun w ↦ F (Xk w, w k)) μ
      have heq_f : (fun w ↦ F (Xk w, w k)) =
          fun w ↦ V_pos (closedLoopTraj A B G κ d (k + 1) x w) := by
        ext w; simp [F, closedLoopTraj_succ, Xk]
      exact heq_f ▸ hVk1
    have hF_eq_int : ∫ w, V_pos (closedLoopTraj A B G κ d (k + 1) x w) ∂μ =
        ∫ y, ∫ w', F (y, w') ∂μk ∂νk := by
      have heq_f : (fun w ↦ V_pos (closedLoopTraj A B G κ d (k + 1) x w)) =
          fun w ↦ F (Xk w, w k) := funext fun w ↦ by simp [F, closedLoopTraj_succ, Xk]
      rw [heq_f, ← integral_map (hXk_m.prodMk (continuous_apply k).measurable).aemeasurable
        (hmap_prod.symm ▸ hF_prod_int.aestronglyMeasurable), hmap_prod,
        MeasureTheory.integral_prod _ hF_prod_int]
    have houter_le : ∫ y, ∫ w', F (y, w') ∂μk ∂νk ≤
        ∫ y, V_pos y - lk y + worstCaseStageTrace G P d ∂νk :=
      integral_mono_ae hF_prod_int.integral_prod_left
        ((hVk_map.sub hlk_map).add (integrable_const _)) (hX_ae_ν.mono fun y hy ↦ (hdec_y hy).2)
    rw [integral_add (f := fun y ↦ V_pos y - lk y) (g := fun _ ↦ worstCaseStageTrace G P d)
        (hVk_map.sub hlk_map) (integrable_const _),
      integral_sub hVk_map hlk_map, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_map hXk_m.aemeasurable hV_meas.aestronglyMeasurable,
      integral_map hXk_m.aemeasurable hlk_m.aestronglyMeasurable] at houter_le
    exact ⟨hVk1, hlk_int, hF_eq_int.trans_le houter_le⟩
  have hVk_all : ∀ k : ℕ, Integrable (fun w ↦ V_pos (closedLoopTraj A B G κ d k x w)) μ := by
    intro k; induction k with
    | zero => simp [closedLoopTraj_zero]
    | succ k ih => exact (hstep k ih).1
  exact fun k ↦ ⟨hX_ae k, hVk_all k, (hstep k (hVk_all k)).2⟩

/-- **Theorem 3.1 (`\label{thm:performance}`, `paper.tex:430-436`, proof `641-655`)**:
under Assumptions 2.1(ii), 2.2, and 3.1, $\mathcal{X}$ is RPI and for every $x \in \mathcal{X}$,
$d \in \mathcal{D}$, and $\mathbb{P} \in \mathcal{P}_d^\infty$, the closed-loop stage costs are
integrable and the long-term average cost satisfies $\limsup_{k \to \infty} \mathcal{J}_k(x, d,
\mathbb{P}) \le \max_{\Sigma \in \mathbb{B}_d} \mathrm{tr}(G' P G \Sigma)$. -/
theorem theorem_performance {n m q N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)}
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}
    (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    (hterm : TerminalCostConstraint A B G Q R P Z Xf W)
    {κ : AmbiguityParam q → StateSpace n → InputSpace m}
    (hκ : IsDRMPCControlLaw A B G Q R P Z Xf W N κ) :
    IsRPI A B G Z Xf W N κ (feasibleSet A B G Z Xf W N) ∧
      ∀ x ∈ feasibleSet A B G Z Xf W N, ∀ d ∈ compatibleAmbiguityParams W,
        ∀ μ ∈ infiniteAmbiguitySet W d,
          (∀ k : ℕ, Integrable (fun w ↦ stageCost Q R (closedLoopTraj A B G κ d k x w)
            (κ d (closedLoopTraj A B G κ d k x w))) μ) ∧
          Filter.limsup (fun k : ℕ ↦ avgClosedLoopCost A B G Q R κ k x d μ)
            Filter.atTop ≤ worstCaseStageTrace G P d := by
  have hrpi := feasibleSet_isRPI hN hcost hterm ((isDRMPCControlLaw_iff).mp hκ).1
  refine ⟨hrpi, fun x hx d hd μ hμ ↦ ?_⟩
  have hlyap := closedLoopTraj_lyap hN hreg hcost hterm hκ hx hd hμ
  refine ⟨fun k ↦ (hlyap k).2.2.1, ?_⟩
  let V_pos : StateSpace n → ℝ :=
    fun y ↦ max 0 ((feasibleSet A B G Z Xf W N).indicator (optimalValue A B G Q R P Z Xf W N d) y)
  have : IsProbabilityMeasure μ := ((mem_infiniteAmbiguitySet_iff).mp hμ).1
  have hsum_le (k : ℕ) :
      ∑ i ∈ Finset.range k, ∫ w, stageCost Q R (closedLoopTraj A B G κ d i x w)
          (κ d (closedLoopTraj A B G κ d i x w)) ∂μ ≤
        V_pos x - ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ +
          (k : ℝ) * worstCaseStageTrace G P d := by
    induction k with
    | zero => simp [closedLoopTraj_zero]
    | succ k ih => rw [Finset.sum_range_succ]; push_cast; linarith [ih, (hlyap k).2.2.2]
  have havg_le (k : ℕ) (hk : 1 ≤ k) :
      avgClosedLoopCost A B G Q R κ k x d μ ≤
        (k : ℝ)⁻¹ * V_pos x + worstCaseStageTrace G P d := by
    rw [avgClosedLoopCost_def, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ (hlyap i).2.2.1]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hVk0 : 0 ≤ ∫ w, V_pos (closedLoopTraj A B G κ d k x w) ∂μ :=
      integral_nonneg fun _ ↦ le_max_left 0 _
    have hs := hsum_le k
    calc (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, ∫ w, stageCost Q R
            (closedLoopTraj A B G κ d i x w) (κ d (closedLoopTraj A B G κ d i x w)) ∂μ
        ≤ (k : ℝ)⁻¹ * (V_pos x + (k : ℝ) * worstCaseStageTrace G P d) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)
      _ = (k : ℝ)⁻¹ * V_pos x + worstCaseStageTrace G P d := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
  have havg_nn (k : ℕ) : 0 ≤ avgClosedLoopCost A B G Q R κ k x d μ := by
    rw [avgClosedLoopCost_def]
    exact integral_nonneg fun w ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
      (Finset.sum_nonneg fun _ _ ↦ stageCost_nonneg hcost _ _)
  have htend : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * V_pos x + worstCaseStageTrace G P d)
      Filter.atTop (nhds (worstCaseStageTrace G P d)) := by
    have ht := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (V_pos x)).add_const (worstCaseStageTrace G P d)
    simpa only [Function.comp_def, zero_mul, zero_add] using ht
  exact (Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, havg_le⟩)
    (Filter.isCoboundedUnder_le_of_le Filter.atTop havg_nn)
    htend.isBoundedUnder_le).trans_eq htend.limsup_eq

end Performance

end Papers.arxiv_2309_12758
