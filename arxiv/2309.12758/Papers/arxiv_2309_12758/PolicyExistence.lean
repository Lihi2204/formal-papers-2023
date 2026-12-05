module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralContinuity
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2309_12758.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Policy Feasibility, DRO Equivalence, Existence, Measurable Selection, and Polyhedral Continuity

Formalization of Section 2 (`\eqref{eq:bfx}`, Lemma 2.1, `\eqref{eq:L_obj}`, `\eqref{eq:V_d}`,
`\eqref{eq:dro}`), Appendix A (Lemma 2.1, Lemma A.1), and Appendix C (Proposition C.1,
measurable selection, Corollary C.2) of McAllister & Mohajerin Esfahani, `arXiv:2309.12758v1`.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):
Section 2 (`255-370`), Appendix A (`1194-1223`), Appendix C (`1269-1307`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Stacked Trajectory, Quadratic Cost Factorization, and Expectation Identity -/

section StackedAndCost

private lemma openLoopState_eq_stacked_input {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    (u : Fin N → InputSpace m) (w : Fin N → DistSpace q) (k : Fin (N + 1)) (r : Fin n) :
    (openLoopState A B G x u w k).ofLp r = (stackedA A N *ᵥ x.ofLp +
      stackedB A B N *ᵥ (stackSeq u).ofLp + stackedG A G N *ᵥ (stackSeq w).ofLp) (k, r) := by
  have hconv {d : ℕ} (K : Matrix (Fin n) (Fin d) ℝ) (z : Fin N → EuclideanSpace ℝ (Fin d))
      (k : Fin N) (s : Fin n) :
      (∑ t : Fin n, A s t * (stackedB A K N *ᵥ (stackSeq z).ofLp) (k.castSucc, t)) +
        ∑ c : Fin d, K s c * (z k).ofLp c =
        (stackedB A K N *ᵥ (stackSeq z).ofLp) (k.succ, s) := by
    simp only [Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type, Matrix.row_apply,
      stackedB_apply, stackSeq_apply, Fin.val_castSucc, Fin.val_succ, Finset.mul_sum]
    have h1 : ∑ t : Fin n, ∑ j : Fin N, ∑ c : Fin d, A s t *
          ((if (j : ℕ) < k then (A ^ ((k : ℕ) - 1 - j) * K) t c else 0) * (z j).ofLp c) =
        ∑ j : Fin N, ∑ c : Fin d, (if (j : ℕ) < k then
          (A ^ ((k : ℕ) + 1 - 1 - j) * K) s c else 0) * (z j).ofLp c := by
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun c _ ↦ ?_))
      split_ifs with hjk
      · rw [show (k : ℕ) + 1 - 1 - j = (k : ℕ) - 1 - j + 1 by omega, pow_succ',
          Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase Finset.univ
      (fun j : Fin N ↦ ∑ c : Fin d, (if (j : ℕ) < k + 1 then
        (A ^ ((k : ℕ) + 1 - 1 - j) * K) s c else 0) * (z j).ofLp c) (Finset.mem_univ k),
      add_assoc, add_comm (∑ j ∈ Finset.univ.erase k, _), ← add_assoc,
      show (∑ c : Fin d, (if (k : ℕ) < k then (A ^ ((k : ℕ) + 1 - 1 - k) * K) s c else 0) *
        (z k).ofLp c) + ∑ c : Fin d, K s c * (z k).ofLp c = ∑ c : Fin d, (if (k : ℕ) < k + 1 then
        (A ^ ((k : ℕ) + 1 - 1 - k) * K) s c else 0) * (z k).ofLp c by simp]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [show ((j : ℕ) < k) ↔ ((j : ℕ) < k + 1) by
      have : (j : ℕ) ≠ k := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h); omega]
  induction k using Fin.induction generalizing r with
  | zero => simp [openLoopState_zero, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type,
      stackedA_apply, stackedB_apply, stackedG_def, Matrix.one_apply]
  | succ k ih =>
      rw [openLoopState_castSucc_succ]; simp only [PiLp.add_apply, Matrix.toLpLin_apply,
        Matrix.mulVec_apply, dotProduct, Matrix.row_apply, ih, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      have hA : ∑ s : Fin n, A r s * (stackedA A N *ᵥ x.ofLp) (k.castSucc, s) =
          (stackedA A N *ᵥ x.ofLp) (k.succ, r) := by
        simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, stackedA_apply,
          Fin.val_castSucc, Fin.val_succ, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp_rw [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply, ← pow_succ']
      have hB := hconv B u k r; have hG := hconv G w k r
      change (∑ s, A r s * (stackedA A N *ᵥ x.ofLp) (k.castSucc, s)) +
          (∑ s, A r s * (stackedB A B N *ᵥ (stackSeq u).ofLp) (k.castSucc, s)) +
          (∑ s, A r s * (stackedG A G N *ᵥ (stackSeq w).ofLp) (k.castSucc, s)) +
          (∑ i, B r i * (u k).ofLp i) + (∑ i, G r i * (w k).ofLp i) =
        (stackedA A N *ᵥ x.ofLp) (k.succ, r) + (stackedB A B N *ᵥ (stackSeq u).ofLp) (k.succ, r) +
          (stackedG A G N *ᵥ (stackSeq w).ofLp) (k.succ, r)
      rw [stackedG_def]; linarith

/-- Stacked $N$-step state trajectory representation `\eqref{eq:bfx}` (`paper.tex:255-257`). -/
theorem openLoopState_eq_stacked {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (w : Fin N → DistSpace q) (k : Fin (N + 1)) (r : Fin n) :
    (openLoopState A B G x (policyInput θ w) w k).ofLp r =
      (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp +
        (stackedB A B N * θ.1 + stackedG A G N) *ᵥ (stackSeq w).ofLp) (k, r) := by
  rw [openLoopState_eq_stacked_input, stackSeq_policyInput,
    show (θ.1.toEuclideanLin (stackSeq w) + θ.2).ofLp = θ.1 *ᵥ (stackSeq w).ofLp + θ.2.ofLp
      from rfl, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec]
  simp only [Pi.add_apply]; ring

private lemma quadForm_eq_sum_sq_cfcSqrt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    quadForm M v = ∑ r : Fin d, ((CFC.sqrt M).toEuclideanLin v).ofLp r ^ 2 := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hmul : (CFC.sqrt M).toEuclideanLin ((CFC.sqrt M).toEuclideanLin v) =
      M.toEuclideanLin v := by
    ext r; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)]
  rw [show ∑ r : Fin d, ((CFC.sqrt M).toEuclideanLin v).ofLp r ^ 2 =
      ‖(CFC.sqrt M).toEuclideanLin v‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
    ← real_inner_self_eq_norm_sq, hsymm _ _, hmul, quadForm_apply, real_inner_comm]

/-- Quadratic norm-squared factorization of the parameterized horizon cost
$J(x, \theta, \mathbf{w})$ (`paper.tex:293-297`). -/
theorem paramHorizonCost_eq_norm_sq {n m q N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hcost : PosSemidefCost Q R P) (x : StateSpace n)
    (θ : PolicyParam N m q) (w : Fin N → DistSpace q) :
    paramHorizonCost A B G Q R P x θ w =
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
        (costMatrixHu A B Q R P N).toEuclideanLin θ.2 +
        (costMatrixHu A B Q R P N * θ.1 +
          costMatrixHw (m := m) A G Q P N).toEuclideanLin (stackSeq w)‖ ^ 2 := by
  rcases (posSemidefCost_iff).mp hcost with ⟨hQ, hR, hP⟩
  let WQ : Matrix (CostOutIdx N n m) (Fin (N + 1) × Fin n) ℝ := Matrix.of fun row (k, c) ↦
    match row with
    | Sum.inl (Sum.inl (j, r)) => if k = j.castSucc then CFC.sqrt Q r c else 0
    | Sum.inl (Sum.inr _) => 0
    | Sum.inr r => if k = Fin.last N then CFC.sqrt P r c else 0
  let WR : Matrix (CostOutIdx N n m) (Fin N × Fin m) ℝ := Matrix.of fun row (j, c) ↦
    match row with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr (i, r)) => if i = j then CFC.sqrt R r c else 0
    | Sum.inr _ => 0
  let z : EuclideanSpace ℝ (CostOutIdx N n m) :=
    (costMatrixHx (m := m) A Q P N).toEuclideanLin x +
      (costMatrixHu A B Q R P N).toEuclideanLin θ.2 +
      (costMatrixHu A B Q R P N * θ.1 +
        costMatrixHw (m := m) A G Q P N).toEuclideanLin (stackSeq w)
  have hz_row (row : CostOutIdx N n m) : z.ofLp row =
      (WQ *ᵥ (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp +
          (stackedB A B N * θ.1 + stackedG A G N) *ᵥ (stackSeq w).ofLp) +
        WR *ᵥ (θ.1 *ᵥ (stackSeq w).ofLp + θ.2.ofLp)) row := by
    have hHx : costMatrixHx (m := m) A Q P N = WQ * stackedA A N := costMatrixHx_def A Q P N
    have hHu : costMatrixHu A B Q R P N = WQ * stackedB A B N + WR := costMatrixHu_def A B Q R P N
    have hHw : costMatrixHw (m := m) A G Q P N = WQ * stackedG A G N := costMatrixHw_def A G Q P N
    simp only [z, PiLp.add_apply, Matrix.toLpLin_apply, hHx, hHu, hHw, Matrix.add_mul,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply]
    ring
  have hs (k c) := (openLoopState_eq_stacked A B G x θ w k c).symm
  have hi (k : Fin N) (c : Fin m) :
      (θ.1 *ᵥ (stackSeq w).ofLp + θ.2.ofLp) (k, c) = (policyInput θ w k).ofLp c := by
    have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (k, c)) (stackSeq_policyInput θ w)
    rw [stackSeq_apply] at hsp; exact hsp.symm
  have hrow (row : CostOutIdx N n m) : z.ofLp row = match row with
      | Sum.inl (Sum.inl (j, r)) => ((CFC.sqrt Q).toEuclideanLin
          (openLoopState A B G x (policyInput θ w) w j.castSucc)).ofLp r
      | Sum.inl (Sum.inr (j, r)) => ((CFC.sqrt R).toEuclideanLin (policyInput θ w j)).ofLp r
      | Sum.inr r => ((CFC.sqrt P).toEuclideanLin
          (openLoopState A B G x (policyInput θ w) w (Fin.last N))).ofLp r := by
    rcases row with ⟨j, r⟩ | ⟨j, r⟩ | r <;>
      simp [hz_row, Matrix.mulVec_apply, dotProduct, Fintype.sum_prod_type_right,
        Matrix.toLpLin_apply, WQ, WR, hs, hi]
  change paramHorizonCost A B G Q R P x θ w = ‖z‖ ^ 2
  rw [paramHorizonCost_def, detHorizonCost_def, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fintype.sum_prod_type, hrow,
    stageCost_def, terminalCost_def, quadForm_eq_sum_sq_cfcSqrt hQ,
    quadForm_eq_sum_sq_cfcSqrt hR, quadForm_eq_sum_sq_cfcSqrt hP, Finset.sum_add_distrib]

private lemma stackSeq_add {N d : ℕ} (w₁ w₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackSeq (w₁ + w₂) = stackSeq w₁ + stackSeq w₂ := by ext ⟨k, i⟩; simp [stackSeq_apply]

private lemma stackSeq_smul {N d : ℕ} (c : ℝ) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    stackSeq (c • w) = c • stackSeq w := by ext ⟨k, i⟩; simp [stackSeq_apply]

private noncomputable def stackSeqCLM (N q : ℕ) : (Fin N → DistSpace q) →L[ℝ] StackedDist N q :=
  LinearMap.toContinuousLinearMap
    { toFun := stackSeq, map_add' := stackSeq_add, map_smul' := stackSeq_smul }

private lemma frobenius_norm_sq_eq_trace {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma frobenius_norm_le_of_entry_le {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α β ℝ} {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ Real.sqrt (Fintype.card α * Fintype.card β) * C := by
  have hsq : ‖M‖ ^ 2 ≤ (Real.sqrt (Fintype.card α * Fintype.card β) * C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), frobenius_norm_sq_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun j _ ↦ by
      simpa [← sq, sq_abs] using sq_le_sq'
        (by linarith [abs_nonneg (M i j), hM i j]) (hM i j)).trans_eq
      (by simp [Finset.sum_const]; ring)
  nlinarith [norm_nonneg M, mul_nonneg (Real.sqrt_nonneg (Fintype.card α * Fintype.card β)) hC]

/-- Expectation identity `\eqref{eq:L_obj}` (`paper.tex:302-307`) relating $\mathbb{E}_\mu[J]$ to
$L(x, \theta, \mathbf{\Sigma})$ for any zero-mean finite-second-moment disturbance measure. -/
theorem integral_paramHorizonCost_eq_expectedCostL {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hcost : PosSemidefCost Q R P) (x : StateSpace n) (θ : PolicyParam N m q)
    {μ : Measure (Fin N → DistSpace q)} [IsProbabilityMeasure μ]
    (hmean : ∀ k, Integrable (fun w ↦ w k) μ ∧ ∫ w, w k ∂μ = 0)
    (hlp : ∀ k, MemLp (fun w ↦ w k) 2 μ) :
    let bfSigma : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ :=
      Matrix.of fun (i, r) (j, c) ↦ ∫ w, (w i).ofLp r * (w j).ofLp c ∂μ
    Integrable (paramHorizonCost A B G Q R P x θ) μ ∧
      ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ = expectedCostL A B G Q R P x θ bfSigma := by
  intro bfSigma
  let a := (costMatrixHx (m := m) A Q P N).toEuclideanLin x +
    (costMatrixHu A B Q R P N).toEuclideanLin θ.2
  let M := costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N
  let LM := M.toEuclideanLin.toContinuousLinearMap
  let X : (Fin N → DistSpace q) → StackedDist N q := stackSeqCLM N q
  have hX_mem : MemLp X 2 μ := by
    let ιk (k : Fin N) := (stackSeqCLM N q).comp
      (LinearMap.single ℝ (fun _ : Fin N ↦ DistSpace q) k).toContinuousLinearMap
    rw [show X = fun w ↦ ∑ k : Fin N, ιk k (w k) by
      ext w ⟨j, c⟩
      rw [show (∑ k : Fin N, ιk k (w k)).ofLp (j, c) = ∑ k : Fin N, (ιk k (w k)).ofLp (j, c)
        from by simp]
      simp only [X, ιk, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearMap.single_apply, stackSeqCLM, LinearMap.coe_mk, AddHom.coe_mk, stackSeq_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_eq_zero (fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]), add_zero]; simp]
    exact memLp_finsetSum Finset.univ fun k _ ↦ (ιk k).comp_memLp' (hlp k)
  have hX_int := hX_mem.integrable one_le_two
  have hX_mean : ∫ w, X w ∂μ = 0 := by
    ext ⟨k, r⟩; change (EuclideanSpace.proj (𝕜 := ℝ) (k, r)) (∫ w, X w ∂μ) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) (k, r)).integral_comp_comm hX_int,
      show (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) (k, r)) (X w)) =
        fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) r) (w k) by ext w; simp [X, stackSeqCLM],
      (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm (hmean k).1, (hmean k).2, map_zero]
  let Y := LM ∘ X
  have hY_mem : MemLp Y 2 μ := LM.comp_memLp' hX_mem
  have hY_int : Integrable Y μ := hY_mem.integrable one_le_two
  have hpt : paramHorizonCost A B G Q R P x θ = fun w ↦ ‖a‖ ^ 2 + 2 * ⟪a, Y w⟫_ℝ + ‖Y w‖ ^ 2 := by
    ext w; rw [paramHorizonCost_eq_norm_sq hcost]; exact norm_add_sq_real a _
  refine ⟨by rw [hpt]; exact ((integrable_const (‖a‖ ^ 2)).add
    ((hY_int.const_inner a).const_mul 2)).add hY_mem.norm.integrable_sq, ?_⟩
  have hcross_int : ∫ w, 2 * ⟪a, Y w⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, integral_inner hY_int,
      show (∫ w, Y w ∂μ) = LM (∫ w, X w ∂μ) from LM.integral_comp_comm hX_int, hX_mean, map_zero,
      inner_zero_right, mul_zero]
  have hquad_pt (w : Fin N → DistSpace q) :
      ‖Y w‖ ^ 2 = ⟪(Mᵀ * M).toEuclideanLin (X w - ∫ w', X w' ∂μ), X w - ∫ w', X w' ∂μ⟫_ℝ := by
    rw [hX_mean, sub_zero, ← real_inner_self_eq_norm_sq]
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
    simp only [conjTranspose_eq_transpose_of_trivial] at h1
    change ⟪M.toEuclideanLin (X w), M.toEuclideanLin (X w)⟫_ℝ = _
    rw [← LinearMap.adjoint_inner_right M.toEuclideanLin,
      show M.toEuclideanLin.adjoint (M.toEuclideanLin (X w)) = (Mᵀ * M).toEuclideanLin (X w) by
        rw [← h1]; ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], real_inner_comm]
  have hcov : TauCeti.covMatrix (μ.map X) = bfSigma := by
    ext ⟨i, r⟩ ⟨j, c⟩
    rw [TauCeti.covMatrix_apply]; simp only [bfSigma, Matrix.of_apply, covariance]
    have hX_meas := hX_mem.aestronglyMeasurable.aemeasurable
    have hcoord (p : Fin N × Fin q) : ∫ z : StackedDist N q, z.ofLp p ∂(μ.map X) = 0 := by
      rw [integral_map hX_meas (by fun_prop)]
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) p).integral_comp_comm hX_int
      rwa [hX_mean, map_zero] at hc
    simp_rw [hcoord, sub_zero]; rw [integral_map hX_meas (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [X, stackSeqCLM, stackSeq_apply])
  rw [hpt]; dsimp only
  rw [integral_add (f := fun w ↦ ‖a‖ ^ 2 + 2 * ⟪a, Y w⟫_ℝ)
      ((integrable_const (‖a‖ ^ 2)).add ((hY_int.const_inner a).const_mul 2))
      hY_mem.norm.integrable_sq,
    integral_add (f := fun _ ↦ ‖a‖ ^ 2) (integrable_const (‖a‖ ^ 2))
      ((hY_int.const_inner a).const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hcross_int, add_zero,
    show ∫ w, ‖Y w‖ ^ 2 ∂μ = (Mᵀ * M * bfSigma).trace by
      simp_rw [hquad_pt]
      rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hX_mem,
        hcov],
    expectedCostL_def]

end StackedAndCost

/-! ### 2. Gelbrich Horizon Set Properties and DRO Equivalence -/

section GelbrichHorizonAndDRO

/-- When $0 \in \mathbb{W}$, the deterministic zero parameter $(0, 0)$ lies in $\mathcal{D}$. -/
theorem zero_mem_compatibleAmbiguityParams {q : ℕ} {W : Set (DistSpace q)}
    (h0 : (0 : DistSpace q) ∈ W) :
    ((0 : ℝ), (0 : Matrix (Fin q) (Fin q) ℝ)) ∈ compatibleAmbiguityParams W := by
  rw [mem_compatibleAmbiguityParams_iff]
  refine ⟨le_refl 0, Matrix.PosSemidef.zero, fun S hS ↦ ?_⟩
  rw [Optimization.gelbrichCovBall_zero_eq_singleton Matrix.PosSemidef.zero,
    Set.mem_singleton_iff] at hS; subst hS
  refine ⟨Measure.dirac 0, (mem_zeroMeanMeasures_iff).mpr ⟨Measure.dirac.isProbabilityMeasure,
      by simp [h0], integrable_dirac' stronglyMeasurable_id (by simp), by simp⟩,
    (memLp_const (0 : DistSpace q)).ae_eq
      ((ae_dirac_iff (measurableSet_eq_fun measurable_const measurable_id)).mpr rfl),
    by ext i j; simp [secondMomentMatrix_apply]⟩

/-- For every $d = (\varepsilon, \widehat{\Sigma}) \in \mathcal{D}$, the zero-radius nominal pair
$(0, \widehat{\Sigma})$ also belongs to $\mathcal{D}$. -/
theorem zero_radius_mem_compatibleAmbiguityParams {q : ℕ} {W : Set (DistSpace q)}
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W) :
    ((0 : ℝ), d.2) ∈ compatibleAmbiguityParams W := by
  rw [mem_compatibleAmbiguityParams_iff] at hd ⊢; refine ⟨le_refl 0, hd.2.1, fun S hS ↦ ?_⟩
  rw [Optimization.gelbrichCovBall_zero_eq_singleton hd.2.1, Set.mem_singleton_iff] at hS; subst hS
  exact hd.2.2 d.2 (MeasureTheory.self_mem_gelbrichCovBall hd.2.1 hd.1)

private noncomputable def blockDiagCovCLM (N q : ℕ) :
    (Fin N → Matrix (Fin q) (Fin q) ℝ) →L[ℝ] Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := blockDiagCov
      map_add' := fun _ _ ↦ by
        ext ⟨i, r⟩ ⟨j, c⟩; simp only [blockDiagCov_apply, Matrix.add_apply, Pi.add_apply]
        split_ifs <;> ring
      map_smul' := fun _ _ ↦ by
        ext ⟨i, r⟩ ⟨j, c⟩; simp only [blockDiagCov_apply, Matrix.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

private lemma horizonGelbrichSet_eq_image {q : ℕ} (N : ℕ) (d : AmbiguityParam q) :
    horizonGelbrichSet N d =
      blockDiagCovCLM N q ''
        (Set.univ.pi fun _ : Fin N ↦ MeasureTheory.gelbrichCovBall d.2 d.1) := by
  ext bfS; simp only [mem_horizonGelbrichSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  exact ⟨fun ⟨S, hS, heq⟩ ↦ ⟨S, hS, heq.symm⟩, fun ⟨S, hS, heq⟩ ↦ ⟨S, hS, heq.symm⟩⟩

/-- Nonemptiness of the horizon Gelbrich set $\mathbb{B}_d^N$. -/
theorem nonempty_horizonGelbrichSet {q : ℕ} (N : ℕ) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hS : d.2.PosSemidef) : (horizonGelbrichSet N d).Nonempty :=
  horizonGelbrichSet_eq_image N d ▸
    Set.Nonempty.image _ ⟨fun _ ↦ d.2, fun _ _ ↦ MeasureTheory.self_mem_gelbrichCovBall hS hd1⟩

/-- Convexity of the horizon Gelbrich set $\mathbb{B}_d^N$. -/
theorem convex_horizonGelbrichSet {q : ℕ} (N : ℕ) {d : AmbiguityParam q}
    (hS : d.2.PosSemidef) : Convex ℝ (horizonGelbrichSet N d) :=
  horizonGelbrichSet_eq_image N d ▸
    (convex_pi fun _ _ ↦ MeasureTheory.convex_gelbrichCovBall hS d.1).linear_image
      (blockDiagCovCLM N q).toLinearMap

/-- Compactness of the horizon Gelbrich set $\mathbb{B}_d^N$. -/
theorem isCompact_horizonGelbrichSet {q : ℕ} (N : ℕ) {d : AmbiguityParam q}
    (hS : d.2.PosSemidef) : IsCompact (horizonGelbrichSet N d) :=
  horizonGelbrichSet_eq_image N d ▸
    (isCompact_univ_pi fun _ ↦ MeasureTheory.isCompact_gelbrichCovBall hS d.1).image
      (blockDiagCovCLM N q).continuous

private lemma integral_paramHorizonCost_of_indep_marginals {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} (hcost : PosSemidefCost Q R P) (x : StateSpace n)
    (θ : PolicyParam N m q) {μ : Measure (Fin N → DistSpace q)} [IsProbabilityMeasure μ]
    (hind : iIndepFun (fun (k : Fin N) (w : Fin N → DistSpace q) ↦ w k) μ)
    (hmarg : ∀ k : Fin N, μ.map (fun w ↦ w k) ∈ zeroMeanMeasures W ∧
      MemLp id 2 (μ.map (fun w ↦ w k))) :
    ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ =
      expectedCostL A B G Q R P x θ
        (blockDiagCov fun k ↦ secondMomentMatrix (μ.map (fun w ↦ w k))) := by
  have hm_ev (k : Fin N) : AEMeasurable (fun w : Fin N → DistSpace q ↦ w k) μ :=
    (continuous_apply k).measurable.aemeasurable
  have hmean (k : Fin N) : Integrable (fun w ↦ w k) μ ∧ ∫ w, w k ∂μ = 0 := by
    have hzm := (mem_zeroMeanMeasures_iff).mp (hmarg k).1
    refine ⟨(integrable_map_measure aestronglyMeasurable_id (hm_ev k)).mp hzm.2.2.1, ?_⟩
    rw [show (∫ w, w k ∂μ) = ∫ w, id (w k) ∂μ from rfl,
      ← integral_map (hm_ev k) aestronglyMeasurable_id]; exact hzm.2.2.2
  have hmat : (Matrix.of fun (i, r) (j, c) ↦ ∫ w, (w i).ofLp r * (w j).ofLp c ∂μ) =
      blockDiagCov fun k ↦ secondMomentMatrix (μ.map (fun w ↦ w k)) := by
    ext ⟨i, r⟩ ⟨j, c⟩; simp only [Matrix.of_apply, blockDiagCov_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, secondMomentMatrix_apply]
      exact (MeasureTheory.integral_map (hm_ev i)
        (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.mul
          (EuclideanSpace.proj (𝕜 := ℝ) c).continuous).measurable).aestronglyMeasurable).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      have hij_ind : (fun w : Fin N → DistSpace q ↦ (w i).ofLp r) ⟂ᵢ[μ]
          (fun w : Fin N → DistSpace q ↦ (w j).ofLp c) :=
        (hind.indepFun hij).comp (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable
          (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable
      rw [hij_ind.integral_fun_mul_eq_mul_integral
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
          (continuous_apply i).measurable).aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.measurable.comp
          (continuous_apply j).measurable).aestronglyMeasurable]
      have hi0 := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm (hmean i).1
      rw [(hmean i).2, map_zero] at hi0; change (∫ w, (w i).ofLp r ∂μ) * _ = 0
      rw [show (∫ w, (w i).ofLp r ∂μ) = ∫ w, (EuclideanSpace.proj (𝕜 := ℝ) r) (w i) ∂μ from rfl,
        hi0, zero_mul]
  rw [(integral_paramHorizonCost_eq_expectedCostL (A := A) (B := B) (G := G)
      hcost x θ hmean fun k ↦ (memLp_map_measure_iff aestronglyMeasurable_id
        (hm_ev k)).mp (hmarg k).2).2, hmat]

private lemma continuous_expectedCostL_cov {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : StateSpace n) (θ : PolicyParam N m q) : Continuous (expectedCostL A B G Q R P x θ) := by
  let Qmat := (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)ᵀ *
    (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N)
  let Ltr : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun bfS ↦ (Qmat * bfS).trace
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.trace_smul] }
  rw [show expectedCostL A B G Q R P x θ = fun bfS ↦
      ‖(costMatrixHx (m := m) A Q P N).toEuclideanLin x +
        (costMatrixHu A B Q R P N).toEuclideanLin θ.2‖ ^ 2 + Ltr bfS by
    ext bfS; rw [expectedCostL_def]; rfl]
  exact continuous_const.add Ltr.continuous_of_finiteDimensional

/-- Equivalence `\eqref{eq:V_d}` (`paper.tex:355-359`): for $d \in \mathcal{D}$, the worst-case
expected horizon cost over $\mathcal{P}_d^N$ equals $V_d(x, \theta) = \max_{\mathbf{\Sigma} \in
\mathbb{B}_d^N} L(x, \theta, \mathbf{\Sigma})$, and both maxima are attained. -/
theorem worstCaseCost_eq_sSup_horizonAmbiguitySet {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {G : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {W : Set (DistSpace q)} {d : AmbiguityParam q}
    (hcost : PosSemidefCost Q R P) (hd : d ∈ compatibleAmbiguityParams W)
    (x : StateSpace n) (θ : PolicyParam N m q) :
    (horizonAmbiguitySet W N d).Nonempty ∧
      (∃ bfS ∈ horizonGelbrichSet N d,
        IsMaxOn (expectedCostL A B G Q R P x θ) (horizonGelbrichSet N d) bfS ∧
        expectedCostL A B G Q R P x θ bfS = worstCaseCost A B G Q R P d x θ) ∧
      (∃ μ ∈ horizonAmbiguitySet W N d,
        IsMaxOn (fun ν ↦ ∫ w, paramHorizonCost A B G Q R P x θ w ∂ν)
          (horizonAmbiguitySet W N d) μ ∧
        (∫ w, paramHorizonCost A B G Q R P x θ w ∂μ) = worstCaseCost A B G Q R P d x θ) ∧
      worstCaseCost A B G Q R P d x θ =
        sSup ((fun μ ↦ ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ) ''
          horizonAmbiguitySet W N d) := by
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hB_ne := nonempty_horizonGelbrichSet N hd_mem.1 hd_mem.2.1
  have hB_comp := isCompact_horizonGelbrichSet N hd_mem.2.1
  have hcont_L := continuous_expectedCostL_cov A B G Q R P x θ
  obtain ⟨bfS_star, hbfS_mem, hbfS_max⟩ := hB_comp.exists_isMaxOn hB_ne hcont_L.continuousOn
  have hbfS_eq : expectedCostL A B G Q R P x θ bfS_star = worstCaseCost A B G Q R P d x θ := by
    rw [worstCaseCost_def]
    exact le_antisymm (le_csSup (hB_comp.image hcont_L).bddAbove ⟨bfS_star, hbfS_mem, rfl⟩)
      (csSup_le (hB_ne.image _) (by rintro _ ⟨bfS, hbfS, rfl⟩; exact hbfS_max hbfS))
  obtain ⟨μ_star, hμ_mem, hμ_eq⟩ : ∃ μ ∈ horizonAmbiguitySet W N d,
      ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ = expectedCostL A B G Q R P x θ bfS_star := by
    rcases (mem_horizonGelbrichSet_iff).mp hbfS_mem with ⟨S, hS_ball, rfl⟩
    choose ν hν_zm hν_lp hν_cov using fun k ↦ hd_mem.2.2 (S k) (hS_ball k)
    have : ∀ k : Fin N, IsProbabilityMeasure (ν k) :=
      fun k ↦ ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).1
    let μ := Measure.pi ν
    have hμ_supp : μ (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = 0 := by
      rw [show (Set.univ.pi fun _ : Fin N ↦ W)ᶜ = ⋃ k : Fin N, (Function.eval k) ⁻¹' Wᶜ by
        ext w; simp [Set.mem_pi]]
      refine measure_iUnion_null fun k ↦ ?_
      obtain ⟨T, hWT, hTm, hT0⟩ := exists_measurable_superset_of_null
        ((mem_zeroMeanMeasures_iff).mp (hν_zm k)).2.1
      exact measure_mono_null (Set.preimage_mono hWT)
        (by rwa [(measurePreserving_eval ν k).measure_preimage hTm.nullMeasurableSet])
    have hμ_indep := ProbabilityTheory.iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id
    refine ⟨μ, (mem_horizonAmbiguitySet_iff).mpr ⟨inferInstance, hμ_supp, hμ_indep, fun k ↦ by
      rw [(measurePreserving_eval ν k).map_eq, mem_gelbrichAmbiguitySet_iff]
      exact ⟨hν_zm k, hν_lp k, hν_cov k ▸ hS_ball k⟩⟩, ?_⟩
    rw [integral_paramHorizonCost_of_indep_marginals hcost x θ hμ_indep fun k ↦ by
        rw [(measurePreserving_eval ν k).map_eq]; exact ⟨hν_zm k, hν_lp k⟩,
      show (fun k ↦ secondMomentMatrix (μ.map (fun w ↦ w k))) = S from by
        ext k i j; rw [(measurePreserving_eval ν k).map_eq, hν_cov k]]
  have hμ_max : IsMaxOn (fun ν ↦ ∫ w, paramHorizonCost A B G Q R P x θ w ∂ν)
      (horizonAmbiguitySet W N d) μ_star := by
    intro ν hν; rcases (mem_horizonAmbiguitySet_iff).mp hν with ⟨_, _, hind, hmarg⟩
    change (∫ w, paramHorizonCost A B G Q R P x θ w ∂ν) ≤
      ∫ w, paramHorizonCost A B G Q R P x θ w ∂μ_star
    rw [hμ_eq, integral_paramHorizonCost_of_indep_marginals hcost x θ hind fun k ↦
      ⟨((mem_gelbrichAmbiguitySet_iff).mp (hmarg k)).1,
       ((mem_gelbrichAmbiguitySet_iff).mp (hmarg k)).2.1⟩]
    exact hbfS_max ((mem_horizonGelbrichSet_iff).mpr ⟨_, fun k ↦
      ((mem_gelbrichAmbiguitySet_iff).mp (hmarg k)).2.2, rfl⟩)
  refine ⟨⟨μ_star, hμ_mem⟩, ⟨bfS_star, hbfS_mem, hbfS_max, hbfS_eq⟩,
    ⟨μ_star, hμ_mem, hμ_max, hμ_eq.trans hbfS_eq⟩, ?_⟩
  rw [← hbfS_eq, ← hμ_eq]; exact le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨ν, hν, rfl⟩; exact hμ_max hν⟩ ⟨μ_star, hμ_mem, rfl⟩)
    (csSup_le ⟨_, ⟨μ_star, hμ_mem, rfl⟩⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact hμ_max hν))

end GelbrichHorizonAndDRO

/-! ### 3. Lemma 2.1: Compactness, Closedness, and Convexity of Feasible Policies and Sets -/

section LemmaCompact

variable {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) {U : Set (InputSpace m)} {W : Set (DistSpace q)}
  {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)}

private noncomputable def stateAffineOfDist (N : ℕ) (w : Fin N → DistSpace q) (k : Fin (N + 1)) :
    (StateSpace n × PolicyParam N m q) →ᴬ[ℝ] StateSpace n :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun p : StateSpace n × PolicyParam N m q ↦ WithLp.toLp 2 fun r : Fin n ↦
        (stackedA A N *ᵥ p.1.ofLp + stackedB A B N *ᵥ p.2.2.ofLp +
          (stackedB A B N * p.2.1) *ᵥ (stackSeq w).ofLp) (k, r)
      map_add' := fun _ _ ↦ by
        ext r; simp [Matrix.mulVec_add, Matrix.mul_add, Matrix.add_mulVec]; ring
      map_smul' := fun _ _ ↦ by
        ext r; simp [Matrix.mulVec_smul, Matrix.mul_smul, Matrix.smul_mulVec]; ring
    }).toContinuousAffineMap + ContinuousAffineMap.const ℝ (StateSpace n × PolicyParam N m q)
      (WithLp.toLp 2 fun r : Fin n ↦ (stackedG A G N *ᵥ (stackSeq w).ofLp) (k, r))

private lemma stateAffineOfDist_apply (N : ℕ) (w : Fin N → DistSpace q) (k : Fin (N + 1))
    (p : StateSpace n × PolicyParam N m q) :
    stateAffineOfDist A B G N w k p = openLoopState A B G p.1 (policyInput p.2 w) w k := by
  ext r; rw [openLoopState_eq_stacked]; simp [stateAffineOfDist, Matrix.add_mulVec]; ring

private noncomputable def inputAffineOfDist (N : ℕ) (w : Fin N → DistSpace q) (k : Fin N) :
    (StateSpace n × PolicyParam N m q) →ᴬ[ℝ] InputSpace m :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun p : StateSpace n × PolicyParam N m q ↦
        unstackSeq (p.2.1.toEuclideanLin (stackSeq w) + p.2.2) k
      map_add' := fun _ _ ↦ by ext r; simp [unstackSeq_apply, Matrix.toLpLin_apply]; ring
      map_smul' := fun _ _ ↦ by ext r; simp [unstackSeq_apply, Matrix.toLpLin_apply]; ring
    }).toContinuousAffineMap

private lemma inputAffineOfDist_apply (N : ℕ) (w : Fin N → DistSpace q) (k : Fin N)
    (p : StateSpace n × PolicyParam N m q) :
    inputAffineOfDist (n := n) N w k p = policyInput p.2 w k := by
  ext r
  have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (k, r)) (stackSeq_policyInput p.2 w)
  rw [stackSeq_apply] at hsp; simpa [inputAffineOfDist, unstackSeq_apply] using hsp.symm

private lemma jointFeasibleSet_eq_iInter :
    jointFeasibleSet A B G Z Xf W N =
      (Prod.snd ⁻¹' causalPolicySpace N m q) ∩
        ⋂ (w : {w : Fin N → DistSpace q // ∀ k, w k ∈ W}),
          ((⋂ k : Fin N, (ContinuousAffineMap.prod (stateAffineOfDist A B G N w.1 k.castSucc)
              (inputAffineOfDist N w.1 k)) ⁻¹' Z) ∩
            (stateAffineOfDist A B G N w.1 (Fin.last N) ⁻¹' Xf)) := by
  ext ⟨x, θ⟩
  simp [mem_jointFeasibleSet_iff, mem_feasiblePolicies_iff, stateAffineOfDist_apply,
    inputAffineOfDist_apply]

private lemma isClosed_causalPolicySpace (N m q : ℕ) : IsClosed (causalPolicySpace N m q) := by
  rw [show causalPolicySpace N m q = ⋂ (i : Fin N) (j : Fin N) (r : Fin m) (c : Fin q),
      {θ : PolicyParam N m q | i ≤ j → θ.1 (i, r) (j, c) = 0} by
    ext θ; simp only [mem_causalPolicySpace_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i j r c hij ↦ h i j hij r c, fun h i j hij r c ↦ h i j r c hij⟩]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun r ↦
    isClosed_iInter fun c ↦ ?_
  by_cases hij : i ≤ j
  · simpa [hij, Set.preimage] using isClosed_singleton.preimage (by fun_prop : Continuous
      fun θ : PolicyParam N m q ↦ θ.1 (i, r) (j, c))
  · simp [hij]

private lemma convex_causalPolicySpace (N m q : ℕ) : Convex ℝ (causalPolicySpace N m q) := by
  intro θ₁ h₁ θ₂ h₂ a b _ _ _; rw [mem_causalPolicySpace_iff] at h₁ h₂ ⊢
  intro i j hij r c; simp [h₁ i j hij r c, h₂ i j hij r c]

/-- Uniform compact superset bound for all robustly feasible causal policies $\Pi(x)$
(`paper.tex:1195-1208`). -/
theorem exists_compact_superset_feasiblePolicies (hreg : DynamicsRegularities U W Z Xf) :
    ∃ K : Set (PolicyParam N m q), IsCompact K ∧
      ∀ x : StateSpace n, feasiblePolicies A B G Z Xf W N x ⊆ K := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨hZU, _, _, h0U, hU_bdd, _, _, h0W, _, h0W_int, _, _, _, _, _, _⟩
  obtain ⟨b, hb_mem⟩ := hU_bdd.subset_closedBall (0 : InputSpace m)
  have hb0 : 0 ≤ b := by simpa using hb_mem h0U
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0W_int)
  let δ' := δ / 2; have hδ' : 0 < δ' := half_pos hδ_pos
  have hδ'_ball : Metric.closedBall (0 : DistSpace q) δ' ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  refine ⟨Metric.closedBall 0 (max (Real.sqrt (N * m) * b)
    (Real.sqrt ((N * m) * (N * q)) * (2 * b / δ'))), isCompact_closedBall _ _, fun x θ hθ ↦ ?_⟩
  rcases (mem_feasiblePolicies_iff).mp hθ with ⟨_, hfor⟩
  have hu_mem (w) (hw : ∀ k, w k ∈ W) (k : Fin N) : policyInput θ w k ∈ U :=
    (Set.mem_prod.mp (hZU ((hfor w hw).1 k))).2
  have hv_mem (k : Fin N) : unstackSeq θ.2 k ∈ U := by
    have hsp : policyInput θ (fun _ ↦ 0) k = unstackSeq θ.2 k := by
      ext r; have h1 := congrArg (fun v : StackedInput N m ↦ v.ofLp (k, r))
        (stackSeq_policyInput θ (fun _ ↦ 0))
      rw [stackSeq_apply, show stackSeq (fun _ : Fin N ↦ (0 : DistSpace q)) = 0 by
        ext ⟨j, c⟩; simp [stackSeq_apply], map_zero, zero_add] at h1
      simpa [unstackSeq_apply] using h1
    exact hsp ▸ hu_mem (fun _ ↦ 0) (fun _ ↦ h0W) k
  have hv_norm : ‖θ.2‖ ≤ Real.sqrt (N * m) * b := by
    have hc (k : Fin N) (r : Fin m) : |θ.2.ofLp (k, r)| ≤ b := by
      have hk := hb_mem (hv_mem k); rw [Metric.mem_closedBall, dist_zero_right] at hk
      simpa [unstackSeq_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le _ r).trans hk
    have hsq : ‖θ.2‖ ^ 2 ≤ (Real.sqrt (N * m) * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum (g := fun _ ↦ b ^ 2) fun ⟨k, r⟩ _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq'
          (by linarith [abs_nonneg (θ.2.ofLp (k, r)), hc k r]) (hc k r)).trans_eq
        (by simp [Finset.sum_const, Fintype.card_prod])
    nlinarith [norm_nonneg θ.2, mul_nonneg (Real.sqrt_nonneg (N * m)) hb0]
  have hM_entry (i : Fin N) (r : Fin m) (j : Fin N) (c : Fin q) :
      |θ.1 (i, r) (j, c)| ≤ 2 * b / δ' := by
    let w : Fin N → DistSpace q := fun k ↦ if k = j then δ' • EuclideanSpace.single c 1 else 0
    have hwW (k : Fin N) : w k ∈ W := hδ'_ball <| by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp only [w]; split_ifs
      · simp [norm_smul, Real.norm_of_nonneg hδ'.le, EuclideanSpace.single, PiLp.norm_single]
      · simpa using hδ'.le
    have hui := hb_mem (hu_mem w hwW i); have hvi := hb_mem (hv_mem i)
    rw [Metric.mem_closedBall, dist_zero_right] at hui hvi
    have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (i, r)) (stackSeq_policyInput θ w)
    simp only [stackSeq_apply, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec_apply,
      dotProduct, Fintype.sum_prod_type, Matrix.row_apply] at hsp
    have hsum : ∑ k : Fin N, ∑ c' : Fin q, θ.1 (i, r) (k, c') * (w k).ofLp c' =
        δ' * θ.1 (i, r) (j, c) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero (fun k hk ↦
        Finset.sum_eq_zero fun c' _ ↦ by simp [w, (Finset.mem_erase.mp hk).1]), add_zero]
      have hj_e (c' : Fin q) : (w j).ofLp c' = if c' = c then δ' else 0 := by
        simp only [w, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
          PiLp.single_apply]; split_ifs <;> ring
      simp_rw [hj_e, mul_ite, mul_zero]; simp [Finset.sum_ite_eq', mul_comm]
    have hle : |δ' * θ.1 (i, r) (j, c)| ≤ 2 * b := by
      have h1 := PiLp.norm_apply_le (policyInput θ w i - unstackSeq θ.2 i) r
      rw [PiLp.sub_apply, unstackSeq_apply, hsp, hsum, add_sub_cancel_right,
        Real.norm_eq_abs] at h1
      exact h1.trans ((norm_sub_le _ _).trans (by linarith))
    rw [abs_mul, abs_of_pos hδ'] at hle; exact (le_div_iff₀ hδ').2 (by linarith)
  rw [Metric.mem_closedBall, dist_zero_right]
  refine max_le (le_trans ?_ (le_max_right _ _)) (hv_norm.trans (le_max_left _ _))
  simpa [Fintype.card_prod, Nat.cast_mul] using frobenius_norm_le_of_entry_le
    (M := θ.1) (by positivity) fun ⟨i, r⟩ ⟨j, c⟩ ↦ hM_entry i r j c

/-- Joint state-policy feasible set $\mathcal{Z}$ is closed under Assumption 2.1(ii). -/
theorem isClosed_jointFeasibleSet (hreg : DynamicsRegularities U W Z Xf) :
    IsClosed (jointFeasibleSet A B G Z Xf W N) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, _, _, _, hZ_cl, _, _, hXf_cl, _, _⟩
  rw [jointFeasibleSet_eq_iInter]
  exact ((isClosed_causalPolicySpace N m q).preimage continuous_snd).inter (isClosed_iInter fun _ ↦
    (isClosed_iInter fun _ ↦ hZ_cl.preimage (ContinuousAffineMap.continuous _)).inter
      (hXf_cl.preimage (ContinuousAffineMap.continuous _)))

/-- Joint state-policy feasible set $\mathcal{Z}$ is convex under Assumption 2.1(ii). -/
theorem convex_jointFeasibleSet (hreg : DynamicsRegularities U W Z Xf) :
    Convex ℝ (jointFeasibleSet A B G Z Xf W N) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hZ_cv, _, _, hXf_cv, _⟩
  rw [jointFeasibleSet_eq_iInter]
  exact ((convex_causalPolicySpace N m q).linear_preimage (LinearMap.snd ℝ _ _)).inter
    (convex_iInter fun _ ↦ (convex_iInter fun _ ↦ hZ_cv.affine_preimage _).inter
      (hXf_cv.affine_preimage _))

/-- Compactness of $\Pi(x)$ for every $x \in \mathbb{R}^n$ under Assumption 2.1(ii). -/
theorem isCompact_feasiblePolicies (hreg : DynamicsRegularities U W Z Xf) (x : StateSpace n) :
    IsCompact (feasiblePolicies A B G Z Xf W N x) := by
  obtain ⟨K, hK_comp, hK_sub⟩ := exists_compact_superset_feasiblePolicies A B G hreg
  refine hK_comp.of_isClosed_subset ?_ (hK_sub x)
  rw [show feasiblePolicies A B G Z Xf W N x = (fun θ ↦ (x, θ)) ⁻¹'
    jointFeasibleSet A B G Z Xf W N by ext θ; simp [mem_jointFeasibleSet_iff]]
  exact (isClosed_jointFeasibleSet A B G hreg).preimage (continuous_const.prodMk continuous_id')

/-- Convexity of $\Pi(x)$ for every $x \in \mathbb{R}^n$ under Assumption 2.1(ii). -/
theorem convex_feasiblePolicies (hreg : DynamicsRegularities U W Z Xf) (x : StateSpace n) :
    Convex ℝ (feasiblePolicies A B G Z Xf W N x) := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  have hmem := (convex_jointFeasibleSet A B G hreg) ((mem_jointFeasibleSet_iff (p := (x, θ₁))).mpr
    h₁) ((mem_jointFeasibleSet_iff (p := (x, θ₂))).mpr h₂) ha hb hab
  rwa [show a • (x, θ₁) + b • (x, θ₂) = (x, a • θ₁ + b • θ₂) by
    ext <;> simp [← add_smul, hab], mem_jointFeasibleSet_iff] at hmem

/-- Closedness of the state feasible set $\mathcal{X}$ under Assumption 2.1(ii). -/
theorem isClosed_feasibleSet (hreg : DynamicsRegularities U W Z Xf) :
    IsClosed (feasibleSet A B G Z Xf W N) := by
  obtain ⟨K, hK_comp, hK_sub⟩ := exists_compact_superset_feasiblePolicies A B G hreg
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  rw [← show Prod.fst '' ((fun p : StateSpace n × K ↦ (p.1, p.2.1)) ⁻¹'
      jointFeasibleSet A B G Z Xf W N) = feasibleSet A B G Z Xf W N by
    ext x; simp only [Set.mem_image, Set.mem_preimage, mem_jointFeasibleSet_iff,
      mem_feasibleSet_iff]
    exact ⟨fun ⟨⟨_, θ, _⟩, hθ, hx⟩ ↦ ⟨θ, hx ▸ hθ⟩, fun ⟨θ, hθ⟩ ↦ ⟨(x, ⟨θ, hK_sub x hθ⟩), hθ, rfl⟩⟩]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_jointFeasibleSet A B G hreg).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- Convexity of the state feasible set $\mathcal{X}$ under Assumption 2.1(ii). -/
theorem convex_feasibleSet (hreg : DynamicsRegularities U W Z Xf) :
    Convex ℝ (feasibleSet A B G Z Xf W N) := by
  rw [show feasibleSet A B G Z Xf W N = Prod.fst '' jointFeasibleSet A B G Z Xf W N by
    ext x; simp [mem_feasibleSet_iff, mem_jointFeasibleSet_iff, Set.Nonempty]]
  exact (convex_jointFeasibleSet A B G hreg).linear_image (LinearMap.fst ℝ _ _)

/-- Component form of Lemma 2.1 for $\Pi(x)$ (`\label{lem:compact}`). -/
theorem isCompact_and_convex_feasiblePolicies (hreg : DynamicsRegularities U W Z Xf) :
    ∀ x ∈ feasibleSet A B G Z Xf W N, IsCompact (feasiblePolicies A B G Z Xf W N x) ∧
      Convex ℝ (feasiblePolicies A B G Z Xf W N x) :=
  fun x _ ↦ ⟨isCompact_feasiblePolicies A B G hreg x, convex_feasiblePolicies A B G hreg x⟩

/-- Component form of Lemma 2.1 for $\mathcal{X}$ (`\label{lem:compact}`). -/
theorem isClosed_and_convex_feasibleSet (hreg : DynamicsRegularities U W Z Xf) :
    IsClosed (feasibleSet A B G Z Xf W N) ∧ Convex ℝ (feasibleSet A B G Z Xf W N) :=
  ⟨isClosed_feasibleSet A B G hreg, convex_feasibleSet A B G hreg⟩

/-- Lemma 2.1 (`\label{lem:compact}`, `paper.tex:275-277`): under Assumption 2.1(ii), $\Pi(x)$ is
compact and convex for all $x \in \mathcal{X}$ and $\mathcal{X}$ is closed and convex. -/
theorem lemma_compact (hreg : DynamicsRegularities U W Z Xf) :
    (∀ x ∈ feasibleSet A B G Z Xf W N, IsCompact (feasiblePolicies A B G Z Xf W N x) ∧
      Convex ℝ (feasiblePolicies A B G Z Xf W N x)) ∧
    IsClosed (feasibleSet A B G Z Xf W N) ∧ Convex ℝ (feasibleSet A B G Z Xf W N) :=
  ⟨isCompact_and_convex_feasiblePolicies A B G hreg, isClosed_and_convex_feasibleSet A B G hreg⟩

end LemmaCompact

/-! ### 4. Lemma A.1: Boundedness of Compatible Ambiguity Parameters -/

section LemmaCalD

/-- Lemma A.1 (`\label{lem:calD}`, `paper.tex:1211-1213`): if $\mathbb{W} \subseteq \mathbb{R}^q$
($q \ge 1$) is bounded, then the compatible ambiguity parameter set $\mathcal{D}$ is bounded. -/
theorem isBounded_compatibleAmbiguityParams {q : ℕ} (hq : 1 ≤ q) {W : Set (DistSpace q)}
    (hW : Bornology.IsBounded W) : Bornology.IsBounded (compatibleAmbiguityParams W) := by
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  by_cases hW_ne : W.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hW_ne; obtain ⟨R, hR⟩ := hW.subset_closedBall (0 : DistSpace q)
    have hR0 : 0 ≤ R := (norm_nonneg w₀).trans (by simpa using hR hw₀)
    have hcov_bound : ∀ {μ : Measure (DistSpace q)}, μ ∈ zeroMeanMeasures W → MemLp id 2 μ →
        (∀ i j : Fin q, |secondMomentMatrix μ i j| ≤ R ^ 2) ∧
          (secondMomentMatrix μ).trace ≤ R ^ 2 := by
      intro μ hμ_zm hμ_lp; rcases (mem_zeroMeanMeasures_iff).mp hμ_zm with ⟨_, hsupp, _, _⟩
      have hae : ∀ᵐ w ∂μ, ‖w‖ ≤ R := (ae_iff.mpr hsupp).mono fun w hw ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
      refine ⟨fun i j ↦ ?_, ?_⟩
      · rw [secondMomentMatrix_apply]
        refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const (R ^ 2)) (hae.mono fun w hw ↦ by
            dsimp only; rw [abs_mul, sq R]; exact mul_le_mul
              (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w i).trans hw)
              (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w j).trans hw)
              (abs_nonneg _) hR0)).trans_eq (by simp [probReal_univ]))
      · simp only [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply]
        have hcsq (i : Fin q) : Integrable (fun w : DistSpace q ↦ w.ofLp i * w.ofLp i) μ :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ_lp).integrable_mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ_lp)
        rw [← integral_finsetSum _ fun i _ ↦ hcsq i]
        refine (integral_mono_of_nonneg (ae_of_all _ fun w ↦ Finset.sum_nonneg fun i _ ↦
            mul_self_nonneg (w.ofLp i)) (integrable_const (R ^ 2)) (hae.mono fun w hw ↦ by
          calc ∑ i : Fin q, w.ofLp i * w.ofLp i
              = ‖w‖ ^ 2 := by simp_rw [← sq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
            _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2)).trans_eq
          (by simp [probReal_univ])
    refine (Metric.isBounded_closedBall : Bornology.IsBounded
        (Metric.closedBall (0 : AmbiguityParam q) (max R (q * R ^ 2)))).subset fun d hd ↦ ?_
    rcases (mem_compatibleAmbiguityParams_iff).mp hd with ⟨hd1, hd2, hreal⟩
    obtain ⟨S, hS_ball, hS_tr⟩ := Optimization.exists_mem_gelbrichCovBall_trace_ge hd1 hd2
    obtain ⟨μS, hμS_zm, hμS_lp, hμS_eq⟩ := hreal S hS_ball
    obtain ⟨μ0, hμ0_zm, hμ0_lp, hμ0_eq⟩ :=
      hreal d.2 (MeasureTheory.self_mem_gelbrichCovBall hd2 hd1)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine max_le ((Real.norm_of_nonneg hd1).symm ▸ (by nlinarith [hS_tr.trans (hμS_eq ▸
        (hcov_bound hμS_zm hμS_lp).2)] : d.1 ≤ R).trans (le_max_left _ _)) (le_trans (by
      simpa [Fintype.card_fin, Real.sqrt_mul_self (Nat.cast_nonneg q)] using
        frobenius_norm_le_of_entry_le (M := d.2) (sq_nonneg R)
          fun i j ↦ hμ0_eq ▸ (hcov_bound hμ0_zm hμ0_lp).1 i j) (le_max_right _ _))
  · rw [show compatibleAmbiguityParams W = ∅ by
      ext d; simp only [Set.mem_empty_iff_false, iff_false, mem_compatibleAmbiguityParams_iff]
      rintro ⟨hd1, hd2, hreal⟩
      obtain ⟨μ, hμ_zm, _, _⟩ := hreal d.2 (MeasureTheory.self_mem_gelbrichCovBall hd2 hd1)
      rcases (mem_zeroMeanMeasures_iff).mp hμ_zm with ⟨_, hsupp, _, _⟩
      rw [show Wᶜ = Set.univ by ext w; simp [Set.not_nonempty_iff_eq_empty.mp hW_ne],
        measure_univ] at hsupp; exact one_ne_zero hsupp]
    exact Bornology.isBounded_empty

end LemmaCalD

/-! ### 5. Proposition C.1, Measurable Selection, and Corollary C.2 -/

section PropExistAndContV

private lemma convexOn_expectedCostL {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfS.PosSemidef) :
    ConvexOn ℝ Set.univ
      (fun p : StateSpace n × PolicyParam N m q ↦ expectedCostL A B G Q R P p.1 p.2 bfS) := by
  let Hx := costMatrixHx (m := m) A Q P N; let Hu := costMatrixHu A B Q R P N
  let Hw := costMatrixHw (m := m) A G Q P N; let S_half := CFC.sqrt bfS
  let L₁ : (StateSpace n × PolicyParam N m q) →L[ℝ] EuclideanSpace ℝ (CostOutIdx N n m) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ Hx.toEuclideanLin p.1 + Hu.toEuclideanLin p.2.2
        map_add' := fun _ _ ↦ by simp [map_add]; abel
        map_smul' := fun _ _ ↦ by simp [map_smul, smul_add] }
  have hS_symm : S_halfᵀ = S_half := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg bfS)).isHermitian.eq
  let L₂S : (StateSpace n × PolicyParam N m q) →L[ℝ]
      Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (Hu * p.2.1) * S_half
      map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  rw [show (fun p : StateSpace n × PolicyParam N m q ↦ expectedCostL A B G Q R P p.1 p.2 bfS) =
      (fun p ↦ ‖L₁ p‖ ^ 2) + fun p ↦ ‖L₂S p + Hw * S_half‖ ^ 2 by
    ext p; simp only [Pi.add_apply, expectedCostL_def]; congr 1
    let M : Matrix (CostOutIdx N n m) (Fin N × Fin q) ℝ := Hu * p.2.1 + Hw
    rw [show L₂S p + Hw * S_half = M * S_half by simp [M, L₂S, Matrix.add_mul],
      frobenius_norm_sq_eq_trace, transpose_mul, hS_symm,
      ← CFC.sqrt_mul_sqrt_self bfS (Matrix.nonneg_iff_posSemidef.mpr hbfS)]
    calc (Mᵀ * M * (S_half * S_half)).trace
        = (S_half * (Mᵀ * M * S_half)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (S_half * Mᵀ * (M * S_half)).trace := by simp only [Matrix.mul_assoc]]
  exact ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).comp_linearMap L₁.toLinearMap).add
    ((convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).comp_affineMap
      (L₂S.toLinearMap.toAffineMap + AffineMap.const ℝ _ (Hw * S_half)))

section ExplicitCostMatrix

variable {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (P : Matrix (Fin n) (Fin n) ℝ)

/-- Joint convexity of $(x, \theta) \mapsto V_d(x, \theta)$ (`paper.tex:1270, 1274`). -/
theorem convexOn_worstCaseCost {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    ConvexOn ℝ Set.univ (fun p : StateSpace n × PolicyParam N m q ↦
      worstCaseCost A B G Q R P d p.1 p.2) := by
  rw [show (fun p : StateSpace n × PolicyParam N m q ↦ worstCaseCost A B G Q R P d p.1 p.2) =
      Optimization.supEnvelope (horizonGelbrichSet N d)
        (fun bfS p ↦ expectedCostL A B G Q R P p.1 p.2 bfS) by
    ext p; rw [worstCaseCost_def, Optimization.supEnvelope_def]]
  refine Optimization.convexOn_supEnvelope convex_univ (nonempty_horizonGelbrichSet N hd1 hd2)
    (isCompact_horizonGelbrichSet N hd2) ?_ fun p _ ↦
    (continuous_expectedCostL_cov A B G Q R P p.1 p.2).continuousOn
  intro bfS hbfS; rcases (mem_horizonGelbrichSet_iff).mp hbfS with ⟨S, hS, rfl⟩
  refine convexOn_expectedCostL A B G Q R P
    ((Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v ↦ ?_⟩)
  · ext ⟨i, r⟩ ⟨j, c⟩; simp only [conjTranspose_apply, star_trivial, blockDiagCov_apply]
    by_cases hji : j = i
    · subst hji; simpa [star_trivial] using
        (MeasureTheory.mem_gelbrichCovBall_iff.mp (hS j)).1.isHermitian.apply r c
    · simp [hji, Ne.symm hji]
  · simp only [star_trivial, dotProduct, Matrix.mulVec_apply, Matrix.row_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun blk _ ↦ ?_
    have hid := (MeasureTheory.mem_gelbrichCovBall_iff.mp (hS blk)).1.dotProduct_mulVec_nonneg
      fun r ↦ v (blk, r)
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum] at hid
    rwa [show ∑ r : Fin q, v (blk, r) * ∑ k : Fin N, ∑ c : Fin q,
          blockDiagCov S (blk, r) (k, c) * v (k, c) =
        ∑ r : Fin q, ∑ c : Fin q, v (blk, r) * (S blk r c * v (blk, c)) from
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ blk)]
        have h0 : ∑ k ∈ Finset.univ.erase blk, v (blk, r) *
            ∑ c : Fin q, blockDiagCov S (blk, r) (k, c) * v (k, c) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [blockDiagCov_apply, Ne.symm (Finset.mem_erase.mp hk).1]
        rw [h0, add_zero, Finset.mul_sum]; simp [blockDiagCov_apply]]

/-- Joint continuity of $(x, \theta) \mapsto V_d(x, \theta)$ (`paper.tex:1270, 1273`). -/
theorem continuous_worstCaseCost {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    Continuous (fun p : StateSpace n × PolicyParam N m q ↦
      worstCaseCost A B G Q R P d p.1 p.2) :=
  (convexOn_worstCaseCost A B G Q R P hd1 hd2).locallyLipschitz.continuous

end ExplicitCostMatrix

section ImplicitPropExist

variable {n m q N : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
  {U : Set (InputSpace m)} {W : Set (DistSpace q)} {Z : Set (StateSpace n × InputSpace m)}
  {Xf : Set (StateSpace n)}

/-- Nonnegativity of $V_d(x, \theta)$ under $Q, R, P \succeq 0$ and $d \in \mathcal{D}$. -/
theorem worstCaseCost_nonneg {d : AmbiguityParam q} (hcost : PosSemidefCost Q R P)
    (hd : d ∈ compatibleAmbiguityParams W) (x : StateSpace n) (θ : PolicyParam N m q) :
    0 ≤ worstCaseCost A B G Q R P d x θ := by
  obtain ⟨_, _, ⟨μ, _, _, hμ_eq⟩, _⟩ :=
    worstCaseCost_eq_sSup_horizonAmbiguitySet (A := A) (B := B) (G := G) hcost hd x θ
  rw [← hμ_eq]
  exact integral_nonneg fun w ↦ by rw [paramHorizonCost_eq_norm_sq hcost]; positivity

/-- $V_d^0(x)$ attains the exact minimum of $V_d(x, \theta)$ over $\theta \in \Pi(x)$ for
$x \in \mathcal{X}$. -/
theorem isLeast_optimalValue (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) :
    IsLeast (worstCaseCost A B G Q R P d x '' feasiblePolicies A B G Z Xf W N x)
      (optimalValue A B G Q R P Z Xf W N d x) := by
  obtain ⟨θ₀, hθ₀_pi, hθ₀_min⟩ := (isCompact_feasiblePolicies A B G hreg x).exists_isMinOn
    ((mem_feasibleSet_iff).mp hx) ((continuous_worstCaseCost A B G Q R P hd1 hd2).comp
      (continuous_const.prodMk continuous_id')).continuousOn
  have hl : IsLeast (worstCaseCost A B G Q R P d x '' feasiblePolicies A B G Z Xf W N x)
      (worstCaseCost A B G Q R P d x θ₀) :=
    ⟨⟨θ₀, hθ₀_pi, rfl⟩, fun _ ⟨θ', hθ', hEq⟩ ↦ hEq ▸ hθ₀_min hθ'⟩
  rw [optimalValue_def, hl.csInf_eq]; exact hl

/-- Nonemptiness of the optimal policy set $\theta_d^0(x)$ for $x \in \mathcal{X}$. -/
theorem nonempty_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) :
    (optimalPolicySet A B G Q R P Z Xf W N d x).Nonempty :=
  let ⟨θ, hm, heq⟩ := (isLeast_optimalValue hreg hd1 hd2 hx).1
  ⟨θ, (mem_optimalPolicySet_iff).mpr ⟨hm, heq⟩⟩

/-- Compactness of the optimal policy set $\theta_d^0(x)$ for every $x \in \mathbb{R}^n$. -/
theorem isCompact_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) (x : StateSpace n) :
    IsCompact (optimalPolicySet A B G Q R P Z Xf W N d x) := by
  rw [show optimalPolicySet A B G Q R P Z Xf W N d x = feasiblePolicies A B G Z Xf W N x ∩
      {θ | worstCaseCost A B G Q R P d x θ = optimalValue A B G Q R P Z Xf W N d x} by
    ext θ; simp [mem_optimalPolicySet_iff]]
  exact (isCompact_feasiblePolicies A B G hreg x).inter_right (isClosed_singleton.preimage
    ((continuous_worstCaseCost A B G Q R P hd1 hd2).comp (continuous_const.prodMk continuous_id')))

/-- Nonnegativity of $V_d^0(x)$ for $x \in \mathcal{X}$. -/
theorem optimalValue_nonneg (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W) {x : StateSpace n}
    (hx : x ∈ feasibleSet A B G Z Xf W N) :
    0 ≤ optimalValue A B G Q R P Z Xf W N d x := by
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  obtain ⟨θ, hθ⟩ := nonempty_optimalPolicySet hreg hd_mem.1 hd_mem.2.1 hx
  rw [← ((mem_optimalPolicySet_iff).mp hθ).2]; exact worstCaseCost_nonneg hcost hd x θ

/-- Convexity of $V_d^0$ on $\mathcal{X}$ (`paper.tex:1270`). -/
theorem convexOn_optimalValue (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    ConvexOn ℝ (feasibleSet A B G Z Xf W N) (optimalValue A B G Q R P Z Xf W N d) := by
  refine Optimization.convexOn_of_isLeast_partialMin (C := jointFeasibleSet A B G Z Xf W N)
    ((convexOn_worstCaseCost A B G Q R P hd1 hd2).subset (Set.subset_univ _)
      (convex_jointFeasibleSet A B G hreg)) (convex_feasibleSet A B G hreg) fun x hx ↦ ?_
  convert isLeast_optimalValue (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P) hreg hd1 hd2
    hx using 2; ext y; simp [mem_jointFeasibleSet_iff]

private lemma isLeast_sliceMin (hreg : DynamicsRegularities U W Z Xf) {d : AmbiguityParam q}
    (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {C : Set (PolicyParam N m q)} (hC_comp : IsCompact C)
    {x : StateSpace n} (hx : (feasiblePolicies A B G Z Xf W N x ∩ C).Nonempty) :
    ∃ θ ∈ feasiblePolicies A B G Z Xf W N x ∩ C,
      IsLeast (worstCaseCost A B G Q R P d x '' (feasiblePolicies A B G Z Xf W N x ∩ C))
        (worstCaseCost A B G Q R P d x θ) := by
  obtain ⟨θ, hθ, hmin⟩ := ((isCompact_feasiblePolicies A B G hreg x).inter hC_comp).exists_isMinOn
    hx ((continuous_worstCaseCost A B G Q R P hd1 hd2).comp
      (continuous_const.prodMk continuous_id')).continuousOn
  exact ⟨θ, hθ, ⟨θ, hθ, rfl⟩, fun _ ⟨θ', hθ', hEq⟩ ↦ hEq ▸ hmin hθ'⟩

private lemma lowerSemicontinuousOn_restrictedMin (hreg : DynamicsRegularities U W Z Xf)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {C : Set (PolicyParam N m q)}
    (hC_comp : IsCompact C) :
    let S : Set (StateSpace n) := {x | (feasiblePolicies A B G Z Xf W N x ∩ C).Nonempty}
    IsClosed S ∧ LowerSemicontinuousOn (fun x ↦
      sInf (worstCaseCost A B G Q R P d x '' (feasiblePolicies A B G Z Xf W N x ∩ C))) S := by
  intro S; have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
  let proj : StateSpace n × C → StateSpace n × PolicyParam N m q := fun p ↦ (p.1, p.2.1)
  have hproj : Continuous proj := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hS_cl : IsClosed S := by
    rw [show S = Prod.fst '' (proj ⁻¹' jointFeasibleSet A B G Z Xf W N) by
      ext x; simp only [Set.mem_image, Set.mem_preimage, mem_jointFeasibleSet_iff,
        Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, proj, S]
      exact ⟨fun ⟨θ, hθPi, hθC⟩ ↦ ⟨(x, ⟨θ, hθC⟩), hθPi, rfl⟩,
        fun ⟨⟨_, ⟨θ, hθC⟩⟩, hθPi, hx⟩ ↦ ⟨θ, hx ▸ hθPi, hθC⟩⟩]
    exact isClosedMap_fst_of_compactSpace _ ((isClosed_jointFeasibleSet A B G hreg).preimage hproj)
  refine ⟨hS_cl, ?_⟩; rw [lowerSemicontinuousOn_iff_preimage_Iic]; intro b
  let g x := sInf (worstCaseCost A B G Q R P d x '' (feasiblePolicies A B G Z Xf W N x ∩ C))
  refine ⟨S ∩ g ⁻¹' Set.Iic b, ?_, by ext x; simp [g]⟩
  rw [show S ∩ g ⁻¹' Set.Iic b = Prod.fst '' {p : StateSpace n × C | p.1 ∈ S ∧
      proj p ∈ jointFeasibleSet A B G Z Xf W N ∧ worstCaseCost A B G Q R P d p.1 p.2.1 ≤ b} by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_jointFeasibleSet_iff,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, proj]
    refine ⟨fun ⟨hxS, hgle⟩ ↦
        let ⟨θ, ⟨hθPi, hθC⟩, hl⟩ := isLeast_sliceMin hreg hd1 hd2 hC_comp hxS
        ⟨(x, ⟨θ, hθC⟩), ⟨hxS, hθPi, hl.csInf_eq ▸ hgle⟩, rfl⟩,
      fun ⟨⟨_, ⟨θ, hθC⟩⟩, ⟨hxS, hθPi, hle⟩, hEq⟩ ↦ hEq ▸
        let ⟨_, _, hl⟩ := isLeast_sliceMin hreg hd1 hd2 hC_comp hxS
        ⟨hxS, (hl.csInf_eq ▸ hl.2 ⟨θ, ⟨hθPi, hθC⟩, rfl⟩).trans hle⟩⟩]
  exact isClosedMap_fst_of_compactSpace _ ((hS_cl.preimage continuous_fst).inter
    (((isClosed_jointFeasibleSet A B G hreg).preimage hproj).inter
      (isClosed_Iic.preimage ((continuous_worstCaseCost A B G Q R P hd1 hd2).comp hproj))))

/-- Lower semicontinuity of $V_d^0$ on $\mathcal{X}$ (`paper.tex:1270`). -/
theorem lowerSemicontinuousOn_optimalValue (hreg : DynamicsRegularities U W Z Xf)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    LowerSemicontinuousOn (optimalValue A B G Q R P Z Xf W N d)
      (feasibleSet A B G Z Xf W N) := by
  obtain ⟨K, hK_comp, hK_sub⟩ := exists_compact_superset_feasiblePolicies A B G hreg
  have hres := (lowerSemicontinuousOn_restrictedMin (A := A) (B := B) (G := G) (Q := Q)
    (R := R) (P := P) hreg hd1 hd2 hK_comp).2
  rwa [show {x | (feasiblePolicies A B G Z Xf W N x ∩ K).Nonempty} = feasibleSet A B G Z Xf W N by
      ext x; simp only [Set.mem_ofPred_eq, mem_feasibleSet_iff, Set.Nonempty, Set.mem_inter_iff]
      exact ⟨fun ⟨θ, hθ, _⟩ ↦ ⟨θ, hθ⟩, fun ⟨θ, hθ⟩ ↦ ⟨θ, hθ, hK_sub x hθ⟩⟩,
    show (fun x ↦ sInf (worstCaseCost A B G Q R P d x '' (feasiblePolicies A B G Z Xf W N x ∩ K))) =
      optimalValue A B G Q R P Z Xf W N d by
      ext x; rw [optimalValue_def, Set.inter_eq_left.mpr (hK_sub x)]] at hres

private lemma isOpen_eq_iUnion_compact {Y : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    {O : Set Y} (hO : IsOpen O) : ∃ C : ℕ → Set Y, (∀ k, IsCompact (C k)) ∧ ⋃ k, C k = O := by
  obtain ⟨F, hF_cl, hF_sub, hF_eq, hF_mono⟩ := hO.exists_iUnion_isClosed
  refine ⟨fun k ↦ F k ∩ Metric.closedBall 0 k, fun k ↦
    (isCompact_closedBall 0 k).of_isClosed_subset ((hF_cl k).inter Metric.isClosed_closedBall)
      Set.inter_subset_right, ?_⟩
  ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall]
  refine ⟨fun ⟨k, hyF, _⟩ ↦ hF_sub k hyF, fun hyO ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp (hF_eq ▸ hyO)
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge (dist y 0)
  exact ⟨max k₁ k₂, hF_mono (le_max_left _ _) hk₁, hk₂.trans (by exact_mod_cast le_max_right _ _)⟩

private lemma measurable_on_subset_of_lsc {n : ℕ} {S T : Set (StateSpace n)} (hST : S ⊆ T)
    {f : StateSpace n → ℝ} (hf : LowerSemicontinuousOn f T) : Measurable fun x : S ↦ f x.1 := by
  refine measurable_of_Iic fun b ↦ ?_
  obtain ⟨v, hv_cl, hv_eq⟩ := (lowerSemicontinuousOn_iff_preimage_Iic).mp hf b
  rw [show (fun x : S ↦ f x.1) ⁻¹' Set.Iic b = Subtype.val ⁻¹' v by
    ext x; simpa [hST x.2] using congrArg (fun s : Set (StateSpace n) ↦ x.1 ∈ s) hv_eq]
  exact hv_cl.measurableSet.preimage measurable_subtype_coe

private lemma measurableSet_hit_compact_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {C : Set (PolicyParam N m q)}
    (hC_comp : IsCompact C) :
    MeasurableSet {x : StateSpace n | x ∈ feasibleSet A B G Z Xf W N ∧
      (optimalPolicySet A B G Q R P Z Xf W N d x ∩ C).Nonempty} := by
  let S : Set (StateSpace n) := {x | (feasiblePolicies A B G Z Xf W N x ∩ C).Nonempty}
  let g x := sInf (worstCaseCost A B G Q R P d x '' (feasiblePolicies A B G Z Xf W N x ∩ C))
  obtain ⟨hS_cl, hg_lsc⟩ := lowerSemicontinuousOn_restrictedMin (A := A) (B := B) (G := G)
    (Q := Q) (R := R) (P := P) hreg hd1 hd2 hC_comp
  have hS_sub : S ⊆ feasibleSet A B G Z Xf W N := fun _ ⟨θ, hθ, _⟩ ↦
    (mem_feasibleSet_iff).mpr ⟨θ, hθ⟩
  rw [show {x : StateSpace n | x ∈ feasibleSet A B G Z Xf W N ∧
      (optimalPolicySet A B G Q R P Z Xf W N d x ∩ C).Nonempty} =
      Subtype.val '' {x : S | g x.1 ≤ optimalValue A B G Q R P Z Xf W N d x.1} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right, Set.Nonempty, Set.mem_inter_iff, mem_optimalPolicySet_iff]
    refine ⟨fun ⟨_, θ, ⟨hθPi, hθV⟩, hθC⟩ ↦
        let ⟨_, _, hl⟩ := isLeast_sliceMin (Q := Q) (R := R) (P := P) hreg hd1 hd2 hC_comp
          (x := x) ⟨θ, hθPi, hθC⟩
        ⟨⟨θ, hθPi, hθC⟩, (hl.csInf_eq ▸ hl.2 ⟨θ, ⟨hθPi, hθC⟩, rfl⟩).trans_eq hθV⟩,
      fun ⟨hxS, hle⟩ ↦ by
        obtain ⟨θ, ⟨hθPi, hθC⟩, hl⟩ := isLeast_sliceMin (Q := Q) (R := R) (P := P) hreg hd1 hd2
          hC_comp (x := x) hxS
        have hge := (isLeast_optimalValue (A := A) (B := B) (G := G) (Q := Q) (R := R) (P := P)
          hreg hd1 hd2 (hS_sub hxS)).2 ⟨θ, hθPi, rfl⟩
        exact ⟨hS_sub hxS, θ, ⟨hθPi, le_antisymm (by linarith [hl.csInf_eq]) hge⟩, hθC⟩⟩]
  exact hS_cl.measurableSet.subtype_image (measurableSet_le
    (measurable_on_subset_of_lsc Set.Subset.rfl hg_lsc)
    (measurable_on_subset_of_lsc hS_sub (lowerSemicontinuousOn_optimalValue hreg hd1 hd2)))

/-- Borel measurability of the set-valued optimal policy map $\theta_d^0 : \mathcal{X}
\rightrightarrows \mathbb{R}^{Nm \times Nq} \times \mathbb{R}^{Nm}$ (`paper.tex:1270`). -/
theorem isBorelMeasurableSetValued_optimalPolicySet (hreg : DynamicsRegularities U W Z Xf)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    IsBorelMeasurableSetValued (fun x : ↥(feasibleSet A B G Z Xf W N) ↦
      optimalPolicySet A B G Q R P Z Xf W N d x.1) := by
  rw [isBorelMeasurableSetValued_iff]; intro O hO
  obtain ⟨C, hC_comp, hC_eq⟩ := isOpen_eq_iUnion_compact hO
  rw [show {x : ↥(feasibleSet A B G Z Xf W N) |
      (optimalPolicySet A B G Q R P Z Xf W N d x.1 ∩ O).Nonempty} =
      ⋃ k : ℕ, Subtype.val ⁻¹' {x : StateSpace n | x ∈ feasibleSet A B G Z Xf W N ∧
        (optimalPolicySet A B G Q R P Z Xf W N d x ∩ C k).Nonempty} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, x.2, true_and,
      Set.Nonempty, Set.mem_inter_iff]
    exact ⟨fun ⟨θ, hθ, hOθ⟩ ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp (hC_eq ▸ hOθ); ⟨k, θ, hθ, hk⟩,
      fun ⟨k, θ, hθ, hk⟩ ↦ ⟨θ, hθ, hC_eq ▸ Set.mem_iUnion.mpr ⟨k, hk⟩⟩⟩]
  exact MeasurableSet.iUnion fun k ↦ (measurableSet_hit_compact_optimalPolicySet hreg hd1 hd2
    (hC_comp k)).preimage measurable_subtype_coe

/-- Borel measurability of the set-valued optimal policy map restricted to the causal policy
subspace $\Theta$ (`paper.tex:1270`). -/
theorem isBorelMeasurableSetValued_optimalPolicySet_causal (hreg : DynamicsRegularities U W Z Xf)
    {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) :
    IsBorelMeasurableSetValued
      (fun x : ↥(feasibleSet A B G Z Xf W N) ↦
        (Subtype.val : ↥(causalPolicySpace N m q) → PolicyParam N m q) ⁻¹'
          optimalPolicySet A B G Q R P Z Xf W N d x.1) := by
  rw [isBorelMeasurableSetValued_iff]; intro O hO
  obtain ⟨U₀, hU₀_open, hU₀_eq⟩ := isOpen_induced_iff.mp hO
  rw [show {x : ↥(feasibleSet A B G Z Xf W N) |
      (((Subtype.val : ↥(causalPolicySpace N m q) → PolicyParam N m q) ⁻¹'
        optimalPolicySet A B G Q R P Z Xf W N d x.1) ∩ O).Nonempty} =
      {x : ↥(feasibleSet A B G Z Xf W N) |
        (optimalPolicySet A B G Q R P Z Xf W N d x.1 ∩ U₀).Nonempty} by
    ext x; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun ⟨⟨θ, _⟩, h1, h2⟩ ↦ ⟨θ, h1, by rw [← hU₀_eq] at h2; exact h2⟩,
      fun ⟨θ, h1, h2⟩ ↦ ⟨⟨θ, ((mem_feasiblePolicies_iff).mp
        ((mem_optimalPolicySet_iff).mp h1).1).1⟩, h1, by rw [← hU₀_eq]; exact h2⟩⟩]
  exact (isBorelMeasurableSetValued_iff.mp
    (isBorelMeasurableSetValued_optimalPolicySet hreg hd1 hd2)) U₀ hU₀_open

/-- Proposition C.1 (`\label{prop:exist}`, `paper.tex:1269-1271`): under Assumptions 2.1(ii) and
2.2, for every $d \in \mathcal{D}$, $V_d$ is nonnegative, jointly convex and continuous, $V_d^0$
is nonnegative, convex, and lower semicontinuous on $\mathcal{X}$, $\theta_d^0$ is Borel
measurable on $\mathcal{X}$, and $\theta_d^0(x)$ is nonempty and compact for all $x \in
\mathcal{X}$. -/
theorem proposition_exist (hreg : DynamicsRegularities U W Z Xf) (hcost : PosSemidefCost Q R P)
    {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W) :
    (∀ (x : StateSpace n) (θ : PolicyParam N m q), 0 ≤ worstCaseCost A B G Q R P d x θ) ∧
    ConvexOn ℝ Set.univ (fun p : StateSpace n × PolicyParam N m q ↦
      worstCaseCost A B G Q R P d p.1 p.2) ∧
    Continuous (fun p : StateSpace n × PolicyParam N m q ↦
      worstCaseCost A B G Q R P d p.1 p.2) ∧
    (∀ x ∈ feasibleSet A B G Z Xf W N, 0 ≤ optimalValue A B G Q R P Z Xf W N d x) ∧
    ConvexOn ℝ (feasibleSet A B G Z Xf W N) (optimalValue A B G Q R P Z Xf W N d) ∧
    LowerSemicontinuousOn (optimalValue A B G Q R P Z Xf W N d)
      (feasibleSet A B G Z Xf W N) ∧
    IsBorelMeasurableSetValued
      (fun x : ↥(feasibleSet A B G Z Xf W N) ↦
        (Subtype.val : ↥(causalPolicySpace N m q) → PolicyParam N m q) ⁻¹'
          optimalPolicySet A B G Q R P Z Xf W N d x.1) ∧
    IsBorelMeasurableSetValued
      (fun x : ↥(feasibleSet A B G Z Xf W N) ↦
        optimalPolicySet A B G Q R P Z Xf W N d x.1) ∧
    (∀ x ∈ feasibleSet A B G Z Xf W N,
      (optimalPolicySet A B G Q R P Z Xf W N d x).Nonempty ∧
        IsCompact (optimalPolicySet A B G Q R P Z Xf W N d x)) :=
  have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
  have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
  ⟨fun x θ ↦ worstCaseCost_nonneg hcost hd x θ, convexOn_worstCaseCost A B G Q R P hd1 hd2,
    continuous_worstCaseCost A B G Q R P hd1 hd2, fun _ hx ↦ optimalValue_nonneg hreg hcost hd hx,
    convexOn_optimalValue hreg hd1 hd2, lowerSemicontinuousOn_optimalValue hreg hd1 hd2,
    isBorelMeasurableSetValued_optimalPolicySet_causal hreg hd1 hd2,
    isBorelMeasurableSetValued_optimalPolicySet hreg hd1 hd2,
    fun x hx ↦ ⟨nonempty_optimalPolicySet hreg hd1 hd2 hx,
      isCompact_optimalPolicySet hreg hd1 hd2 x⟩⟩

private lemma continuous_firstInput {N m q : ℕ} :
    Continuous (firstInput : PolicyParam N m q → InputSpace m) := by
  by_cases hN : 0 < N
  · rw [show (firstInput : PolicyParam N m q → InputSpace m) = fun θ ↦ unstackSeq θ.2 ⟨0, hN⟩ by
      ext θ r; simp [firstInput_of_pos hN θ]]
    exact ({ toFun := fun θ : PolicyParam N m q ↦ unstackSeq θ.2 ⟨0, hN⟩
             map_add' := fun _ _ ↦ by ext r; simp [unstackSeq_apply]
             map_smul' := fun _ _ ↦ by ext r; simp [unstackSeq_apply] } :
      PolicyParam N m q →ₗ[ℝ] InputSpace m).continuous_of_finiteDimensional
  · rw [show (firstInput : PolicyParam N m q → InputSpace m) = fun _ ↦ 0 by
      ext θ r; simp [firstInput_def, hN]]; exact continuous_const

private noncomputable def lexSlice {m : ℕ} (S : Set (InputSpace m)) : ℕ → Set (InputSpace m)
  | 0 => S
  | j + 1 => if hj : j < m then {u ∈ lexSlice S j |
      u.ofLp ⟨j, hj⟩ = sInf ((fun v : InputSpace m ↦ v.ofLp ⟨j, hj⟩) '' lexSlice S j)}
    else lexSlice S j

private lemma lexSlice_subset_base {m : ℕ} (S : Set (InputSpace m)) : ∀ j : ℕ, lexSlice S j ⊆ S
  | 0 => Set.Subset.rfl
  | j + 1 => by
      dsimp [lexSlice]; split_ifs
      exacts [fun _ hu ↦ lexSlice_subset_base S j hu.1, lexSlice_subset_base S j]

private lemma lexSlice_isCompact_nonempty {m : ℕ} {S : Set (InputSpace m)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ∀ j : ℕ, (lexSlice S j).Nonempty ∧ IsCompact (lexSlice S j)
  | 0 => ⟨hS_ne, hS_comp⟩
  | j + 1 => by
      obtain ⟨hj_ne, hj_comp⟩ := lexSlice_isCompact_nonempty hS_ne hS_comp j
      dsimp [lexSlice]; split_ifs with hj
      · have hcont : Continuous (fun u : InputSpace m ↦ u.ofLp (⟨j, hj⟩ : Fin m)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, hj⟩ : Fin m)).continuous
        obtain ⟨u₀, hu₀, hmin⟩ := hj_comp.exists_isMinOn hj_ne hcont.continuousOn
        have hl : IsLeast ((fun u : InputSpace m ↦ u.ofLp ⟨j, hj⟩) '' lexSlice S j)
            (u₀.ofLp ⟨j, hj⟩) := ⟨⟨u₀, hu₀, rfl⟩, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hmin hu⟩
        exact ⟨⟨u₀, hu₀, hl.csInf_eq.symm⟩, hj_comp.inter_right (isClosed_singleton.preimage hcont)⟩
      · exact ⟨hj_ne, hj_comp⟩

private lemma lexSlice_coord_eq {m : ℕ} (S : Set (InputSpace m)) :
    ∀ j : ℕ, ∀ i : Fin m, (i : ℕ) < j → ∀ u ∈ lexSlice S j,
      u.ofLp i = sInf ((fun v : InputSpace m ↦ v.ofLp i) '' lexSlice S i.1)
  | 0, _, hi, _, _ => by omega
  | j + 1, i, hi, u, hu => by
      by_cases hij : (i : ℕ) = j
      · have hj : j < m := hij ▸ i.2; have hsub : (⟨j, hj⟩ : Fin m) = i := Fin.ext hij.symm
        change u ∈ dite (j < m) _ _ at hu; rw [dite_eq_left hj] at hu
        exact by cases hsub; simpa [hij] using hu.2
      · dsimp [lexSlice] at hu; split_ifs at hu
        exacts [lexSlice_coord_eq S j i (by omega) u hu.1, lexSlice_coord_eq S j i (by omega) u hu]

private lemma lexSlice_eq_singleton {m : ℕ} {S : Set (InputSpace m)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) : ∃! u, u ∈ lexSlice S m := by
  obtain ⟨u, hu⟩ := (lexSlice_isCompact_nonempty hS_ne hS_comp m).1
  exact ⟨u, hu, fun v hv ↦ by
    ext i; rw [lexSlice_coord_eq S m i i.2 v hv, lexSlice_coord_eq S m i i.2 u hu]⟩

private lemma lexSlice_hit_measurable {n m : ℕ} {X : Set (StateSpace n)}
    (hX_cl : IsClosed X) {F : StateSpace n → Set (InputSpace m)}
    (hF_ne : ∀ x ∈ X, (F x).Nonempty) (hF_comp : ∀ x ∈ X, IsCompact (F x))
    (hF_hit : ∀ C : Set (InputSpace m), IsCompact C →
      MeasurableSet {x : StateSpace n | x ∈ X ∧ (F x ∩ C).Nonempty}) :
    ∀ j : ℕ, ∀ C : Set (InputSpace m), IsCompact C →
      MeasurableSet {x : StateSpace n | x ∈ X ∧ (lexSlice (F x) j ∩ C).Nonempty}
  | 0, C, hC_comp => hF_hit C hC_comp
  | j + 1, C, hC_comp => by
      by_cases hj : j < m
      · have ih := lexSlice_hit_measurable hX_cl hF_ne hF_comp hF_hit j
        let coord (u : InputSpace m) : ℝ := u.ofLp (⟨j, hj⟩ : Fin m)
        have hcoord_cont : Continuous coord :=
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨j, hj⟩ : Fin m)).continuous
        let α (x : StateSpace n) : ℝ := sInf (coord '' lexSlice (F x) j)
        have hα_lt (b : ℝ) : MeasurableSet {x : StateSpace n | x ∈ X ∧ α x < b} := by
          obtain ⟨Kseq, hK_comp, hK_eq⟩ :=
            isOpen_eq_iUnion_compact (isOpen_Iio.preimage hcoord_cont)
          rw [show {x : StateSpace n | x ∈ X ∧ α x < b} =
              ⋃ k : ℕ, {x : StateSpace n | x ∈ X ∧ (lexSlice (F x) j ∩ Kseq k).Nonempty} by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.Nonempty, Set.mem_inter_iff]
            refine ⟨fun ⟨hx, hlt⟩ ↦ by
              obtain ⟨hc_ne, hc_comp⟩ := lexSlice_isCompact_nonempty (hF_ne x hx) (hF_comp x hx) j
              obtain ⟨u₀, hu₀, hmin⟩ := hc_comp.exists_isMinOn hc_ne hcoord_cont.continuousOn
              have hl : IsLeast (coord '' lexSlice (F x) j) (coord u₀) :=
                ⟨⟨u₀, hu₀, rfl⟩, fun _ ⟨u, hu, hEq⟩ ↦ hEq ▸ hmin hu⟩
              have hu₀_lt : u₀ ∈ coord ⁻¹' Set.Iio b := by change coord u₀ < b; rwa [← hl.csInf_eq]
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hK_eq ▸ hu₀_lt); exact ⟨k, hx, u₀, hu₀, hk⟩,
              fun ⟨k, hx, u, hu, huK⟩ ↦ ⟨hx, (csInf_le ((lexSlice_isCompact_nonempty (hF_ne x hx)
                (hF_comp x hx) j).2.image hcoord_cont).bddBelow ⟨u, hu, rfl⟩).trans_lt
                (show u ∈ coord ⁻¹' Set.Iio b from hK_eq ▸ Set.mem_iUnion.mpr ⟨k, huK⟩)⟩⟩]
          exact MeasurableSet.iUnion fun k ↦ ih (Kseq k) (hK_comp k)
        have hα_ge (b : ℝ) : MeasurableSet {x : StateSpace n | x ∈ X ∧ b ≤ α x} := by
          rw [show {x : StateSpace n | x ∈ X ∧ b ≤ α x} = X \ {x | x ∈ X ∧ α x < b} by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
            exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, fun h ↦ by linarith [h.2]⟩,
              fun ⟨hx, hnot⟩ ↦ ⟨hx, le_of_not_gt fun hlt ↦ hnot ⟨hx, hlt⟩⟩⟩]
          exact hX_cl.measurableSet.diff (hα_lt b)
        rw [show {x : StateSpace n | x ∈ X ∧ (lexSlice (F x) (j + 1) ∩ C).Nonempty} =
            ⋂ k : ℕ, ⋃ q : ℚ, {x : StateSpace n | x ∈ X ∧ (q : ℝ) - 1 / ((k : ℝ) + 1) ≤ α x} ∩
              {x : StateSpace n | x ∈ X ∧
                (lexSlice (F x) j ∩ (C ∩ coord ⁻¹' Set.Iic (q : ℝ))).Nonempty} by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, u, hu_next, huC⟩
            change u ∈ dite (j < m) _ _ at hu_next; rw [dite_eq_left hj] at hu_next
            refine fun k ↦ ?_; have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            obtain ⟨q, _, _⟩ := exists_rat_btwn (show α x < α x + 1 / ((k : ℝ) + 1) by linarith)
            exact ⟨q, ⟨hx, by linarith⟩, hx, u, hu_next.1, huC,
              by change coord u ≤ (q : ℝ); linarith [hu_next.2]⟩
          · intro hfor; obtain ⟨_, ⟨hx, _⟩, _⟩ := hfor 0; refine ⟨hx, ?_⟩
            let S_k (k : ℕ) := lexSlice (F x) j ∩ C ∩ coord ⁻¹' Set.Iic (α x + 1 / ((k : ℝ) + 1))
            have hS_comp (k : ℕ) : IsCompact (S_k k) := ((lexSlice_isCompact_nonempty
              (hF_ne x hx) (hF_comp x hx) j).2.inter hC_comp).inter_right
              (isClosed_Iic.preimage hcoord_cont)
            obtain ⟨u, hu_inter⟩ :=
              IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S_k
                (fun k u ⟨hu1, hu2⟩ ↦ ⟨hu1, by
                  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
                    (by exact_mod_cast Nat.le_succ (k + 1) :
                      (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1)
                  have hu2' : coord u ≤ α x + 1 / (((k + 1 : ℕ) : ℝ) + 1) := hu2
                  change coord u ≤ α x + 1 / ((k : ℝ) + 1); linarith⟩)
                (fun k ↦ let ⟨q, _, _, u, hu_j, huC, hu_le⟩ := hfor k
                  ⟨u, ⟨hu_j, huC⟩, by change coord u ≤ _; linarith [show coord u ≤ q from hu_le]⟩)
                (hS_comp 0) fun k ↦ (hS_comp k).isClosed
            have hu0 := Set.mem_iInter.mp hu_inter 0
            refine ⟨u, ?_, hu0.1.2⟩; change u ∈ dite (j < m) _ _; rw [dite_eq_left hj]
            refine ⟨hu0.1.1, le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ by
                obtain ⟨k, _⟩ := exists_nat_one_div_lt hε
                have hu_k : coord u ≤ α x + 1 / ((k : ℝ) + 1) := (Set.mem_iInter.mp hu_inter k).2
                linarith)
              (csInf_le ((lexSlice_isCompact_nonempty (hF_ne x hx)
                (hF_comp x hx) j).2.image hcoord_cont).bddBelow ⟨u, hu0.1.1, rfl⟩)⟩]
        exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦
          (hα_ge ((q : ℝ) - 1 / ((k : ℝ) + 1))).inter (ih (C ∩ coord ⁻¹' Set.Iic (q : ℝ))
            (hC_comp.inter_right (isClosed_Iic.preimage hcoord_cont)))
      · rw [show {x : StateSpace n | x ∈ X ∧ (lexSlice (F x) (j + 1) ∩ C).Nonempty} =
            {x : StateSpace n | x ∈ X ∧ (lexSlice (F x) j ∩ C).Nonempty} by
          ext x; simp [lexSlice, hj]]
        exact lexSlice_hit_measurable hX_cl hF_ne hF_comp hF_hit j C hC_comp

/-- Existence of a Borel-measurable DRMPC control law $\kappa_d$ (`paper.tex:1292`). -/
theorem exists_isDRMPCControlLaw (hreg : DynamicsRegularities U W Z Xf)
    (_hcost : PosSemidefCost Q R P) :
    ∃ κ : AmbiguityParam q → StateSpace n → InputSpace m,
      IsDRMPCControlLaw A B G Q R P Z Xf W N κ := by
  classical
  let X := feasibleSet A B G Z Xf W N; have hX_cl : IsClosed X := isClosed_feasibleSet A B G hreg
  let F d x := firstInputSet (optimalPolicySet A B G Q R P Z Xf W N d x)
  have hF_ne {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) {x : StateSpace n}
      (hx : x ∈ X) : (F d x).Nonempty := let ⟨θ, hθ⟩ := nonempty_optimalPolicySet hreg hd1 hd2 hx
    ⟨firstInput θ, (mem_firstInputSet_iff).mpr ⟨θ, hθ, rfl⟩⟩
  have hF_comp {d : AmbiguityParam q} (hd1 : 0 ≤ d.1) (hd2 : d.2.PosSemidef) (x : StateSpace n) :
      IsCompact (F d x) := by
    rw [show F d x = firstInput '' optimalPolicySet A B G Q R P Z Xf W N d x by
      ext u; simp [F, firstInputSet_def]]
    exact (isCompact_optimalPolicySet hreg hd1 hd2 x).image continuous_firstInput
  let sel (d : AmbiguityParam q) (x : StateSpace n) : InputSpace m :=
    if hmem : d ∈ compatibleAmbiguityParams W ∧ x ∈ X then
      have hm := (mem_compatibleAmbiguityParams_iff).mp hmem.1
      Classical.choose (lexSlice_eq_singleton (hF_ne hm.1 hm.2.1 hmem.2) (hF_comp hm.1 hm.2.1 x))
    else 0
  have hsel_pos {d : AmbiguityParam q} (hd : d ∈ compatibleAmbiguityParams W)
      {x : StateSpace n} (hx : x ∈ X) : sel d x = Classical.choose (lexSlice_eq_singleton
        (hF_ne ((mem_compatibleAmbiguityParams_iff).mp hd).1
          ((mem_compatibleAmbiguityParams_iff).mp hd).2.1 hx)
        (hF_comp ((mem_compatibleAmbiguityParams_iff).mp hd).1
          ((mem_compatibleAmbiguityParams_iff).mp hd).2.1 x)) :=
    dite_eq_left (c := d ∈ compatibleAmbiguityParams W ∧ x ∈ X) ⟨hd, hx⟩
  have hsel_neg {d : AmbiguityParam q} {x : StateSpace n} (hx : x ∉ X) : sel d x = 0 :=
    dite_eq_right (c := d ∈ compatibleAmbiguityParams W ∧ x ∈ X) (fun h ↦ hx h.2)
  refine ⟨sel, (isDRMPCControlLaw_iff).mpr ⟨?_, fun d hd ↦ ?_⟩⟩
  · rw [isPointwiseOptimalControl_iff]; intro d hd x hx
    have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
    rw [hsel_pos hd hx]; exact lexSlice_subset_base _ m (Classical.choose_spec
      (lexSlice_eq_singleton (hF_ne hd_mem.1 hd_mem.2.1 hx) (hF_comp hd_mem.1 hd_mem.2.1 x))).1
  · have hd_mem := (mem_compatibleAmbiguityParams_iff).mp hd
    have hd1 := hd_mem.1; have hd2 := hd_mem.2.1
    obtain ⟨K, hK_comp, hK_sub⟩ := exists_compact_superset_feasiblePolicies A B G hreg
    have hhit_m := lexSlice_hit_measurable hX_cl (fun _ hx ↦ hF_ne hd1 hd2 hx)
      (fun x _ ↦ hF_comp hd1 hd2 x) (fun C hC_comp ↦ by
        rw [show {x : StateSpace n | x ∈ X ∧ (F d x ∩ C).Nonempty} = {x : StateSpace n |
            x ∈ X ∧ (optimalPolicySet A B G Q R P Z Xf W N d x ∩
              (K ∩ (firstInput : PolicyParam N m q → InputSpace m) ⁻¹' C)).Nonempty} by
          ext x; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_preimage,
            F, mem_firstInputSet_iff]
          exact ⟨fun ⟨hx, u, ⟨θ, hθ, hEq⟩, huC⟩ ↦
              ⟨hx, θ, hθ, hK_sub x ((mem_optimalPolicySet_iff).mp hθ).1, hEq ▸ huC⟩,
            fun ⟨hx, θ, hθ, _, hθC⟩ ↦ ⟨hx, firstInput θ, ⟨θ, hθ, rfl⟩, hθC⟩⟩]
        exact measurableSet_hit_compact_optimalPolicySet hreg hd1 hd2
          (hK_comp.inter_right (hC_comp.isClosed.preimage continuous_firstInput))) m
    have hb : (inferInstance : MeasurableSpace (InputSpace m)) = borel (InputSpace m) :=
      BorelSpace.measurable_eq
    rw [measurable_iff_comap_le, show WithLp.measurableSpace 2 ((i : Fin m) → (fun _ ↦ ℝ) i) =
      borel (InputSpace m) from hb, show MeasurableSpace.comap (sel d) (borel (InputSpace m)) =
        MeasurableSpace.generateFrom _ from MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le fun _ ⟨O, hO, hEq⟩ ↦ ?_; rw [← hEq]
    change IsOpen O at hO; obtain ⟨Cseq, hC_comp, hC_eq⟩ := isOpen_eq_iUnion_compact hO
    have hpre_X : (sel d ⁻¹' O) ∩ X =
        ⋃ k : ℕ, {x : StateSpace n | x ∈ X ∧ (lexSlice (F d x) m ∩ Cseq k).Nonempty} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.Nonempty]
      exact ⟨fun ⟨hselO, hx⟩ ↦ let ⟨k, hk⟩ := Set.mem_iUnion.mp (hC_eq ▸ hselO)
          ⟨k, hx, sel d x, (hsel_pos hd hx).symm ▸ (Classical.choose_spec
            (lexSlice_eq_singleton (hF_ne hd1 hd2 hx) (hF_comp hd1 hd2 x))).1, hk⟩,
        fun ⟨k, hx, u, hu_m, huC⟩ ↦ ⟨((hsel_pos hd hx).symm ▸ (Classical.choose_spec
          (lexSlice_eq_singleton (hF_ne hd1 hd2 hx) (hF_comp hd1 hd2 x))).2 u hu_m) ▸
            hC_eq ▸ Set.mem_iUnion.mpr ⟨k, huC⟩, hx⟩⟩
    have hpre_Xc : (sel d ⁻¹' O) ∩ Xᶜ = if (0 : InputSpace m) ∈ O then Xᶜ else ∅ := by
      ext x; split_ifs with h0O <;> simp only [Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exacts [⟨fun h ↦ h.2, fun hx ↦ ⟨(hsel_neg hx).symm ▸ h0O, hx⟩⟩,
        fun hselO hx ↦ h0O (hsel_neg hx ▸ hselO)]
    rw [show sel d ⁻¹' O = ((sel d ⁻¹' O) ∩ X) ∪ ((sel d ⁻¹' O) ∩ Xᶜ) by
      ext x; by_cases hx : x ∈ X <;> simp, hpre_X, hpre_Xc]
    refine (MeasurableSet.iUnion fun k ↦ hhit_m (Cseq k) (hC_comp k)).union ?_
    split_ifs; exacts [hX_cl.measurableSet.compl, MeasurableSet.empty]

end ImplicitPropExist

private lemma isConvexPolyhedron_causalPolicySpace (N m q : ℕ) :
    TauCeti.IsConvexPolyhedron (causalPolicySpace N m q) := by
  let g : (Fin N × Fin N × Fin m × Fin q) → (PolicyParam N m q →ᴬ[ℝ] ℝ) := fun idx ↦
    (LinearMap.toContinuousLinearMap
      { toFun := fun θ : PolicyParam N m q ↦
          if idx.1 ≤ idx.2.1 then θ.1 (idx.1, idx.2.2.1) (idx.2.1, idx.2.2.2) else 0
        map_add' := fun _ _ ↦ by split_ifs <;> simp
        map_smul' := fun _ _ ↦ by split_ifs <;> simp }).toContinuousAffineMap
  rw [show causalPolicySpace N m q = {θ | ∀ idx, g idx θ ≤ 0} ∩ {θ | ∀ idx, (-g idx) θ ≤ 0} by
    ext θ; simp only [mem_causalPolicySpace_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      ContinuousAffineMap.neg_apply, neg_nonpos, g, ContinuousLinearMap.coe_toContinuousAffineMap]
    refine ⟨fun h ↦ ⟨fun ⟨i, j, r, c⟩ ↦ by split_ifs with hij <;> simp [h, hij],
        fun ⟨i, j, r, c⟩ ↦ by split_ifs with hij <;> simp [h, hij]⟩,
      fun ⟨hp, hn⟩ i j hij r c ↦ le_antisymm
        (by simpa [hij] using hp (i, j, r, c)) (by simpa [hij] using hn (i, j, r, c))⟩]
  exact (TauCeti.isConvexPolyhedron_setOf_forall g).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fun idx ↦ -g idx)

private lemma isConvexPolyhedron_finite_iInter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type} [Finite ι] (S : ι → Set E)
    (hS : ∀ i, TauCeti.IsConvexPolyhedron (S i)) : TauCeti.IsConvexPolyhedron (⋂ i, S i) := by
  classical choose n_i g_i hg_i using fun i ↦ (TauCeti.isConvexPolyhedron_iff).mp (hS i)
  let ι_full : Type := (i : ι) × Fin (n_i i); have : Finite ι_full := Finite.instSigma
  rw [show (⋂ i, S i) = {x : E | ∀ p : ι_full, g_i p.1 p.2 x ≤ 0} by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h p ↦ ((hg_i p.1).symm ▸ h p.1) p.2, fun h i ↦ (hg_i i).symm ▸ fun j ↦ h ⟨i, j⟩⟩]
  exact TauCeti.isConvexPolyhedron_setOf_forall fun (p : ι_full) ↦ g_i p.1 p.2

private noncomputable def stateEvalAffine {n m q N : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) (x : StateSpace n)
    (θ : PolicyParam N m q) (k : Fin (N + 1)) : (Fin N → DistSpace q) →ᵃ[ℝ] StateSpace n :=
  ({ toFun := fun w' ↦ WithLp.toLp 2 fun r : Fin n ↦
        ((stackedB A B N * θ.1 + stackedG A G N) *ᵥ (stackSeq w').ofLp) (k, r)
     map_add' := fun _ _ ↦ by ext r; simp [stackSeq_add, Matrix.mulVec_add]
     map_smul' := fun _ _ ↦ by ext r; simp [stackSeq_smul, Matrix.mulVec_smul] } :
    (Fin N → DistSpace q) →ₗ[ℝ] StateSpace n).toAffineMap + AffineMap.const ℝ _
      (WithLp.toLp 2 fun r ↦ (stackedA A N *ᵥ x.ofLp + stackedB A B N *ᵥ θ.2.ofLp) (k, r))

private noncomputable def inputEvalAffine {m q N : ℕ} (θ : PolicyParam N m q) (k : Fin N) :
    (Fin N → DistSpace q) →ᵃ[ℝ] InputSpace m :=
  ({ toFun := fun w' ↦ unstackSeq (θ.1.toEuclideanLin (stackSeq w')) k
     map_add' := fun _ _ ↦ by
       ext r; simp [stackSeq_add, unstackSeq_apply, Matrix.toLpLin_apply, Matrix.mulVec_add]
     map_smul' := fun _ _ ↦ by
       ext r; simp [stackSeq_smul, unstackSeq_apply, Matrix.toLpLin_apply] } :
    (Fin N → DistSpace q) →ₗ[ℝ] InputSpace m).toAffineMap + AffineMap.const ℝ _ (unstackSeq θ.2 k)

private lemma feasible_of_vertex_feasible {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {Z : Set (StateSpace n × InputSpace m)} {Xf : Set (StateSpace n)} {W : Set (DistSpace q)}
    (hZ_cv : Convex ℝ Z) (hXf_cv : Convex ℝ Xf) (V : Finset (DistSpace q))
    (hV_hull : W = convexHull ℝ (V : Set _)) (x : StateSpace n) (θ : PolicyParam N m q)
    (hfor_fin : ∀ w ∈ Fintype.piFinset (fun _ : Fin N ↦ V),
      (∀ k : Fin N,
        (openLoopState A B G x (policyInput θ w) w k.castSucc, policyInput θ w k) ∈ Z) ∧
      openLoopState A B G x (policyInput θ w) w (Fin.last N) ∈ Xf)
    (w : Fin N → DistSpace q) (hwW : ∀ k, w k ∈ W) :
    (∀ k : Fin N,
      (openLoopState A B G x (policyInput θ w) w k.castSucc, policyInput θ w k) ∈ Z) ∧
      openLoopState A B G x (policyInput θ w) w (Fin.last N) ∈ Xf := by
  have hw_pi : w ∈ convexHull ℝ ((Fintype.piFinset fun _ : Fin N ↦ V : Finset _) :
      Set (Fin N → DistSpace q)) := by
    rw [Fintype.coe_piFinset]; exact mem_convexHull_pi fun k _ ↦ hV_hull ▸ hwW k
  have hs (k : Fin (N + 1)) (w') :
      stateEvalAffine A B G x θ k w' = openLoopState A B G x (policyInput θ w') w' k := by
    ext r; rw [openLoopState_eq_stacked]; simp [stateEvalAffine]; ring
  have hi (k : Fin N) (w') : inputEvalAffine θ k w' = policyInput θ w' k := by
    ext r; have hsp := congrArg (fun v : StackedInput N m ↦ v.ofLp (k, r))
      (stackSeq_policyInput θ w')
    rw [stackSeq_apply, PiLp.add_apply, Matrix.toLpLin_apply] at hsp
    rw [hsp]; simp [inputEvalAffine, unstackSeq_apply]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hwT := ((hZ_cv.affine_preimage (AffineMap.prod (stateEvalAffine A B G x θ k.castSucc)
        (inputEvalAffine θ k))).convexHull_subset_iff.mpr fun w' hw' ↦ by
      change (stateEvalAffine A B G x θ k.castSucc w', inputEvalAffine θ k w') ∈ Z
      rw [hs, hi]; exact (hfor_fin w' hw').1 k) hw_pi
    change (stateEvalAffine A B G x θ k.castSucc w, inputEvalAffine θ k w) ∈ Z at hwT
    rwa [hs, hi] at hwT
  · have hwTf := ((hXf_cv.affine_preimage
        (stateEvalAffine A B G x θ (Fin.last N))).convexHull_subset_iff.mpr fun w' hw' ↦ by
      change stateEvalAffine A B G x θ (Fin.last N) w' ∈ Xf
      rw [hs]; exact (hfor_fin w' hw').2) hw_pi
    change stateEvalAffine A B G x θ (Fin.last N) w ∈ Xf at hwTf; rwa [hs] at hwTf

/-- Corollary C.2 (`\label{cor:contV}`, part 1, `paper.tex:1299-1300`): if $\mathbb{Z},
\mathbb{X}_f, \mathbb{W}$ are convex polyhedra under Assumption 2.1(ii), then the feasible set
$\mathcal{X}$ is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleSet {n m q N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (G : Matrix (Fin n) (Fin q) ℝ)
    {U : Set (InputSpace m)} {W : Set (DistSpace q)} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} (hreg : DynamicsRegularities U W Z Xf)
    (hZ : TauCeti.IsConvexPolyhedron Z) (hXf : TauCeti.IsConvexPolyhedron Xf)
    (hW : TauCeti.IsConvexPolyhedron W) :
    TauCeti.IsConvexPolyhedron (feasibleSet A B G Z Xf W N) := by
  rcases (dynamicsRegularities_iff).mp hreg with
    ⟨_, _, _, _, _, hW_cl, _, _, hW_bdd, _, _, hZ_cv, _, _, hXf_cv, _⟩
  obtain ⟨V, hV_sub, hV_hull⟩ := Convex.exists_finset_convexHull_of_isConvexPolyhedron_isCompact
    hW (Metric.isCompact_of_isClosed_isBounded hW_cl hW_bdd)
  let W_fin : Finset (Fin N → DistSpace q) := Fintype.piFinset fun _ : Fin N ↦ V
  let stageSet (w : W_fin) : Set (StateSpace n × PolicyParam N m q) :=
    (⋂ k : Fin N, (ContinuousAffineMap.prod (stateAffineOfDist A B G N w.1 k.castSucc)
      (inputAffineOfDist N w.1 k)) ⁻¹' Z) ∩ (stateAffineOfDist A B G N w.1 (Fin.last N) ⁻¹' Xf)
  have hj_poly : TauCeti.IsConvexPolyhedron (jointFeasibleSet A B G Z Xf W N) := by
    rw [show jointFeasibleSet A B G Z Xf W N =
        (Prod.snd ⁻¹' causalPolicySpace N m q) ∩ ⋂ w : W_fin, stageSet w by
      ext ⟨x, θ⟩; simp only [stageSet, mem_jointFeasibleSet_iff, mem_feasiblePolicies_iff,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Subtype.forall,
        ContinuousAffineMap.prod_apply, stateAffineOfDist_apply, inputAffineOfDist_apply]
      exact ⟨fun ⟨hθc, hfor⟩ ↦
          ⟨hθc, fun w hw ↦ hfor w fun k ↦ hV_sub ((Fintype.mem_piFinset.mp hw) k)⟩,
        fun ⟨hθc, hfor_fin⟩ ↦ ⟨hθc, fun w hwW ↦
          feasible_of_vertex_feasible A B G hZ_cv hXf_cv V hV_hull x θ hfor_fin w hwW⟩⟩]
    exact ((isConvexPolyhedron_causalPolicySpace N m q).preimage
      (ContinuousLinearMap.snd ℝ (StateSpace n) (PolicyParam N m q)).toContinuousAffineMap).inter
      (isConvexPolyhedron_finite_iInter stageSet fun w ↦
        (isConvexPolyhedron_finite_iInter _ fun _ ↦ hZ.preimage _).inter
          (hXf.preimage (stateAffineOfDist A B G N w.1 (Fin.last N))))
  rw [show feasibleSet A B G Z Xf W N = Prod.fst '' jointFeasibleSet A B G Z Xf W N by
    ext x; simp [mem_feasibleSet_iff, mem_jointFeasibleSet_iff, Set.Nonempty]]
  exact Convex.isConvexPolyhedron_fst_image hj_poly

/-- Corollary C.2 (`\label{cor:contV}`, `paper.tex:1295-1297`): if Assumptions 2.1(ii) and 2.2
hold and $\mathbb{Z}, \mathbb{X}_f, \mathbb{W}$ are convex polyhedra, then for all $d \in
\mathcal{D}$, the optimal value function $V_d^0$ is continuous on $\mathcal{X}$. -/
theorem continuousOn_optimalValue_of_polyhedral {n m q N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    {U : Set (InputSpace m)} {W : Set (DistSpace q)} {Z : Set (StateSpace n × InputSpace m)}
    {Xf : Set (StateSpace n)} (hreg : DynamicsRegularities U W Z Xf)
    (_hcost : PosSemidefCost Q R P) (hZ : TauCeti.IsConvexPolyhedron Z)
    (hXf : TauCeti.IsConvexPolyhedron Xf) (hW : TauCeti.IsConvexPolyhedron W)
    (d : AmbiguityParam q) : d ∈ compatibleAmbiguityParams W →
      ContinuousOn (optimalValue A B G Q R P Z Xf W N d) (feasibleSet A B G Z Xf W N) := fun hd ↦
  Convex.continuousOn_of_convexOn_lowerSemicontinuousOn_isConvexPolyhedron
    (isConvexPolyhedron_feasibleSet A B G hreg hZ hXf hW)
    (convexOn_optimalValue hreg ((mem_compatibleAmbiguityParams_iff).mp hd).1
      ((mem_compatibleAmbiguityParams_iff).mp hd).2.1)
    (lowerSemicontinuousOn_optimalValue hreg ((mem_compatibleAmbiguityParams_iff).mp hd).1
      ((mem_compatibleAmbiguityParams_iff).mp hd).2.1)

end PropExistAndContV

end Papers.arxiv_2309_12758
