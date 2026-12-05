module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.GlobalMaximizers
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.ADMM.Convergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consensus ADMM Saddle Points, Exact Trajectories, and $O(1/T)$ Ergodic Convergence

Formalization of consensus ADMM solvability and $O(1/T)$ ergodic convergence for the convex
Hermitian QCQP subproblems $\mathcal{P}_2$ (`eqn:problem_9`) and $\mathcal{P}_3$
(`eqn:problem_10`) from Section IV, Subsubsections 3–4 of `arXiv:2301.00161v1`, under standard
Lean axioms:
- exact Hermitian quadratic first-order expansion and unconditional existence of ADMM saddle points
  (`ADMM.IsAdmmSaddlePoint`) from any constrained minimizer without Slater constraint
  qualifications (`exists_qcqp_admm_saddlePoint`);
- unconditional existence of exact consensus ADMM updates and infinite trajectories
  (`ADMM.IsInexactAdmmTraj`) from arbitrary initial `(z₀, lam₀)` (`exists_qcqp_exact_admm_traj`);
- unconditional ADMM saddle-point, exact trajectory, and $O(1/T)$ ergodic primal-feasibility and
  objective-suboptimality convergence for $\mathcal{P}_2$
  (`exists_precodingQCQP_admm_ergodic_convergence`) and $\mathcal{P}_3$
  (`exists_risQCQP_admm_ergodic_convergence`), instantiated on the 4-antenna, 4-user, 256-element
  `benchmarkNetwork` (`exists_benchmark_precodingQCQP_admm`, `exists_benchmark_risQCQP_admm`),
  together with an explicit active-constraint non-zero dual-multiplier witness
  (`exists_active_qcqp_admm_witness`).

## Main declarations

* `Papers.arxiv_2301_00161.hermitianQuadObj`,
  `Papers.arxiv_2301_00161.hermitianQuadObj_sub_eq`,
  `Papers.arxiv_2301_00161.convexOn_hermitianQuadObj`,
  `Papers.arxiv_2301_00161.qcqpFeasibleSet`,
  `Papers.arxiv_2301_00161.convex_qcqpFeasibleSet`,
  `Papers.arxiv_2301_00161.isClosed_qcqpFeasibleSet`: convex Hermitian quadratic objectives,
  exact gradient-quadratic expansion, and closed convex QCQP feasible sets on `EuclideanSpace ℂ ι`.
* `Papers.arxiv_2301_00161.exists_qcqp_admm_saddlePoint`,
  `Papers.arxiv_2301_00161.exists_qcqp_exact_admm_traj`,
  `Papers.arxiv_2301_00161.qcqpAdmmErgodicBound`: unconditional ADMM saddle-point existence,
  exact ADMM trajectory existence from any `(z₀, lam₀)`, and $O(1/N)$ ergodic convergence rate.
* `Papers.arxiv_2301_00161.precodingConstraintMatFamily`,
  `Papers.arxiv_2301_00161.precodingPowerBoundFamily`,
  `Papers.arxiv_2301_00161.mem_qcqpFeasibleSet_precoding_iff`,
  `Papers.arxiv_2301_00161.precodingQCQP_admm_ergodic_rate`,
  `Papers.arxiv_2301_00161.exists_precodingQCQP_admm_ergodic_convergence`,
  `Papers.arxiv_2301_00161.exists_benchmark_precodingQCQP_admm`: conditional and unconditional
  $O(1/T)$ ADMM convergence for transmit precoding subproblem $\mathcal{P}_2$ and its
  $4 \times 4 \times 256$ `benchmarkNetwork` instantiation.
* `Papers.arxiv_2301_00161.mem_qcqpFeasibleSet_ris_iff`,
  `Papers.arxiv_2301_00161.risQCQP_admm_ergodic_rate`,
  `Papers.arxiv_2301_00161.exists_risQCQP_admm_ergodic_convergence`,
  `Papers.arxiv_2301_00161.exists_benchmark_risQCQP_admm`: conditional and unconditional
  $O(1/T)$ ADMM convergence for active RIS beamforming subproblem $\mathcal{P}_3$ and its
  $4 \times 4 \times 256$ `benchmarkNetwork` instantiation.
* `Papers.arxiv_2301_00161.exists_active_qcqp_admm_witness`: active-constraint complex QCQP
  witness with strictly active quadratic constraint and non-zero optimal dual multiplier.

## Source correspondence

* Section IV, Subsubsection 3 (`eqn:problem_9`) and Subsubsection 4 (`eqn:problem_10`): ADMM
  solvability and convergence for convex QCQP subproblems $\mathcal{P}_2$ and $\mathcal{P}_3$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix ComplexOrder

namespace Papers.arxiv_2301_00161

/-! ### Convex Hermitian Quadratic Objectives and Unconditional ADMM Saddle/Trajectory Existence -/

private lemma continuous_sum_univ {E α : Type*} [TopologicalSpace E] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] {ι : Type*} [Fintype ι]
    (f : ι → E → α) (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hgen : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, f i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hgen Finset.univ

private lemma continuous_quadForm {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    (v : E → ι → ℂ) (hv : ∀ i, Continuous fun x ↦ v x i) (M : Matrix ι ι ℂ) :
    Continuous fun x ↦ (star (v x) ⬝ᵥ M.mulVec (v x)).re :=
  Complex.continuous_re.comp (continuous_sum_univ _ fun i ↦
    Continuous.mul (continuous_star.comp (hv i))
      (continuous_sum_univ _ fun j ↦ continuous_const.mul (hv j)))

/-- Real-valued convex quadratic objective
$f(x) = \mathrm{Re}\{x^{\mathrm{H}} Q x\} - 2\,\mathrm{Re}\{b^{\mathrm{H}} x\}$ on
`EuclideanSpace ℂ ι`. -/
def hermitianQuadObj {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (b : ι → ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  (star x.ofLp ⬝ᵥ Q.mulVec x.ofLp - 2 * (star b ⬝ᵥ x.ofLp)).re

/-- Definitional unfolding of `hermitianQuadObj`. -/
theorem hermitianQuadObj_def {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (b : ι → ℂ) (x : EuclideanSpace ℂ ι) :
    hermitianQuadObj Q b x =
      (star x.ofLp ⬝ᵥ Q.mulVec x.ofLp - 2 * (star b ⬝ᵥ x.ofLp)).re := rfl

private lemma continuous_hermitianQuadObj {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℂ) (b : ι → ℂ) :
    Continuous (hermitianQuadObj Q b) := by
  rw [show hermitianQuadObj Q b = fun x : EuclideanSpace ℂ ι ↦
      (star x.ofLp ⬝ᵥ Q.mulVec x.ofLp).re - (2 * (star b ⬝ᵥ x.ofLp)).re from
    funext fun x ↦ Complex.sub_re _ _]
  exact Continuous.sub
    (continuous_quadForm (fun x : EuclideanSpace ℂ ι ↦ x.ofLp) (PiLp.continuous_apply 2 _) Q)
    (Complex.continuous_re.comp (continuous_const.mul (continuous_sum_univ _ fun i ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i))))

private lemma star_dotProduct_mulVec_herm {n : Type*} [Fintype n]
    {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (u v : n → ℂ) :
    star (star u ⬝ᵥ Q.mulVec v) = star v ⬝ᵥ Q.mulVec u := by
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec,
    dotProduct_comm, star_star]

private lemma real_inner_toLp_eq_re_star_dotProduct {ι : Type*} [Fintype ι]
    (u : ι → ℂ) (v : EuclideanSpace ℂ ι) :
    ⟪WithLp.toLp 2 u, v⟫ = (star u ⬝ᵥ v.ofLp).re := by
  rw [PiLp.inner_apply, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, Complex.inner, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Exact first-order Taylor and quadratic remainder identity for `hermitianQuadObj` when
`Q.IsHermitian`. -/
theorem hermitianQuadObj_sub_eq {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (b : ι → ℂ)
    (x y : EuclideanSpace ℂ ι) :
    hermitianQuadObj Q b y - hermitianQuadObj Q b x =
      ⟪WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec x.ofLp - b)), y - x⟫ +
        (star (y - x).ofLp ⬝ᵥ Q.mulVec (y - x).ofLp).re := by
  set d : EuclideanSpace ℂ ι := y - x
  have hy : y.ofLp = x.ofLp + d.ofLp := by
    ext i; simp [d]
  have hsym : (star d.ofLp ⬝ᵥ Q.mulVec x.ofLp).re = (star x.ofLp ⬝ᵥ Q.mulVec d.ofLp).re := by
    rw [← star_dotProduct_mulVec_herm hQ x.ofLp d.ofLp, Complex.star_def, Complex.conj_re]
  have hsym2 : (star (Q.mulVec x.ofLp) ⬝ᵥ d.ofLp).re = (star x.ofLp ⬝ᵥ Q.mulVec d.ofLp).re := by
    have h1 : star (Q.mulVec x.ofLp) ⬝ᵥ d.ofLp = star x.ofLp ⬝ᵥ Q.mulVec d.ofLp := by
      rw [Matrix.star_mulVec, hQ.eq, Matrix.dotProduct_mulVec]
    rw [h1]
  rw [real_inner_toLp_eq_re_star_dotProduct, hermitianQuadObj_def, hermitianQuadObj_def, hy]
  simp only [Matrix.mulVec_add, star_add, star_sub, star_smul, dotProduct_add, add_dotProduct,
    sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofNat,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  rw [hsym, hsym2]
  ring

/-- Convexity of `hermitianQuadObj Q b` on `Set.univ` when `Q.PosSemidef`. -/
theorem convexOn_hermitianQuadObj {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (b : ι → ℂ) :
    ConvexOn ℝ Set.univ (hermitianQuadObj Q b) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  let w := s • u + t • v
  have h1 := hermitianQuadObj_sub_eq hQ.isHermitian b w u
  have h2 := hermitianQuadObj_sub_eq hQ.isHermitian b w v
  have hqu : 0 ≤ (star (u - w).ofLp ⬝ᵥ Q.mulVec (u - w).ofLp).re :=
    (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (u - w).ofLp)).1
  have hqv : 0 ≤ (star (v - w).ofLp ⬝ᵥ Q.mulVec (v - w).ofLp).re :=
    (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (v - w).ofLp)).1
  have hcomb : s • (u - w) + t • (v - w) = 0 := by
    dsimp only [w]
    calc s • (u - (s • u + t • v)) + t • (v - (s • u + t • v))
        = (s - (s + t) * s) • u + (t - (s + t) * t) • v := by module
      _ = 0 := by simp [hst]
  have hinner : s * ⟪WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec w.ofLp - b)), u - w⟫ +
      t * ⟪WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec w.ofLp - b)), v - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  simp only [smul_eq_mul]
  have hsum : s * hermitianQuadObj Q b u + t * hermitianQuadObj Q b v -
      (s + t) * hermitianQuadObj Q b w =
      s * (hermitianQuadObj Q b u - hermitianQuadObj Q b w) +
        t * (hermitianQuadObj Q b v - hermitianQuadObj Q b w) := by ring
  rw [hst, one_mul] at hsum
  nlinarith [mul_nonneg hs hqu, mul_nonneg ht hqv]

/-- Feasible set $\{x \in \mathrm{EuclideanSpace}\ \mathbb{C}\ \iota \mid
\forall i,\ \mathrm{Re}\{x^{\mathrm{H}} P_i x\} \le \alpha_i\}$ of Hermitian QCQP constraints. -/
def qcqpFeasibleSet {ι κ : Type*} [Fintype ι]
    (P : κ → Matrix ι ι ℂ) (α : κ → ℝ) : Set (EuclideanSpace ℂ ι) :=
  {x | ∀ i : κ, (star x.ofLp ⬝ᵥ (P i).mulVec x.ofLp).re ≤ α i}

/-- Definitional unfolding of `qcqpFeasibleSet`. -/
theorem qcqpFeasibleSet_def {ι κ : Type*} [Fintype ι]
    (P : κ → Matrix ι ι ℂ) (α : κ → ℝ) :
    qcqpFeasibleSet P α = {x | ∀ i : κ, (star x.ofLp ⬝ᵥ (P i).mulVec x.ofLp).re ≤ α i} := rfl

/-- Convexity of `qcqpFeasibleSet P α` when every `P i` is positive semidefinite. -/
theorem convex_qcqpFeasibleSet {ι κ : Type*} [Fintype ι]
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) (α : κ → ℝ) :
    Convex ℝ (qcqpFeasibleSet P α) := by
  have heq : qcqpFeasibleSet P α = ⋂ i : κ, {x | hermitianQuadObj (P i) 0 x ≤ α i} := by
    ext x; simp [qcqpFeasibleSet_def, hermitianQuadObj_def]
  rw [heq]
  exact convex_iInter fun i ↦ by
    simpa only [Set.mem_univ, true_and] using (convexOn_hermitianQuadObj (hP i) 0).convex_le (α i)

/-- Closedness of `qcqpFeasibleSet P α` in `EuclideanSpace ℂ ι`. -/
theorem isClosed_qcqpFeasibleSet {ι κ : Type*} [Fintype ι]
    (P : κ → Matrix ι ι ℂ) (α : κ → ℝ) :
    IsClosed (qcqpFeasibleSet P α) := by
  have heq : qcqpFeasibleSet P α =
      ⋂ i : κ, (fun x : EuclideanSpace ℂ ι ↦ (star x.ofLp ⬝ᵥ (P i).mulVec x.ofLp).re) ⁻¹'
        Set.Iic (α i) := by
    ext x; simp [qcqpFeasibleSet_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Iic.preimage
    (continuous_quadForm (fun x : EuclideanSpace ℂ ι ↦ x.ofLp) (PiLp.continuous_apply 2 _) (P i))

/-- **Unconditional existence of a consensus ADMM saddle point** from any constrained minimizer
`xStar ∈ C` of `hermitianQuadObj Q b` over a convex set `C` (`Q.PosSemidef`), requiring zero
Slater or interior-point constraint qualification. -/
theorem exists_qcqp_admm_saddlePoint {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (b : ι → ℂ)
    {C : Set (EuclideanSpace ℂ ι)} (hC_conv : Convex ℝ C)
    {xStar : EuclideanSpace ℂ ι} (hxStar_mem : xStar ∈ C)
    (hxStar_min : ∀ z ∈ C, hermitianQuadObj Q b xStar ≤ hermitianQuadObj Q b z) :
    ∃ lamStar : EuclideanSpace ℂ ι,
      lamStar = -WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec xStar.ofLp - b)) ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        0 xStar xStar lamStar := by
  let gStar : EuclideanSpace ℂ ι := WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec xStar.ofLp - b))
  have hvi : ∀ z ∈ C, 0 ≤ ⟪gStar, z - xStar⟫ := fun z hz ↦ by
    by_contra hneg
    push Not at hneg
    set qz : ℝ := (star (z - xStar).ofLp ⬝ᵥ Q.mulVec (z - xStar).ofLp).re
    have hqz_nn : 0 ≤ qz :=
      (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (z - xStar).ofLp)).1
    let t : ℝ := min (1 / 2) ((-⟪gStar, z - xStar⟫) / (2 * (qz + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_bound : t * (qz + 1) ≤ -⟪gStar, z - xStar⟫ / 2 := by
      have hle : t ≤ (-⟪gStar, z - xStar⟫) / (2 * (qz + 1)) := min_le_right _ _
      have hpos : 0 < 2 * (qz + 1) := by positivity
      have hmul := (le_div_iff₀ hpos).mp hle
      linarith
    let y : EuclideanSpace ℂ ι := (1 - t) • xStar + t • z
    have hy_mem : y ∈ C := hC_conv hxStar_mem hz (by linarith) ht_pos.le (by ring)
    have hy_diff : y - xStar = t • (z - xStar) := by
      dsimp only [y]; module
    have hq_scale : (star (y - xStar).ofLp ⬝ᵥ Q.mulVec (y - xStar).ofLp).re = t ^ 2 * qz := by
      have hof : (y - xStar).ofLp = (t : ℂ) • (z - xStar).ofLp := by
        rw [hy_diff]; rfl
      rw [hof, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [qz]; ring
    have hexp := hermitianQuadObj_sub_eq hQ.isHermitian b xStar y
    rw [hq_scale, hy_diff, real_inner_smul_right] at hexp
    have hmin_le := hxStar_min y hy_mem
    have hquad_le : t * qz ≤ -⟪gStar, z - xStar⟫ / 2 := by nlinarith
    have hprod_neg : t * (⟪gStar, z - xStar⟫ + t * qz) < 0 :=
      mul_neg_of_pos_of_neg ht_pos (by linarith)
    have hnonneg : 0 ≤ t * ⟪gStar, z - xStar⟫ + t ^ 2 * qz := by
      dsimp only [gStar] at hexp ⊢
      linarith
    nlinarith
  refine ⟨-gStar, rfl, fun lam ↦ by simp [ADMM.admmLagrangian_def], fun u z ↦ ?_⟩
  by_cases hz : z ∈ C
  · rw [ADMM.admmLagrangian_def, ADMM.admmLagrangian_def,
      VariationalAnalysis.charIndicator_of_mem hxStar_mem,
      VariationalAnalysis.charIndicator_of_mem hz]
    simp only [ContinuousLinearMap.id_apply, neg_apply, add_neg_cancel, sub_zero, inner_zero_right,
      add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hexp := hermitianQuadObj_sub_eq hQ.isHermitian b xStar u
    have hqu_nn : 0 ≤ (star (u - xStar).ofLp ⬝ᵥ Q.mulVec (u - xStar).ofLp).re :=
      (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (u - xStar).ofLp)).1
    have hinner_split : ⟪-gStar, u + -z⟫ = ⟪gStar, z - xStar⟫ - ⟪gStar, u - xStar⟫ := by
      rw [inner_neg_left, ← sub_eq_add_neg,
        show u - z = (u - xStar) - (z - xStar) by abel, inner_sub_right]
      ring
    rw [hinner_split]
    dsimp only [gStar] at hexp ⊢
    linarith [hvi z hz]
  · simp only [ADMM.admmLagrangian_def, VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.coe_add_top, EReal.top_add_coe, le_top]

private lemma exists_admmXMin_hermitianQuadObj {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (b : ι → ℂ)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm) (z lam : EuclideanSpace ℂ ι) :
    ∃ x : EuclideanSpace ℂ ι,
      ADMM.IsAdmmXMin (hermitianQuadObj Q b)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        0 ρAdmm z lam x := by
  let g0 : EuclideanSpace ℂ ι := WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec z.ofLp - b)) + lam
  let R : ℝ := (2 / ρAdmm) * ‖g0‖ + 1
  have hR_pos : 0 < R := by positivity
  let φ : EuclideanSpace ℂ ι → ℝ := fun y ↦
    hermitianQuadObj Q b y + ⟪lam, y⟫ + (ρAdmm / 2) * ‖y - z‖ ^ 2
  have hφ_cont : Continuous φ :=
    ((continuous_hermitianQuadObj Q b).add (continuous_const.inner continuous_id)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨x1, hx1_mem, hx1_min⟩ :=
    (ProperSpace.isCompact_closedBall z R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_pos.le) hφ_cont.continuousOn
  refine ⟨x1, ?_⟩
  rw [ADMM.isAdmmXMin_def]
  intro y
  simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg]
  change φ x1 ≤ φ y
  by_cases hy : y ∈ Metric.closedBall z R
  · exact hx1_min hy
  · have hz_mem : z ∈ Metric.closedBall z R := Metric.mem_closedBall_self hR_pos.le
    have hx1_le_z : φ x1 ≤ φ z := hx1_min hz_mem
    have hy_gt : R < ‖y - z‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      linarith
    have hexp := hermitianQuadObj_sub_eq hQ.isHermitian b z y
    have hqy_nn : 0 ≤ (star (y - z).ofLp ⬝ᵥ Q.mulVec (y - z).ofLp).re :=
      (Complex.nonneg_iff.mp (hQ.dotProduct_mulVec_nonneg (y - z).ofLp)).1
    have hφ_diff : φ y - φ z ≥ -‖g0‖ * ‖y - z‖ + (ρAdmm / 2) * ‖y - z‖ ^ 2 := by
      have hlin : ⟪WithLp.toLp 2 ((2 : ℂ) • (Q.mulVec z.ofLp - b)), y - z⟫ +
          (⟪lam, y⟫ - ⟪lam, z⟫) = ⟪g0, y - z⟫ := by
        rw [← inner_sub_right lam y z, ← inner_add_left]
      have hcs : -‖g0‖ * ‖y - z‖ ≤ ⟪g0, y - z⟫ := by
        have h := abs_real_inner_le_norm g0 (y - z)
        linarith [(abs_le.mp h).1]
      have hφz : φ z = hermitianQuadObj Q b z + ⟪lam, z⟫ := by
        dsimp only [φ]
        simp
      rw [hφz]
      dsimp only [φ]
      linarith
    have hcoerc : 0 ≤ -‖g0‖ * ‖y - z‖ + (ρAdmm / 2) * ‖y - z‖ ^ 2 := by
      have h1 : (2 / ρAdmm) * ‖g0‖ < ‖y - z‖ := by dsimp only [R] at hy_gt; linarith
      have h2 : ‖g0‖ < (ρAdmm / 2) * ‖y - z‖ := by
        have hmul := mul_lt_mul_of_pos_left h1 (half_pos hρ)
        have hcancel : (ρAdmm / 2) * ((2 / ρAdmm) * ‖g0‖) = ‖g0‖ := by
          field_simp [hρ.ne']
        linarith
      nlinarith [norm_nonneg (y - z)]
    linarith

/-- **Unconditional existence of an exact consensus ADMM trajectory** for any convex Hermitian
QCQP (`Q.PosSemidef`) over a nonempty closed convex feasible set `C` from arbitrary initial
`(z₀, lam₀)` and any penalty parameter `0 < ρAdmm`. -/
theorem exists_qcqp_exact_admm_traj {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (b : ι → ℂ)
    {C : Set (EuclideanSpace ℂ ι)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    (z₀ lam₀ : EuclideanSpace ℂ ι) :
    ∃ x z lam : ℕ → EuclideanSpace ℂ ι,
      z 0 = z₀ ∧ lam 0 = lam₀ ∧
      ADMM.IsInexactAdmmTraj (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
        0 ρAdmm x z z (fun _ ↦ 0) lam := by
  let xStep : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun zk lamk ↦ Classical.choose (exists_admmXMin_hermitianQuadObj hQ b hρ zk lamk)
  let step : (EuclideanSpace ℂ ι × EuclideanSpace ℂ ι) →
      (EuclideanSpace ℂ ι × EuclideanSpace ℂ ι) := fun st ↦
    let x1 := xStep st.1 st.2
    let z1 := Metric.nearestPointProj C (x1 + ρAdmm⁻¹ • st.2)
    let lam1 := ADMM.admmDualUpdate
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) 0 ρAdmm x1 z1 st.2
    (z1, lam1)
  let state : ℕ → EuclideanSpace ℂ ι × EuclideanSpace ℂ ι := fun k ↦ step^[k] (z₀, lam₀)
  let x : ℕ → EuclideanSpace ℂ ι := fun k ↦
    match k with | 0 => 0 | k + 1 => xStep (state k).1 (state k).2
  let z : ℕ → EuclideanSpace ℂ ι := fun k ↦ (state k).1
  let lam : ℕ → EuclideanSpace ℂ ι := fun k ↦ (state k).2
  refine ⟨x, z, lam, rfl, rfl, ?_⟩
  rw [ADMM.isInexactAdmmTraj_def]
  intro k
  have hstate_succ : state (k + 1) = step (state k) :=
    Function.iterate_succ_apply' step k (z₀, lam₀)
  have hx_succ : x (k + 1) = xStep (z k) (lam k) := rfl
  have hz_succ : z (k + 1) = Metric.nearestPointProj C (x (k + 1) + ρAdmm⁻¹ • lam k) :=
    congrArg Prod.fst hstate_succ
  have hlam_succ : lam (k + 1) = ADMM.admmDualUpdate
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) 0 ρAdmm
      (x (k + 1)) (z (k + 1)) (lam k) := by
    rw [hz_succ]
    exact congrArg Prod.snd hstate_succ
  refine ⟨?_, ?_, hlam_succ⟩
  · rw [hx_succ]
    exact Classical.choose_spec (exists_admmXMin_hermitianQuadObj hQ b hρ (z k) (lam k))
  · rw [ADMM.isInexactZUpdate_zero_err]
    refine ⟨?_, rfl⟩
    rw [ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj hC_ne hC_closed hC_conv hρ]
    simp only [ContinuousLinearMap.id_apply]
    exact hz_succ

private lemma convex_epigraph_charIndicator {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {C : Set H} (hC : Convex ℝ C) :
    Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator C p.1 ≤ (p.2 : EReal)} := by
  have hepi :
      {p : H × ℝ | VariationalAnalysis.charIndicator C p.1 ≤ (p.2 : EReal)} =
        C ×ˢ Set.Ici (0 : ℝ) := by
    ext p; rw [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hp : p.1 ∈ C
    · rw [VariationalAnalysis.charIndicator_of_mem hp, EReal.coe_nonneg]
      exact ⟨fun h0 ↦ ⟨hp, h0⟩, fun h ↦ h.2⟩
    · rw [VariationalAnalysis.charIndicator_of_notMem hp]
      exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _), fun h ↦ absurd h.1 hp⟩
  rw [hepi]; exact hC.prod (convex_Ici 0)

/-- **ADMM splitting bridge for convex Hermitian QCQPs**: any exact consensus ADMM trajectory
splitting `hermitianQuadObj Q b` and `VariationalAnalysis.charIndicator (qcqpFeasibleSet P α)`
satisfies $O(1/N)$ ergodic convergence via `ADMM.exact_admm_ergodic_rate`. -/
theorem qcqpAdmmErgodicBound {ι κ : Type*} [Fintype ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (b : ι → ℂ)
    {P : κ → Matrix ι ι ℂ} (hP : ∀ i, (P i).PosSemidef) (α : κ → ℝ)
    (hC_ne : (qcqpFeasibleSet P α).Nonempty)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    {x z lam : ℕ → EuclideanSpace ℂ ι}
    (htraj : ADMM.IsInexactAdmmTraj (hermitianQuadObj Q b)
      (VariationalAnalysis.charIndicator (qcqpFeasibleSet P α))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) 0 ρAdmm x z z (fun _ ↦ 0) lam)
    {xStar zStar lamStar : EuclideanSpace ℂ ι}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun u ↦ (hermitianQuadObj Q b u : EReal))
      (VariationalAnalysis.charIndicator (qcqpFeasibleSet P α))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) 0 xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) :
    let C := qcqpFeasibleSet P α
    let D₀ : ℝ := (1 / (2 * ρAdmm)) * ‖lam 0 - lamStar‖ ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ := (1 / (2 * ρAdmm)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let xBar := ADMM.ergodicAvg x N
    let zBar := ADMM.ergodicAvg z N
    zBar ∈ C ∧ (xStar ∈ C ∧ zStar = xStar) ∧ ‖xBar - zBar‖ ≤ D₀Plus / (N : ℝ) ∧
      |(2 * (star b ⬝ᵥ xBar.ofLp) - star xBar.ofLp ⬝ᵥ Q.mulVec xBar.ofLp).re -
          (2 * (star b ⬝ᵥ xStar.ofLp) - star xStar.ofLp ⬝ᵥ Q.mulVec xStar.ofLp).re| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only; set C := qcqpFeasibleSet P α
  obtain ⟨z₀, hz₀⟩ := hC_ne
  have hz₀_top : VariationalAnalysis.charIndicator C z₀ ≠ ⊤ := by
    rw [VariationalAnalysis.charIndicator_of_mem hz₀]; exact EReal.coe_ne_top 0
  have hpf := hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _)
    (VariationalAnalysis.charIndicator_ne_bot C) ⟨xStar, z₀, EReal.coe_ne_top _, hz₀_top⟩
  have hzStar_mem : zStar ∈ C := by
    by_contra hnot; exact hpf.2.2.2.1 (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hconsensus : zStar = xStar := by
    have hfeas_eq := hpf.2.2.2.2
    simp only [ContinuousLinearMap.id_apply, neg_apply] at hfeas_eq
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hfeas_eq)).symm
  have hrate := ADMM.exact_admm_ergodic_rate hρ (convexOn_hermitianQuadObj hQ b)
    (convex_epigraph_charIndicator (convex_qcqpFeasibleSet hP α))
    (VariationalAnalysis.charIndicator_ne_bot C) ⟨z₀, hz₀_top⟩ htraj (fun _ ↦ rfl) hsad hN
  have hzBar_mem : ADMM.ergodicAvg z N ∈ C := by
    by_contra hnot; exact hrate.1 (VariationalAnalysis.charIndicator_of_notMem hnot)
  have hg_zBar : (VariationalAnalysis.charIndicator C (ADMM.ergodicAvg z N)).toReal = 0 := by
    rw [VariationalAnalysis.charIndicator_of_mem hzBar_mem, EReal.toReal_zero]
  have hg_zStar : (VariationalAnalysis.charIndicator C zStar).toReal = 0 := by
    rw [VariationalAnalysis.charIndicator_of_mem hzStar_mem, EReal.toReal_zero]
  have hB_norm : ∀ u : EuclideanSpace ℂ ι,
      ‖(-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) u‖ = ‖u‖ := fun u ↦ by simp
  have hres_eq : ‖(ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) (ADMM.ergodicAvg x N) +
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)) (ADMM.ergodicAvg z N) - 0‖ =
      ‖ADMM.ergodicAvg x N - ADMM.ergodicAvg z N‖ := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg]
  have hobj_eq :
      |hermitianQuadObj Q b (ADMM.ergodicAvg x N) +
          (VariationalAnalysis.charIndicator C (ADMM.ergodicAvg z N)).toReal -
          hermitianQuadObj Q b xStar - (VariationalAnalysis.charIndicator C zStar).toReal| =
      |(2 * (star b ⬝ᵥ (ADMM.ergodicAvg x N).ofLp) -
          star (ADMM.ergodicAvg x N).ofLp ⬝ᵥ Q.mulVec (ADMM.ergodicAvg x N).ofLp).re -
        (2 * (star b ⬝ᵥ xStar.ofLp) - star xStar.ofLp ⬝ᵥ Q.mulVec xStar.ofLp).re| := by
    rw [hg_zBar, hg_zStar]
    simp only [hermitianQuadObj_def, Complex.sub_re, add_zero, sub_zero]
    rw [← abs_neg]; congr 1; ring
  refine ⟨hzBar_mem, ⟨hconsensus ▸ hzStar_mem, hconsensus⟩, ?_, ?_⟩
  · have hr := hrate.2.2.1; rwa [hres_eq, hB_norm] at hr
  · have ho := hrate.2.2.2; rwa [hobj_eq, hB_norm] at ho

/-! ### Unconditional ADMM Convergence for Subproblems $\mathcal{P}_2$ and $\mathcal{P}_3$ -/

/-- Two-constraint Hermitian matrix family `![1, precodingConstraintMat net ψ]` defining the
feasible set of transmit precoding subproblem $\mathcal{P}_2$. -/
def precodingConstraintMatFamily {M K N : ℕ} (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) :
    Fin 2 → Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ :=
  ![1, precodingConstraintMat net ψ]

/-- Two-constraint upper-bound family `![net.pBSMax, precodingPowerBound net ψ]` for transmit
precoding subproblem $\mathcal{P}_2$. -/
def precodingPowerBoundFamily {M K N : ℕ} (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) :
    Fin 2 → ℝ :=
  ![net.pBSMax, precodingPowerBound net ψ]

private lemma star_dotProduct_one_re {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (star v ⬝ᵥ (1 : Matrix ι ι ℂ).mulVec v).re = euclideanNormSq v := by
  rw [Matrix.one_mulVec, dotProduct, Complex.re_sum, euclideanNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Exact membership equivalence between `qcqpFeasibleSet` for `precodingConstraintMatFamily` and
`IsFeasibleP2 net ψ (unstackPrecoding w.ofLp)`. -/
theorem mem_qcqpFeasibleSet_precoding_iff {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (w : EuclideanSpace ℂ (Fin K × Fin M)) :
    w ∈ qcqpFeasibleSet (precodingConstraintMatFamily net ψ) (precodingPowerBoundFamily net ψ) ↔
      IsFeasibleP2 net ψ (unstackPrecoding w.ofLp) := by
  rw [qcqpFeasibleSet_def, Set.mem_ofPred_eq, isFeasibleP2_def, stackPrecoding_unstackPrecoding,
    Fin.forall_fin_two]
  simp only [precodingConstraintMatFamily, precodingPowerBoundFamily, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_dotProduct_one_re]

/-- **$O(1/T)$ ADMM ergodic convergence for transmit precoding subproblem $\mathcal{P}_2$**
along any exact consensus ADMM trajectory and saddle point. -/
theorem precodingQCQP_admm_ergodic_rate {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    (hbound : 0 ≤ precodingPowerBound net ψ)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    {x z lam : ℕ → EuclideanSpace ℂ (Fin K × Fin M)}
    (htraj : ADMM.IsInexactAdmmTraj
      (hermitianQuadObj (precodingQuadMat net ψ ϖ) (precodingLinearVec net ψ ρ ϖ))
      (VariationalAnalysis.charIndicator
        (qcqpFeasibleSet (precodingConstraintMatFamily net ψ) (precodingPowerBoundFamily net ψ)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
      0 ρAdmm x z z (fun _ ↦ 0) lam)
    {xStar zStar lamStar : EuclideanSpace ℂ (Fin K × Fin M)}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun u ↦ (hermitianQuadObj (precodingQuadMat net ψ ϖ)
        (precodingLinearVec net ψ ρ ϖ) u : EReal))
      (VariationalAnalysis.charIndicator
        (qcqpFeasibleSet (precodingConstraintMatFamily net ψ) (precodingPowerBoundFamily net ψ)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
      0 xStar zStar lamStar)
    {T : ℕ} (hT : 0 < T) :
    let D₀ : ℝ := (1 / (2 * ρAdmm)) * ‖lam 0 - lamStar‖ ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ := (1 / (2 * ρAdmm)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let xBar := ADMM.ergodicAvg x T
    let zBar := ADMM.ergodicAvg z T
    IsFeasibleP2 net ψ (unstackPrecoding zBar.ofLp) ∧
      IsFeasibleP2 net ψ (unstackPrecoding xStar.ofLp) ∧
      zStar = xStar ∧
      ‖xBar - zBar‖ ≤ D₀Plus / (T : ℝ) ∧
      |precodingQCQPObj net ψ ρ ϖ (unstackPrecoding xBar.ofLp) -
          precodingQCQPObj net ψ ρ ϖ (unstackPrecoding xStar.ofLp)| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (T : ℝ) := by
  have hP : ∀ i : Fin 2, (precodingConstraintMatFamily net ψ i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosSemidef.one
    · exact posSemidef_precodingConstraintMat net ψ
  have hC_ne :
      (qcqpFeasibleSet (precodingConstraintMatFamily net ψ)
        (precodingPowerBoundFamily net ψ)).Nonempty := by
    refine ⟨0, (mem_qcqpFeasibleSet_precoding_iff net ψ 0).mpr ?_⟩
    rw [isFeasibleP2_def, stackPrecoding_unstackPrecoding]
    change euclideanNormSq (0 : Fin K × Fin M → ℂ) ≤ net.pBSMax ∧
      (star (0 : Fin K × Fin M → ℂ) ⬝ᵥ
        (precodingConstraintMat net ψ).mulVec 0).re ≤ precodingPowerBound net ψ
    simp [net.pBSMax_nonneg, hbound]
  obtain ⟨hzBar, ⟨hxStar, hcons⟩, hres, hobj⟩ :=
    qcqpAdmmErgodicBound (posSemidef_precodingQuadMat net ψ ϖ) (precodingLinearVec net ψ ρ ϖ)
      hP (precodingPowerBoundFamily net ψ) hC_ne hρ htraj hsad hT
  refine ⟨(mem_qcqpFeasibleSet_precoding_iff net ψ _).mp hzBar,
    (mem_qcqpFeasibleSet_precoding_iff net ψ _).mp hxStar, hcons, hres, ?_⟩
  simpa only [precodingQCQPObj_def, stackPrecoding_unstackPrecoding] using hobj

/-- **Unconditional ADMM solvability and $O(1/T)$ ergodic convergence for subproblem
$\mathcal{P}_2$**: whenever `0 ≤ precodingPowerBound net ψ` and `0 < ρAdmm`, there exist a global
maximizer `xStar`, a consensus ADMM saddle point `(xStar, xStar, lamStar)` (with zero Slater
assumption), and an exact ADMM trajectory from any `(z₀, lam₀)` achieving $O(1/T)$ ergodic
feasibility and objective convergence. -/
theorem exists_precodingQCQP_admm_ergodic_convergence {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (ψ : Fin N → ℂ) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    (hbound : 0 ≤ precodingPowerBound net ψ)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    (z₀ lam₀ : EuclideanSpace ℂ (Fin K × Fin M)) :
    let Q := precodingQuadMat net ψ ϖ
    let b := precodingLinearVec net ψ ρ ϖ
    let C := qcqpFeasibleSet (precodingConstraintMatFamily net ψ)
      (precodingPowerBoundFamily net ψ)
    ∃ (xStar lamStar : EuclideanSpace ℂ (Fin K × Fin M))
      (x z lam : ℕ → EuclideanSpace ℂ (Fin K × Fin M)),
      IsFeasibleP2 net ψ (unstackPrecoding xStar.ofLp) ∧
      (∀ w' : Fin K → Fin M → ℂ, IsFeasibleP2 net ψ w' →
        precodingQCQPObj net ψ ρ ϖ w' ≤
          precodingQCQPObj net ψ ρ ϖ (unstackPrecoding xStar.ofLp)) ∧
      z 0 = z₀ ∧ lam 0 = lam₀ ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
        0 xStar xStar lamStar ∧
      ADMM.IsInexactAdmmTraj
        (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin K × Fin M)))
        0 ρAdmm x z z (fun _ ↦ 0) lam ∧
      ∀ {T : ℕ}, 0 < T →
        let D₀ : ℝ := (1 / (2 * ρAdmm)) * ‖lam₀ - lamStar‖ ^ 2 +
          (ρAdmm / 2) * ‖z₀ - xStar‖ ^ 2
        let D₀Plus : ℝ := (1 / (2 * ρAdmm)) * (‖lam₀ - lamStar‖ + 1) ^ 2 +
          (ρAdmm / 2) * ‖z₀ - xStar‖ ^ 2
        IsFeasibleP2 net ψ (unstackPrecoding (ADMM.ergodicAvg z T).ofLp) ∧
        ‖ADMM.ergodicAvg x T - ADMM.ergodicAvg z T‖ ≤ D₀Plus / (T : ℝ) ∧
        |precodingQCQPObj net ψ ρ ϖ (unstackPrecoding (ADMM.ergodicAvg x T).ofLp) -
            precodingQCQPObj net ψ ρ ϖ (unstackPrecoding xStar.ofLp)| ≤
          (D₀ + ‖lamStar‖ * D₀Plus) / (T : ℝ) := by
  intro Q b C
  have hQ : Q.PosSemidef := posSemidef_precodingQuadMat net ψ ϖ
  have hP : ∀ i : Fin 2, (precodingConstraintMatFamily net ψ i).PosSemidef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosSemidef.one
    · exact posSemidef_precodingConstraintMat net ψ
  have hC_conv : Convex ℝ C := convex_qcqpFeasibleSet hP (precodingPowerBoundFamily net ψ)
  have hC_closed : IsClosed C := isClosed_qcqpFeasibleSet _ _
  obtain ⟨wStar, hwStar_feas, hwStar_max⟩ := exists_precodingQCQP_maximizer net ψ ρ ϖ hbound
  let xStar : EuclideanSpace ℂ (Fin K × Fin M) := WithLp.toLp 2 (stackPrecoding wStar)
  have hxStar_mem : xStar ∈ C := by
    rw [mem_qcqpFeasibleSet_precoding_iff, WithLp.ofLp_toLp, unstackPrecoding_stackPrecoding]
    exact hwStar_feas
  have hxStar_min : ∀ z ∈ C, hermitianQuadObj Q b xStar ≤ hermitianQuadObj Q b z := fun z hz ↦ by
    have hz_feas : IsFeasibleP2 net ψ (unstackPrecoding z.ofLp) :=
      (mem_qcqpFeasibleSet_precoding_iff net ψ z).mp hz
    have hmax := hwStar_max (unstackPrecoding z.ofLp) hz_feas
    rw [precodingQCQPObj_def, precodingQCQPObj_def, stackPrecoding_unstackPrecoding,
      Complex.sub_re, Complex.sub_re] at hmax
    rw [hermitianQuadObj_def, hermitianQuadObj_def, Complex.sub_re, Complex.sub_re]
    change _ ≤ _
    dsimp only [xStar, Q, b] at hmax ⊢
    linarith
  obtain ⟨lamStar, _, hsad⟩ := exists_qcqp_admm_saddlePoint hQ b hC_conv hxStar_mem hxStar_min
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ :=
    exists_qcqp_exact_admm_traj hQ b ⟨xStar, hxStar_mem⟩ hC_closed hC_conv hρ z₀ lam₀
  have hxStar_unstack : unstackPrecoding xStar.ofLp = wStar := unstackPrecoding_stackPrecoding wStar
  refine ⟨xStar, lamStar, x, z, lam, hxStar_unstack ▸ hwStar_feas,
    fun w' hw' ↦ hxStar_unstack ▸ hwStar_max w' hw', hz0, hlam0, hsad, htraj, fun {T} hT ↦ ?_⟩
  obtain ⟨hzBar, _, _, hres, hobj⟩ :=
    precodingQCQP_admm_ergodic_rate net ψ ρ ϖ hbound hρ htraj hsad hT
  rw [hz0, hlam0] at hres hobj
  exact ⟨hzBar, hres, hobj⟩

/-- Exact membership equivalence between the single-constraint `qcqpFeasibleSet` for
`risConstraintMat net w` and `IsFeasibleP3 net w ψ.ofLp` when `bsPowerUsed w ≤ net.pBSMax`. -/
theorem mem_qcqpFeasibleSet_ris_iff {M K N : ℕ} (net : ActiveRISNetwork M K N)
    {w : Fin K → Fin M → ℂ} (hw : bsPowerUsed w ≤ net.pBSMax)
    (ψ : EuclideanSpace ℂ (Fin N)) :
    ψ ∈ qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat net w) (fun _ : Unit ↦ net.pAMax) ↔
      IsFeasibleP3 net w ψ.ofLp := by
  rw [qcqpFeasibleSet_def, Set.mem_ofPred_eq, isFeasibleP3_def, Unique.forall_iff]
  exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩

/-- **$O(1/T)$ ADMM ergodic convergence for RIS beamforming subproblem $\mathcal{P}_3$**
along any exact consensus ADMM trajectory and saddle point. -/
theorem risQCQP_admm_ergodic_rate {M K N : ℕ} (net : ActiveRISNetwork M K N)
    {w : Fin K → Fin M → ℂ} (hw : bsPowerUsed w ≤ net.pBSMax)
    (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    {x z lam : ℕ → EuclideanSpace ℂ (Fin N)}
    (htraj : ADMM.IsInexactAdmmTraj
      (hermitianQuadObj (risQuadMat net w ϖ) (risLinearVec net w ρ ϖ))
      (VariationalAnalysis.charIndicator
        (qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat net w) (fun _ : Unit ↦ net.pAMax)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
      0 ρAdmm x z z (fun _ ↦ 0) lam)
    {xStar zStar lamStar : EuclideanSpace ℂ (Fin N)}
    (hsad : ADMM.IsAdmmSaddlePoint
      (fun u ↦ (hermitianQuadObj (risQuadMat net w ϖ) (risLinearVec net w ρ ϖ) u : EReal))
      (VariationalAnalysis.charIndicator
        (qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat net w) (fun _ : Unit ↦ net.pAMax)))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
      0 xStar zStar lamStar)
    {T : ℕ} (hT : 0 < T) :
    let D₀ : ℝ := (1 / (2 * ρAdmm)) * ‖lam 0 - lamStar‖ ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let D₀Plus : ℝ := (1 / (2 * ρAdmm)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
      (ρAdmm / 2) * ‖z 0 - zStar‖ ^ 2
    let xBar := ADMM.ergodicAvg x T
    let zBar := ADMM.ergodicAvg z T
    IsFeasibleP3 net w zBar.ofLp ∧
      IsFeasibleP3 net w xStar.ofLp ∧
      zStar = xStar ∧
      ‖xBar - zBar‖ ≤ D₀Plus / (T : ℝ) ∧
      |risQCQPObj net w ρ ϖ xBar.ofLp - risQCQPObj net w ρ ϖ xStar.ofLp| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (T : ℝ) := by
  have hP : ∀ _ : Unit, (risConstraintMat net w).PosSemidef := fun _ ↦ by
    rw [risConstraintMat_def]
    exact Matrix.PosSemidef.add
      (Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_self_mul_conjTranspose _)
      (Matrix.PosSemidef.one.smul (by simp [Complex.nonneg_iff, net.σvSq_nonneg]))
  have hC_ne :
      (qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat net w)
        (fun _ : Unit ↦ net.pAMax)).Nonempty := by
    refine ⟨0, (mem_qcqpFeasibleSet_ris_iff net hw 0).mpr ?_⟩
    rw [isFeasibleP3_def]
    change bsPowerUsed w ≤ net.pBSMax ∧
      (star (0 : Fin N → ℂ) ⬝ᵥ (risConstraintMat net w).mulVec 0).re ≤ net.pAMax
    simp [hw, net.pAMax_nonneg]
  obtain ⟨hzBar, ⟨hxStar, hcons⟩, hres, hobj⟩ :=
    qcqpAdmmErgodicBound (posSemidef_risQuadMat net w ϖ) (risLinearVec net w ρ ϖ)
      hP (fun _ : Unit ↦ net.pAMax) hC_ne hρ htraj hsad hT
  refine ⟨(mem_qcqpFeasibleSet_ris_iff net hw _).mp hzBar,
    (mem_qcqpFeasibleSet_ris_iff net hw _).mp hxStar, hcons, hres, ?_⟩
  simpa only [risQCQPObj_def] using hobj

/-- **Unconditional ADMM solvability and $O(1/T)$ ergodic convergence for subproblem
$\mathcal{P}_3$**: whenever `bsPowerUsed w ≤ net.pBSMax`, `0 < net.σvSq`, and `0 < ρAdmm`, there
exist a global maximizer `ψStar`, a consensus ADMM saddle point `(ψStar, ψStar, lamStar)` (with
zero Slater assumption), and an exact ADMM trajectory from any `(z₀, lam₀)` achieving $O(1/T)$
ergodic feasibility and objective convergence. -/
theorem exists_risQCQP_admm_ergodic_convergence {M K N : ℕ}
    (net : ActiveRISNetwork M K N) {w : Fin K → Fin M → ℂ} (hw : bsPowerUsed w ≤ net.pBSMax)
    (hσv : 0 < net.σvSq) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ)
    {ρAdmm : ℝ} (hρ : 0 < ρAdmm)
    (z₀ lam₀ : EuclideanSpace ℂ (Fin N)) :
    let Q := risQuadMat net w ϖ
    let b := risLinearVec net w ρ ϖ
    let C := qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat net w) (fun _ : Unit ↦ net.pAMax)
    ∃ (xStar lamStar : EuclideanSpace ℂ (Fin N))
      (x z lam : ℕ → EuclideanSpace ℂ (Fin N)),
      IsFeasibleP3 net w xStar.ofLp ∧
      (∀ ψ' : Fin N → ℂ, IsFeasibleP3 net w ψ' →
        risQCQPObj net w ρ ϖ ψ' ≤ risQCQPObj net w ρ ϖ xStar.ofLp) ∧
      z 0 = z₀ ∧ lam 0 = lam₀ ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
        0 xStar xStar lamStar ∧
      ADMM.IsInexactAdmmTraj
        (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin N)))
        0 ρAdmm x z z (fun _ ↦ 0) lam ∧
      ∀ {T : ℕ}, 0 < T →
        let D₀ : ℝ := (1 / (2 * ρAdmm)) * ‖lam₀ - lamStar‖ ^ 2 +
          (ρAdmm / 2) * ‖z₀ - xStar‖ ^ 2
        let D₀Plus : ℝ := (1 / (2 * ρAdmm)) * (‖lam₀ - lamStar‖ + 1) ^ 2 +
          (ρAdmm / 2) * ‖z₀ - xStar‖ ^ 2
        IsFeasibleP3 net w (ADMM.ergodicAvg z T).ofLp ∧
        ‖ADMM.ergodicAvg x T - ADMM.ergodicAvg z T‖ ≤ D₀Plus / (T : ℝ) ∧
        |risQCQPObj net w ρ ϖ (ADMM.ergodicAvg x T).ofLp -
            risQCQPObj net w ρ ϖ xStar.ofLp| ≤
          (D₀ + ‖lamStar‖ * D₀Plus) / (T : ℝ) := by
  intro Q b C
  have hQ : Q.PosSemidef := posSemidef_risQuadMat net w ϖ
  have hP : ∀ _ : Unit, (risConstraintMat net w).PosSemidef := fun _ ↦
    (posDef_risConstraintMat net w hσv).posSemidef
  have hC_conv : Convex ℝ C := convex_qcqpFeasibleSet hP (fun _ : Unit ↦ net.pAMax)
  have hC_closed : IsClosed C := isClosed_qcqpFeasibleSet _ _
  obtain ⟨ψStar, hψStar_feas, hψStar_max⟩ := exists_risQCQP_maximizer net w ρ ϖ hw hσv
  let xStar : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 ψStar
  have hxStar_mem : xStar ∈ C :=
    (mem_qcqpFeasibleSet_ris_iff net hw xStar).mpr hψStar_feas
  have hxStar_min : ∀ z ∈ C, hermitianQuadObj Q b xStar ≤ hermitianQuadObj Q b z := fun z hz ↦ by
    have hz_feas : IsFeasibleP3 net w z.ofLp :=
      (mem_qcqpFeasibleSet_ris_iff net hw z).mp hz
    have hmax := hψStar_max z.ofLp hz_feas
    rw [risQCQPObj_def, risQCQPObj_def, Complex.sub_re, Complex.sub_re] at hmax
    rw [hermitianQuadObj_def, hermitianQuadObj_def, Complex.sub_re, Complex.sub_re]
    dsimp only [xStar, Q, b] at hmax ⊢
    linarith
  obtain ⟨lamStar, _, hsad⟩ := exists_qcqp_admm_saddlePoint hQ b hC_conv hxStar_mem hxStar_min
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ :=
    exists_qcqp_exact_admm_traj hQ b ⟨xStar, hxStar_mem⟩ hC_closed hC_conv hρ z₀ lam₀
  refine ⟨xStar, lamStar, x, z, lam, hψStar_feas, hψStar_max, hz0, hlam0, hsad, htraj,
    fun {T} hT ↦ ?_⟩
  obtain ⟨hzBar, _, _, hres, hobj⟩ :=
    risQCQP_admm_ergodic_rate net hw ρ ϖ hρ htraj hsad hT
  rw [hz0, hlam0] at hres hobj
  exact ⟨hzBar, hres, hobj⟩

/-! ### Intended-Domain $4 \times 4 \times 256$ Benchmark Instantiations and Active Witness -/

/-- Intended-domain instantiation of ADMM saddle-point, trajectory, and $O(1/T)$ ergodic
convergence for transmit precoding subproblem $\mathcal{P}_2$ on the $M=4, K=4, N=256$
`benchmarkNetwork` at `benchmarkBeamforming`. -/
theorem exists_benchmark_precodingQCQP_admm :
    let mb0 := benchmarkBeamforming.toMerged
    let ρ0 := optAuxRatio benchmarkNetwork mb0
    let ϖ0 := optAuxWeight benchmarkNetwork mb0 ρ0
    let Q := precodingQuadMat benchmarkNetwork mb0.ψ ϖ0
    let b := precodingLinearVec benchmarkNetwork mb0.ψ ρ0 ϖ0
    let C := qcqpFeasibleSet (precodingConstraintMatFamily benchmarkNetwork mb0.ψ)
      (precodingPowerBoundFamily benchmarkNetwork mb0.ψ)
    ∃ (xStar lamStar : EuclideanSpace ℂ (Fin 4 × Fin 4))
      (x z lam : ℕ → EuclideanSpace ℂ (Fin 4 × Fin 4)),
      IsFeasibleP2 benchmarkNetwork mb0.ψ (unstackPrecoding xStar.ofLp) ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 4 × Fin 4)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 4 × Fin 4)))
        0 xStar xStar lamStar ∧
      ADMM.IsInexactAdmmTraj
        (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 4 × Fin 4)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 4 × Fin 4)))
        0 1 x z z (fun _ ↦ 0) lam ∧
      ∀ {T : ℕ}, 0 < T →
        IsFeasibleP2 benchmarkNetwork mb0.ψ (unstackPrecoding (ADMM.ergodicAvg z T).ofLp) := by
  intro mb0 ρ0 ϖ0 Q b C
  have hfeas : IsFeasibleMerged benchmarkNetwork mb0 :=
    (isFeasibleOriginal_iff_isFeasibleMerged benchmarkNetwork benchmarkBeamforming).mp
      isFeasibleOriginal_benchmarkBeamforming
  have hP2 := (isFeasibleMerged_iff_isFeasibleP2 benchmarkNetwork mb0.ψ mb0.w).mp hfeas
  have hquad_nn : 0 ≤ (star (stackPrecoding mb0.w) ⬝ᵥ
      (precodingConstraintMat benchmarkNetwork mb0.ψ).mulVec (stackPrecoding mb0.w)).re :=
    (Complex.nonneg_iff.mp
      ((posSemidef_precodingConstraintMat benchmarkNetwork mb0.ψ).dotProduct_mulVec_nonneg
        (stackPrecoding mb0.w))).1
  have hbound : 0 ≤ precodingPowerBound benchmarkNetwork mb0.ψ := by linarith [hP2.2]
  obtain ⟨xStar, lamStar, x, z, lam, hxStar, _, _, _, hsad, htraj, hrate⟩ :=
    exists_precodingQCQP_admm_ergodic_convergence benchmarkNetwork mb0.ψ ρ0 ϖ0 hbound one_pos 0 0
  exact ⟨xStar, lamStar, x, z, lam, hxStar, hsad, htraj, fun {T} hT ↦ (hrate hT).1⟩

/-- Intended-domain instantiation of ADMM saddle-point, trajectory, and $O(1/T)$ ergodic
convergence for active RIS beamforming subproblem $\mathcal{P}_3$ on the $M=4, K=4, N=256$
`benchmarkNetwork` at `benchmarkBeamforming`. -/
theorem exists_benchmark_risQCQP_admm :
    let mb0 := benchmarkBeamforming.toMerged
    let ρ0 := optAuxRatio benchmarkNetwork mb0
    let ϖ0 := optAuxWeight benchmarkNetwork mb0 ρ0
    let Q := risQuadMat benchmarkNetwork mb0.w ϖ0
    let b := risLinearVec benchmarkNetwork mb0.w ρ0 ϖ0
    let C := qcqpFeasibleSet (fun _ : Unit ↦ risConstraintMat benchmarkNetwork mb0.w)
      (fun _ : Unit ↦ benchmarkNetwork.pAMax)
    ∃ (xStar lamStar : EuclideanSpace ℂ (Fin 256))
      (x z lam : ℕ → EuclideanSpace ℂ (Fin 256)),
      IsFeasibleP3 benchmarkNetwork mb0.w xStar.ofLp ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 256)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 256)))
        0 xStar xStar lamStar ∧
      ADMM.IsInexactAdmmTraj
        (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 256)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 256)))
        0 1 x z z (fun _ ↦ 0) lam ∧
      ∀ {T : ℕ}, 0 < T →
        IsFeasibleP3 benchmarkNetwork mb0.w (ADMM.ergodicAvg z T).ofLp := by
  intro mb0 ρ0 ϖ0 Q b C
  have hσv : 0 < benchmarkNetwork.σvSq := by rw [benchmarkNetwork_σvSq]; norm_num
  have hfeas : IsFeasibleMerged benchmarkNetwork mb0 :=
    (isFeasibleOriginal_iff_isFeasibleMerged benchmarkNetwork benchmarkBeamforming).mp
      isFeasibleOriginal_benchmarkBeamforming
  obtain ⟨xStar, lamStar, x, z, lam, hxStar, _, _, _, hsad, htraj, hrate⟩ :=
    exists_risQCQP_admm_ergodic_convergence benchmarkNetwork hfeas.1 hσv ρ0 ϖ0 one_pos 0 0
  exact ⟨xStar, lamStar, x, z, lam, hxStar, hsad, htraj, fun {T} hT ↦ (hrate hT).1⟩

private lemma fin1_star_dotProduct_one_re (u : EuclideanSpace ℂ (Fin 1)) :
    (star u.ofLp ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec u.ofLp).re = ‖u‖ ^ 2 := by
  rw [star_dotProduct_one_re, euclideanNormSq_def, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton]

private lemma fin1_two_re_dotProduct (b u : EuclideanSpace ℂ (Fin 1)) :
    (2 * (star b.ofLp ⬝ᵥ u.ofLp)).re = 2 * ⟪b, u⟫ := by
  rw [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.inner_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp only [Pi.star_apply, Complex.star_def, Complex.inner, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero, Complex.conj_re, Complex.conj_im]
  ring

/-- **Active-constraint non-zero dual-multiplier witness for `qcqpAdmmErgodicBound`**: on
`EuclideanSpace ℂ (Fin 1)` with $Q = I_1$, non-zero linear vector $b = (2)$, and active quadratic
constraint $x^{\mathrm{H}} x \le 1$, the boundary point $x^\star = (1)$ together with non-zero
dual multiplier $\lambda^\star = (2)$ forms an `ADMM.IsAdmmSaddlePoint` and admits an exact
`ADMM.IsInexactAdmmTraj` starting from $(z_0, \lambda_0) = (0, 0)$ with explicit $O(1/T)$ error
constants. -/
theorem exists_active_qcqp_admm_witness :
    let Q : Matrix (Fin 1) (Fin 1) ℂ := 1
    let b : Fin 1 → ℂ := fun _ ↦ 2
    let P : Unit → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let α : Unit → ℝ := fun _ ↦ 1
    let C := qcqpFeasibleSet P α
    ∃ (xStar lamStar : EuclideanSpace ℂ (Fin 1))
      (x z lam : ℕ → EuclideanSpace ℂ (Fin 1)),
      xStar ≠ 0 ∧ lamStar ≠ 0 ∧
      (star xStar.ofLp ⬝ᵥ (P ()).mulVec xStar.ofLp).re = α () ∧
      z 0 = 0 ∧ lam 0 = 0 ∧
      ADMM.IsAdmmSaddlePoint
        (fun u ↦ (hermitianQuadObj Q b u : EReal))
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 1)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 1)))
        0 xStar xStar lamStar ∧
      ADMM.IsInexactAdmmTraj
        (hermitianQuadObj Q b)
        (VariationalAnalysis.charIndicator C)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 1)))
        (-ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 1)))
        0 1 x z z (fun _ ↦ 0) lam ∧
      ∀ {T : ℕ}, 0 < T →
        ADMM.ergodicAvg z T ∈ C ∧
        ‖ADMM.ergodicAvg x T - ADMM.ergodicAvg z T‖ ≤ 5 / (T : ℝ) ∧
        |(2 * (star b ⬝ᵥ (ADMM.ergodicAvg x T).ofLp) -
            star (ADMM.ergodicAvg x T).ofLp ⬝ᵥ Q.mulVec (ADMM.ergodicAvg x T).ofLp).re - 3| ≤
          (25 / 2 : ℝ) / (T : ℝ) := by
  intro Q b P α C
  let e1 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  let bLp : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 b
  have he1_norm_sq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    simp [e1]
  have he1_norm : ‖e1‖ = 1 := by nlinarith [norm_nonneg e1]
  have hbLp_eq : bLp = (2 : ℝ) • e1 := by ext i; simp [bLp, b, e1]
  have hbLp_norm : ‖bLp‖ = 2 := by
    rw [hbLp_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he1_norm, mul_one]
  have he1_ne : e1 ≠ 0 := by intro h; rw [h, norm_zero] at he1_norm; norm_num at he1_norm
  have hbLp_ne : bLp ≠ 0 := by intro h; rw [h, norm_zero] at hbLp_norm; norm_num at hbLp_norm
  have hC_iff : ∀ u : EuclideanSpace ℂ (Fin 1), u ∈ C ↔ ‖u‖ ^ 2 ≤ 1 := fun u ↦ by
    dsimp only [C, P, α]
    rw [qcqpFeasibleSet_def, Set.mem_ofPred_eq, Unique.forall_iff, fin1_star_dotProduct_one_re]
  have he1_mem : e1 ∈ C := (hC_iff e1).mpr (by rw [he1_norm_sq])
  have hC_ne : C.Nonempty := ⟨e1, he1_mem⟩
  have hC_closed : IsClosed C := isClosed_qcqpFeasibleSet P α
  have hC_conv : Convex ℝ C := convex_qcqpFeasibleSet (fun _ ↦ Matrix.PosSemidef.one) α
  have hf_eq : ∀ u : EuclideanSpace ℂ (Fin 1),
      hermitianQuadObj Q b u = ‖u‖ ^ 2 - 2 * ⟪bLp, u⟫ := fun u ↦ by
    dsimp only [Q]
    rw [hermitianQuadObj_def, Complex.sub_re, fin1_star_dotProduct_one_re,
      show b = bLp.ofLp from rfl, fin1_two_re_dotProduct]
  have he1_min : ∀ z ∈ C, hermitianQuadObj Q b e1 ≤ hermitianQuadObj Q b z := fun z hz ↦ by
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := (hC_iff z).mp hz
    have hz_norm : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
    have h_e1_inner : ⟪bLp, e1⟫ = 2 := by
      rw [hbLp_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, he1_norm_sq, mul_one]
    have h_z_inner : ⟪bLp, z⟫ ≤ 2 := by
      calc ⟪bLp, z⟫ ≤ ‖bLp‖ * ‖z‖ := real_inner_le_norm bLp z
        _ = 2 * ‖z‖ := by rw [hbLp_norm]
        _ ≤ 2 := by linarith
    have hsub : 0 ≤ ‖z - e1‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, ← real_inner_comm z e1, he1_norm_sq] at hsub
    have hbu : ⟪bLp, z⟫ = 2 * ⟪e1, z⟫ := by rw [hbLp_eq, real_inner_smul_left]
    rw [hf_eq e1, hf_eq z, he1_norm_sq, h_e1_inner]
    linarith
  obtain ⟨lamStar, hlamStar_eq, hsad⟩ :=
    exists_qcqp_admm_saddlePoint (show Q.PosSemidef from Matrix.PosSemidef.one) b
      hC_conv he1_mem he1_min
  have hlamStar_bLp : lamStar = bLp := by
    rw [hlamStar_eq]
    ext i; fin_cases i
    simp [Q, b, e1, bLp]
    norm_num
  rw [hlamStar_bLp] at hsad
  obtain ⟨x, z, lam, hz0, hlam0, htraj⟩ :=
    exists_qcqp_exact_admm_traj (show Q.PosSemidef from Matrix.PosSemidef.one) b
      hC_ne hC_closed hC_conv one_pos 0 0
  refine ⟨e1, bLp, x, z, lam, he1_ne, hbLp_ne, ?_, hz0, hlam0, hsad, htraj, fun {T} hT ↦ ?_⟩
  · dsimp only [P, α]; rw [fin1_star_dotProduct_one_re, he1_norm_sq]
  · obtain ⟨hzBar, _, hres, hobj⟩ :=
      qcqpAdmmErgodicBound (show Q.PosSemidef from Matrix.PosSemidef.one) b
        (show ∀ i, (P i).PosSemidef from fun _ ↦ Matrix.PosSemidef.one) α hC_ne
        one_pos htraj hsad hT
    have hD0 : (1 / (2 * (1 : ℝ))) * ‖lam 0 - bLp‖ ^ 2 +
        ((1 : ℝ) / 2) * ‖z 0 - e1‖ ^ 2 = 5 / 2 := by
      rw [hz0, hlam0, zero_sub, zero_sub, norm_neg, norm_neg, hbLp_norm, he1_norm]; norm_num
    have hD0Plus : (1 / (2 * (1 : ℝ))) * (‖lam 0 - bLp‖ + 1) ^ 2 +
        ((1 : ℝ) / 2) * ‖z 0 - e1‖ ^ 2 = 5 := by
      rw [hz0, hlam0, zero_sub, zero_sub, norm_neg, norm_neg, hbLp_norm, he1_norm]; norm_num
    have hStarObj : (2 * (star b ⬝ᵥ e1.ofLp) - star e1.ofLp ⬝ᵥ Q.mulVec e1.ofLp).re = 3 := by
      dsimp only [Q]
      rw [Complex.sub_re, show b = bLp.ofLp from rfl, fin1_two_re_dotProduct,
        fin1_star_dotProduct_one_re, he1_norm_sq, hbLp_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he1_norm_sq]
      norm_num
    rw [hD0Plus] at hres
    rw [hD0, hD0Plus, hbLp_norm, hStarObj] at hobj
    exact ⟨hzBar, hres, hobj.trans_eq (by norm_num)⟩

end Papers.arxiv_2301_00161
