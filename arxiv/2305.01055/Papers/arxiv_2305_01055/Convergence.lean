module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.Sampling
public import Papers.arxiv_2305_01055.GeneralOracle
public import Papers.arxiv_2305_01055.BoundedHessian
public import Papers.arxiv_2305_01055.LinearExtension
public import Papers.arxiv_2305_01055.Counterexamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Meta-Algorithm Convergence and End-to-End Stochastic Criticality Guarantees

Section 7 and Section 3 main convergence theorem of `arXiv:2305.01055v2` under standard Lean
axioms: step optimality (`\label{lem:4}`), cluster-point KKT stationarity and criticality bridge
(`\label{thm:2}`), Milestones 1–4, `Meta-ISAD` convergence (`\label{thm:3}`), and end-to-end
corollaries for bounded-Hessian `ISAD`, general-case `ISAD`, rectangular models ($m \le n$), and
the 2D Rademacher witness. All declarations live in `Papers.«arxiv-2305.01055»`.

## Main declarations

- Step optimality (`\label{lem:4}`): `IsMetaISADStep.step_optimality`,
  `IsMetaISADRun.step_optimality`.
- KKT & bridge (`\label{thm:2}`): `metaISAD_clusterPt_kkt_of_step_tendsto`,
  `mem_criticalSet_compositeObj_of_kkt`, `metaISAD_clusterPt_kkt_ae`.
- Milestones 1–4 (`\label{thm:3}`): `gramMinEig_transpose`, `milestone1_dual_step_sq_le`,
  `milestone2_all_steps_tendsto_zero`, `augLagrangianMatrixStep`, `augLagrangianErrorSeq`,
  `milestone3_augLagrangian_step_bound`, `milestone4_augLagrangian_telescope_bound`.
- Main theorems & corollaries: `metaISAD_converges_of_rates`,
  `metaISAD_clusterPt_critical_ae_boundedVar`, `metaISAD_clusterPt_critical_ae`,
  `boundedHessianISAD_clusterPt_critical_ae`, `generalISAD_clusterPt_critical_ae`,
  `rectangular_compositeObj_critical_bridge`, `witness_endToEnd_convergence`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`, Section 3 Theorem 1 and Section 7).
See `README.md#formalization-notes`, `Counterexamples.lean`, and `ErrataCounterexamples.lean` for
the repaired Milestone 3–4 bounds.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

/-! ### 1. Analytical and Matrix-Operator Helpers -/

private lemma norm_toEuclideanLin_le_local {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖B.toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim v 0]
  · let : NeZero n := ⟨hn.ne'⟩
    have hsq := (gramMinEig_mul_norm_sq_le B v).2.trans_eq (by rw [gramMaxEig_eq_norm_sq])
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ ‖B‖ * ‖v‖)] using
      Real.sqrt_le_sqrt hsq

private lemma norm_transpose_toEuclideanLin_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Bᵀ.toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖ :=
  (norm_toEuclideanLin_le_local Bᵀ v).trans_eq <| by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma continuous_gradient_of_contDiff_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma tendsto_toEuclideanLin {α : Type*} {l : Filter α} {m n : ℕ}
    {B : α → Matrix (Fin m) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {v : α → EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin n)}
    (hB : Tendsto B l (nhds A)) (hv : Tendsto v l (nhds v₀)) :
    Tendsto (fun i ↦ (B i).toEuclideanLin (v i)) l (nhds (A.toEuclideanLin v₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) <| by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hB).mul hv.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul ‖A‖)
  rw [show (B i).toEuclideanLin (v i) - A.toEuclideanLin v₀ =
      (B i - A).toEuclideanLin (v i) + A.toEuclideanLin (v i - v₀) by
    rw [map_sub, LinearMap.sub_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_toEuclideanLin_le_local _ _) (norm_toEuclideanLin_le_local _ _))

private lemma det_ne_zero_of_gramMinEig_pos {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hσ : 0 < gramMinEig A) : A.det ≠ 0 := by
  intro hdet0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (congrArg WithLp.ofLp (gramMinEig_pos_iff_injective.mp hσ (by
    ext k; simpa [Matrix.toLpLin_apply] using congrFun hv0 k)))

private lemma isMetaISADRun_step {n : ℕ} {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsMetaISADRun h P φ MBar β x y z) (k : ℕ) :
    IsMetaISADStep h P φ (MBar (k + 1)) (β k) (x k) (x (k + 1)) (y (k + 1)) (z k) (z (k + 1)) :=
  (isMetaISADRun_def h P φ MBar β x y z ▸ hrun) k

private lemma isMetaISADRun_y_ne_top {n : ℕ} {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hrun : IsMetaISADRun h P φ MBar β x y z)
    {k : ℕ} (hk : 1 ≤ k) : P (y k) ≠ ⊤ := by
  have hs := isMetaISADRun_step hrun (k - 1)
  rw [isMetaISADStep_def, Nat.sub_add_cancel hk] at hs; exact hs.2.1

private lemma real_add_le_of_ereal_le {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ u, P u ≠ ⊥) {y₁ y₂ : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ} (h₁ : P y₁ ≠ ⊤)
    (h₂ : P y₂ ≠ ⊤) (hle : P y₁ + (c₁ : EReal) ≤ P y₂ + (c₂ : EReal)) :
    (P y₁).toReal + c₁ ≤ (P y₂).toReal + c₂ := by
  rwa [← EReal.coe_toReal h₁ (hbot y₁), ← EReal.coe_toReal h₂ (hbot y₂),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

private lemma tendsto_sub_one_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i ↦ f i - 1) atTop atTop :=
  Filter.tendsto_atTop.mpr fun N ↦ (hf.eventually_ge_atTop (N + 1)).mono fun _ hi ↦ by omega

private lemma exists_subseq_ge_tendsto {n : ℕ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)}
    {x₀ y₀ z₀ : EuclideanSpace ℝ (Fin n)}
    (hcl : MapClusterPt (x₀, y₀, z₀) atTop (fun t ↦ (x t, y t, z t))) (K : ℕ) :
    ∃ tSub : ℕ → ℕ, StrictMono tSub ∧ (∀ i, K ≤ tSub i) ∧
      Tendsto (fun i ↦ x (tSub i)) atTop (nhds x₀) ∧
      Tendsto (fun i ↦ y (tSub i)) atTop (nhds y₀) ∧
      Tendsto (fun i ↦ z (tSub i)) atTop (nhds z₀) := by
  obtain ⟨τ₀, hτ₀_mono, hτ₀_tend⟩ := hcl.tendsto_subseq
  have ht := hτ₀_tend.comp (tendsto_add_atTop_nat K)
  exact ⟨fun i ↦ τ₀ (i + K), fun _ _ hij ↦ hτ₀_mono (Nat.add_lt_add_right hij _),
    fun i ↦ (Nat.le_add_left K i).trans (hτ₀_mono.id_le _), continuous_fst.tendsto _ |>.comp ht,
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp ht,
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp ht⟩

private lemma tendsto_diff_of_sq_tendsto {n : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu : Tendsto (fun t ↦ ‖u (t + 1) - u t‖ ^ 2) atTop (nhds 0)) :
    Tendsto (fun t ↦ u (t + 1) - u t) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hu).congr
      fun t ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_step_and_prev_of_sq {n : ℕ} {u : ℕ → EuclideanSpace ℝ (Fin n)}
    {tSub : ℕ → ℕ} {u₀ : EuclideanSpace ℝ (Fin n)}
    (hsq : Tendsto (fun t ↦ ‖u (t + 1) - u t‖ ^ 2) atTop (nhds 0))
    (htTop : Tendsto tSub atTop atTop) (ht1 : ∀ i, 1 ≤ tSub i)
    (hu : Tendsto (fun i ↦ u (tSub i)) atTop (nhds u₀)) :
    Tendsto (fun i ↦ u (tSub i) - u (tSub i - 1)) atTop (nhds 0) ∧
      Tendsto (fun i ↦ u (tSub i - 1)) atTop (nhds u₀) := by
  have hstep : Tendsto (fun i ↦ u (tSub i) - u (tSub i - 1)) atTop (nhds 0) :=
    ((tendsto_diff_of_sq_tendsto hsq).comp (tendsto_sub_one_atTop htTop)).congr
      fun i ↦ by dsimp; rw [Nat.sub_add_cancel (ht1 i)]
  exact ⟨hstep, by simpa using (hu.sub hstep).congr fun i ↦ sub_sub_cancel _ _⟩

/-! ### 2. Primal-Dual Iteration Optimality Conditions -/

section IterationOptimality

private lemma hasFDerivAt_ySubproblemSmooth {n : ℕ} (MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (xCurr zCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt
      (fun y' ↦ ⟪zCurr, y'⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y'‖ ^ 2)
      (innerSL ℝ (zCurr - βCurr • (MBarNext.toEuclideanLin xCurr - y))) y := by
  let u₀ := MBarNext.toEuclideanLin xCurr
  have hq := (HasFDerivAt.comp y (hasFDerivAt_half_norm_sq (y - u₀))
    ((hasFDerivAt_id y).sub_const u₀)).const_mul βCurr
  refine (((innerSL ℝ zCurr).hasFDerivAt.add hq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y' ↦ by dsimp; rw [norm_sub_rev u₀ y']; ring)).congr_fderiv
    ?_
  ext v; simp [u₀]; ring

/-- Single-step primal-dual stationarity and primal-residual identities for an `IsMetaISADStep`
transition when $h, \phi \in C^1$ and $P$ is proper. -/
theorem IsMetaISADStep.step_optimality {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {MBarNext : Matrix (Fin n) (Fin n) ℝ} {βCurr : ℝ}
    {xCurr xNext yNext zCurr zNext : EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 1 h)
    (hφ : ContDiff ℝ 1 φ) (hP : IsProperEReal P)
    (hstep : IsMetaISADStep h P φ MBarNext βCurr xCurr xNext yNext zCurr zNext) :
    let w := zNext + βCurr • MBarNext.toEuclideanLin (xNext - xCurr)
    (-w ∈ VariationalAnalysis.innerLimitingSubdiff P yNext ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingSubdiff P yNext + ({w} : Set _)) ∧
    gradient h xNext - MBarNextᵀ.toEuclideanLin zNext = -gradient φ xNext + gradient φ xCurr ∧
    MBarNext.toEuclideanLin xNext - yNext = βCurr⁻¹ • (zCurr - zNext) := by
  intro w; rw [isMetaISADStep_def] at hstep
  obtain ⟨hβ_pos, hy_top, hy_min, hx_crit, hz_eq⟩ := hstep
  have hy_bot : P yNext ≠ ⊥ := (isProperEReal_iff.mp hP).1 yNext
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y' ↦
    ⟪zCurr, y'⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y'‖ ^ 2
  have hψ_eq : P yNext + (q yNext : EReal) = (((P yNext).toReal + q yNext : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add]
  have h0_sub := VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
    (by rw [hψ_eq]; exact EReal.coe_ne_bot _) (by rw [hψ_eq]; exact EReal.coe_ne_top _)
    Filter.univ_mem hy_min
  have hq_cd : ContDiff ℝ 1 q := (innerSL ℝ zCurr).contDiff.add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)))
  have hsub_P :=
    (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cd.contDiffAt).mp h0_sub
  rw [(hasFDerivAt_ySubproblemSmooth MBarNext xCurr zCurr βCurr yNext).fderiv,
    show zCurr - βCurr • (MBarNext.toEuclideanLin xCurr - yNext) = w by
      dsimp only [w]; rw [hz_eq, map_sub]; module,
    zero_sub, ← map_neg] at hsub_P
  have hg_grad0 := (mem_criticalSetReal_iff_gradient_eq_zero
    (contDiff_xSubproblemObj MBarNext yNext zCurr xCurr βCurr hh hφ le_rfl).contDiffAt).mp hx_crit
  rw [gradient_xSubproblemObj MBarNext yNext zCurr xCurr xNext βCurr
    (hh.differentiable one_ne_zero xNext) (hφ.differentiable one_ne_zero xNext)
    (hφ.differentiable one_ne_zero xCurr)] at hg_grad0
  have hx_eq : gradient h xNext - MBarNextᵀ.toEuclideanLin zNext =
      -gradient φ xNext + gradient φ xCurr := by
    rw [show MBarNextᵀ.toEuclideanLin zNext = MBarNextᵀ.toEuclideanLin zCurr -
      βCurr • MBarNextᵀ.toEuclideanLin (MBarNext.toEuclideanLin xNext - yNext) by
      rw [hz_eq, map_sub, map_smul]]
    exact eq_of_sub_eq_zero (by convert hg_grad0 using 1; abel)
  have hres : MBarNext.toEuclideanLin xNext - yNext = βCurr⁻¹ • (zCurr - zNext) := by
    rw [show zCurr - zNext = βCurr • (MBarNext.toEuclideanLin xNext - yNext) by rw [hz_eq]; abel,
      smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
  exact ⟨⟨hsub_P, ⟨-w, hsub_P, w, rfl, neg_add_cancel w⟩⟩, hx_eq, hres⟩

/-- Iteration optimality relations along every step $t \ge 0$ of an `IsMetaISADRun` trajectory. -/
theorem IsMetaISADRun.step_optimality {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 φ)
    (hP : IsProperEReal P) (hrun : IsMetaISADRun h P φ MBar β x y z) (t : ℕ) :
    let w := z (t + 1) + β t • (MBar (t + 1)).toEuclideanLin (x (t + 1) - x t)
    (-w ∈ VariationalAnalysis.innerLimitingSubdiff P (y (t + 1)) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingSubdiff P (y (t + 1)) + ({w} : Set _)) ∧
    gradient h (x (t + 1)) - (MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) =
      -gradient φ (x (t + 1)) + gradient φ (x t) ∧
    (MBar (t + 1)).toEuclideanLin (x (t + 1)) - y (t + 1) = (β t)⁻¹ • (z t - z (t + 1)) :=
  (isMetaISADRun_step hrun t).step_optimality hh hφ hP

end IterationOptimality

/-! ### 3. Accumulation-Point KKT Stationarity and Composite Criticality Bridge -/

section ClusterPointStationarity

private lemma exists_subseq_P_lower_bound {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    (hP_bot : ∀ u, P u ≠ ⊥) (hlsc : LowerSemicontinuous P)
    {ySub : ℕ → EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy_sub : Tendsto ySub atTop (nhds y₀)) (hy_top : ∀ j, P (ySub j) ≠ ⊤) :
    ∃ m_P : ℝ, ∀ᶠ j in atTop, m_P ≤ (P (ySub j)).toReal := by
  have ⟨m_P, hlt⟩ : ∃ m_P : ℝ, (m_P : EReal) < P y₀ := by
    by_cases htop : P y₀ = ⊤
    · exact ⟨0, by simp [htop]⟩
    · exact ⟨(P y₀).toReal - 1, by
        rw [← EReal.coe_toReal htop (hP_bot y₀), EReal.coe_lt_coe_iff]; exact sub_one_lt _⟩
  refine ⟨m_P, (hy_sub.eventually ((lowerSemicontinuous_iff_isOpen_preimage.mp hlsc
    (m_P : EReal)).mem_nhds hlt)).mono fun j hj ↦ ?_⟩
  change (m_P : EReal) < P (ySub j) at hj
  rw [← EReal.coe_toReal (hy_top j) (hP_bot _), EReal.coe_lt_coe_iff] at hj; exact hj.le

/-- Deterministic pathwise KKT stationarity at any accumulation point $(x^*, y^*, z^*)$ of a
bounded `Meta-ISAD` trajectory whose consecutive step differences converge to zero, once the
penalty sequence stabilizes and $\bar{M}^t \to A$. -/
theorem metaISAD_clusterPt_kkt_of_step_tendsto {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {xStar yStar zStar : EuclideanSpace ℝ (Fin n)}
    (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 φ) (hP : IsProperEReal P)
    (hlsc : LowerSemicontinuous P) (hrun : IsMetaISADRun h P φ MBar β x y z)
    (hstab : ∃ K_stable : ℕ, ∀ k > K_stable, β k = β K_stable)
    (htendM : Tendsto MBar atTop (nhds A))
    (hstep0 : Tendsto
      (fun t ↦ ‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖z (t + 1) - z t‖ ^ 2)
      atTop (nhds 0)) (hbdd : IsBoundedTrajectory x y z)
    (hcluster : MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x t, y t, z t))) :
    -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
      gradient h xStar = Aᵀ.toEuclideanLin zStar ∧ A.toEuclideanLin xStar = yStar := by
  obtain ⟨K_stable, hK_stab⟩ := hstab; let βBar : ℝ := β K_stable
  obtain ⟨tSub, htSub_mono, htSub_ge, hx_tend, hy_tend, hz_tend⟩ :=
    exists_subseq_ge_tendsto hcluster (K_stable + 2)
  have ht1 : ∀ i, 1 ≤ tSub i := fun i ↦ by have := htSub_ge i; omega
  have hsucc_prev : ∀ i, tSub i - 1 + 1 = tSub i := fun i ↦ Nat.sub_add_cancel (ht1 i)
  obtain ⟨hx_step_sub, hx_prev_tend⟩ := tendsto_step_and_prev_of_sq
    (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun t ↦ by linarith [sq_nonneg ‖y (t + 1) - y t‖, sq_nonneg ‖z (t + 1) - z t‖]) hstep0)
    htSub_mono.tendsto_atTop ht1 hx_tend
  obtain ⟨hz_step_sub, hz_prev_tend⟩ := tendsto_step_and_prev_of_sq
    (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun t ↦ by linarith [sq_nonneg ‖x (t + 1) - x t‖, sq_nonneg ‖y (t + 1) - y t‖]) hstep0)
    htSub_mono.tendsto_atTop ht1 hz_tend
  have hM_sub : Tendsto (fun i ↦ MBar (tSub i)) atTop (nhds A) :=
    htendM.comp htSub_mono.tendsto_atTop
  have hβ_sub : ∀ i, β (tSub i - 1) = βBar :=
    fun i ↦ hK_stab (tSub i - 1) (by have := htSub_ge i; omega)
  have hpart2 : gradient h xStar = Aᵀ.toEuclideanLin zStar := by
    have hc := continuous_gradient_of_contDiff_one hφ
    have hrhs : Tendsto (fun i ↦ -gradient φ (x (tSub i)) + gradient φ (x (tSub i - 1)))
        atTop (nhds 0) := by
      simpa using ((hc.tendsto xStar |>.comp hx_tend).neg).add
        (hc.tendsto xStar |>.comp hx_prev_tend)
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((continuous_gradient_of_contDiff_one hh).tendsto xStar |>.comp hx_tend).sub
        (tendsto_toEuclideanLin (continuous_id.matrix_transpose.tendsto A |>.comp hM_sub)
          hz_tend))
      (hrhs.congr fun i ↦ by
        simpa [hsucc_prev i] using (hrun.step_optimality hh hφ hP (tSub i - 1)).2.1.symm))
  have hpart3 : A.toEuclideanLin xStar = yStar := sub_eq_zero.mp <| tendsto_nhds_unique
    ((tendsto_toEuclideanLin hM_sub hx_tend).sub hy_tend)
    ((by simpa using hz_step_sub.neg.const_smul βBar⁻¹ :
      Tendsto (fun i ↦ βBar⁻¹ • (z (tSub i - 1) - z (tSub i))) atTop (nhds 0)).congr fun i ↦ by
      simpa [hsucc_prev i, hβ_sub i] using (hrun.step_optimality hh hφ hP (tSub i - 1)).2.2.symm)
  refine ⟨?_, hpart2, hpart3⟩
  have hβBar_pos : 0 < βBar := (isMetaISADStep_def .. ▸ isMetaISADRun_step hrun K_stable).1
  obtain ⟨hP_bot, yTilde, hyTilde_top⟩ := isProperEReal_iff.mp hP
  obtain ⟨D, hD_pos, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hM_sub.norm 1 zero_lt_one
  let cSub : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun i y' ↦
    ⟪z (tSub i - 1), y'⟫_ℝ +
      (βBar / 2) * ‖(MBar (tSub i)).toEuclideanLin (x (tSub i - 1)) - y'‖ ^ 2
  have hy_sub_top : ∀ i, P (y (tSub i)) ≠ ⊤ := fun i ↦ isMetaISADRun_y_ne_top hrun (ht1 i)
  have hy_sub_min : ∀ i y', P y' ≠ ⊤ →
      (P (y (tSub i))).toReal + cSub i (y (tSub i)) ≤ (P y').toReal + cSub i y' := fun i y' hy' ↦
    real_add_le_of_ereal_le hP_bot (hy_sub_top i) hy' <| by
      have hs := isMetaISADRun_step hrun (tSub i - 1)
      rw [isMetaISADStep_def, hsucc_prev i, hβ_sub i] at hs; exact hs.2.2.1 (Set.mem_univ y')
  let U : ℝ :=
    (P yTilde).toReal + (D * ‖yTilde‖ + (βBar / 2) * ((‖A‖ + 1) * D + ‖yTilde‖) ^ 2) + D ^ 2
  have hP_sub_ub : ∀ i ≥ N₀, (P (y (tSub i))).toReal ≤ U := fun i hi ↦ by
    have hMi : ‖MBar (tSub i)‖ ≤ ‖A‖ + 1 := by
      have hd := hN₀ i hi; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have hlo_c : -(D ^ 2) ≤ cSub i (y (tSub i)) := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (z (tSub i - 1)) (y (tSub i)))
      have hmul := mul_le_mul (hD (tSub i - 1)).2.2 (hD (tSub i)).2.1 (norm_nonneg _) hD_pos.le
      have hnn : 0 ≤ (βBar / 2) *
          ‖(MBar (tSub i)).toEuclideanLin (x (tSub i - 1)) - y (tSub i)‖ ^ 2 := by positivity
      dsimp only [cSub]; linarith [show D * D = D ^ 2 by ring]
    have hhi_c : cSub i yTilde ≤ D * ‖yTilde‖ + (βBar / 2) * ((‖A‖ + 1) * D + ‖yTilde‖) ^ 2 := by
      have hcs := (real_inner_le_norm (z (tSub i - 1)) yTilde).trans
        (mul_le_mul_of_nonneg_right (hD (tSub i - 1)).2.2 (norm_nonneg yTilde))
      have hns := (norm_sub_le ((MBar (tSub i)).toEuclideanLin (x (tSub i - 1))) yTilde).trans
        (add_le_add ((norm_toEuclideanLin_le_local _ _).trans
          (mul_le_mul hMi (hD (tSub i - 1)).1 (norm_nonneg _) (by positivity))) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hns 2
      dsimp only [cSub]; linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ βBar / 2)]
    have hmin := hy_sub_min i yTilde hyTilde_top; dsimp only [U]; linarith
  have hyStar_top : P yStar ≠ ⊤ := fun htop ↦ by
    obtain ⟨i, hiN₀, hiU⟩ := (Filter.eventually_ge_atTop N₀ |>.and
      (hy_tend.eventually ((lowerSemicontinuous_iff_isOpen_preimage.mp hlsc (U : EReal)).mem_nhds
        (by simp [htop] : yStar ∈ {y' | (U : EReal) < P y'})))).exists
    change (U : EReal) < P (y (tSub i)) at hiU
    rw [← EReal.coe_toReal (hy_sub_top i) (hP_bot _), EReal.coe_lt_coe_iff] at hiU
    linarith [hP_sub_ub i hiN₀]
  have hc_diff_zero : Tendsto (fun i ↦ cSub i yStar - cSub i (y (tSub i))) atTop (nhds 0) := by
    let cLim : ℝ := ⟪zStar, yStar⟫_ℝ + (βBar / 2) * ‖A.toEuclideanLin xStar - yStar‖ ^ 2
    have hMx := tendsto_toEuclideanLin hM_sub hx_prev_tend
    simpa using ((hz_prev_tend.inner tendsto_const_nhds).add <|
      (((hMx.sub tendsto_const_nhds).norm).pow 2).const_mul (βBar / 2) :
      Tendsto (fun i ↦ cSub i yStar) atTop (nhds cLim)).sub
      ((hz_prev_tend.inner hy_tend).add <| (((hMx.sub hy_tend).norm).pow 2).const_mul (βBar / 2))
  have hP_val_tend : Tendsto (fun i ↦ (P (y (tSub i))).toReal) atTop (nhds (P yStar).toReal) := by
    rw [tendsto_order]; refine ⟨fun r hr ↦ ?_, fun s hs ↦ ?_⟩
    · have hrE : (r : EReal) < P yStar := by
        rw [← EReal.coe_toReal hyStar_top (hP_bot yStar), EReal.coe_lt_coe_iff]; exact hr
      filter_upwards [hy_tend.eventually
        ((lowerSemicontinuous_iff_isOpen_preimage.mp hlsc (r : EReal)).mem_nhds hrE)] with i hi
      change (r : EReal) < P (y (tSub i)) at hi
      rwa [← EReal.coe_toReal (hy_sub_top i) (hP_bot _), EReal.coe_lt_coe_iff] at hi
    · filter_upwards [(tendsto_order.mp (by simpa using tendsto_const_nhds.add hc_diff_zero :
        Tendsto (fun i ↦ (P yStar).toReal + (cSub i yStar - cSub i (y (tSub i)))) atTop
          (nhds (P yStar).toReal))).2 s hs] with i hi
      linarith [hy_sub_min i yStar hyStar_top]
  let gSub : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦
    -(z (tSub i) + βBar • (MBar (tSub i)).toEuclideanLin (x (tSub i) - x (tSub i - 1)))
  have hg_tend : Tendsto (fun i ↦ innerSL ℝ (gSub i)) atTop (nhds (innerSL ℝ (-zStar))) :=
    (innerSL ℝ).continuous.tendsto (-zStar) |>.comp (by
      simpa [gSub] using (hz_tend.add ((by simpa using tendsto_toEuclideanLin hM_sub hx_step_sub :
        Tendsto (fun i ↦ (MBar (tSub i)).toEuclideanLin (x (tSub i) - x (tSub i - 1))) atTop
          (nhds 0)).const_smul βBar)).neg)
  exact VariationalAnalysis.mem_innerLimitingSubdiff_iff.mpr
    (VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hP_bot yStar) hyStar_top
      (fun i ↦ VariationalAnalysis.mem_innerLimitingSubdiff_iff.mp (by
        simpa [gSub, hsucc_prev i, hβ_sub i] using
          (hrun.step_optimality hh hφ hP (tSub i - 1)).1.1))
      hy_tend hP_val_tend hg_tend)

/-- Composite criticality bridge: when $\lambda_{\min}(A^T A) > 0$ on $\mathbb{R}^{n \times n}$
and $h \in C^1$, the KKT conditions $-z^* \in \partial P(y^*)$, $\nabla h(x^*) = A^T z^*$, and
$A x^* = y^*$ imply $x^* \in \mathrm{Crit}(h + P \circ A)$. -/
theorem mem_criticalSet_compositeObj_of_kkt {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {xStar yStar zStar : EuclideanSpace ℝ (Fin n)}
    (hσ : 0 < gramMinEig A) (hh : ContDiff ℝ 1 h)
    (hz : -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar)
    (hx : gradient h xStar = Aᵀ.toEuclideanLin zStar) (hy : A.toEuclideanLin xStar = yStar) :
    xStar ∈ criticalSet (compositeObj h P A) := by
  let e := A.toEuclideanCLE (det_ne_zero_of_gramMinEig_pos hσ)
  have hcomp_eq : compositeObj h P A = fun x ↦ (P ∘ e) x + (h x : EReal) := by
    ext x; simp [compositeObj_apply, e, Matrix.toEuclideanCLE_apply, add_comm]
  rw [mem_criticalSet_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero, hcomp_eq,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hh.contDiffAt]
  have hfderiv : fderiv ℝ h xStar = innerSL ℝ (gradient h xStar) := by
    rw [(hasGradientAt_iff_hasFDerivAt.mp
      (hh.differentiable one_ne_zero xStar).hasGradientAt).fderiv]; ext v; rfl
  have hclm : (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) - fderiv ℝ h xStar =
      (innerSL ℝ (-zStar)).comp (e : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
    rw [hfderiv, hx, zero_sub]; ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearEquiv.coe_coe, e, inner_neg_left, Matrix.toEuclideanCLE_apply]
    rw [inner_toEuclideanLin_eq_transpose A zStar v]
  rw [hclm, VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e]
  rwa [show e xStar = yStar by dsimp only [e]; rw [Matrix.toEuclideanCLE_apply, hy]]

/-- Almost-sure stochastic KKT stationarity and composite limiting criticality for accumulation
points of `Meta-ISAD` under almost-sure vanishing step sizes, sample-mean convergence, penalty
stabilization, and bounded trajectories. -/
theorem metaISAD_clusterPt_kkt_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {MBar : Ω → ℕ → Matrix (Fin n) (Fin n) ℝ} {β : Ω → ℕ → ℝ}
    {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 1 h) (hφ : ContDiff ℝ 1 φ)
    (hP : IsProperEReal P) (hlsc : LowerSemicontinuous P) (hrank : HasFullRankExpectation μ M₀)
    (hrun : ∀ᵐ ω ∂μ, IsMetaISADRun h P φ (MBar ω) (β ω) (x ω) (y ω) (z ω))
    (hstab : ∀ᵐ ω ∂μ, ∃ K_stable : ℕ, ∀ k > K_stable, β ω k = β ω K_stable)
    (htendM : ∀ᵐ ω ∂μ, Tendsto (MBar ω) atTop (nhds (expectedMatrix μ M₀)))
    (hstep0 : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 +
      ‖y ω (t + 1) - y ω t‖ ^ 2 + ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0))
    (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, ∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
        -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
          gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
          (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
          xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀)) := by
  have hσ := hasFullRankExpectation_iff.mp hrank
  filter_upwards [hrun, hstab, htendM, hstep0, hbdd]
    with ω hω_run hω_stab hω_M hω_step hω_bdd xStar yStar zStar hcl
  obtain ⟨h1, h2, h3⟩ := metaISAD_clusterPt_kkt_of_step_tendsto hh hφ hP hlsc
    hω_run hω_stab hω_M hω_step hω_bdd hcl
  exact ⟨h1, h2, h3, mem_criticalSet_compositeObj_of_kkt hσ hh h1 h2 h3⟩

end ClusterPointStationarity

/-! ### 4. Convergence Milestones 1–4 -/

section Milestones

private lemma gramMinEig_le_transpose {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    gramMinEig A ≤ gramMinEig Aᵀ := by
  rcases eq_or_lt_of_le (gramMinEig_nonneg Aᵀ) with h0 | hpos
  · have hrank_ne : A.rank ≠ n := fun hr ↦ (by linarith : ¬ 0 < gramMinEig Aᵀ)
      (gramMinEig_pos_iff_rank_eq.mpr ((Matrix.rank_transpose A).trans hr))
    linarith [gramMinEig_nonneg A,
      (mt gramMinEig_pos_iff_rank_eq.mp hrank_ne : ¬ 0 < gramMinEig A)]
  · let hH := Matrix.isHermitian_conjTranspose_mul_self Aᵀ
    obtain ⟨i, hi⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    let u := hH.eigenvectorBasis i; have hunorm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hw_eig : ((Aᵀ)ᴴ * Aᵀ).toEuclideanLin u = gramMinEig Aᵀ • u := by
      dsimp only [u]; rw [hH.toEuclideanLin_eigenvectorBasis, gramMinEig_def, ← hi]; rfl
    have hw_sq : ‖Aᵀ.toEuclideanLin u‖ ^ 2 = gramMinEig Aᵀ := by
      rw [← real_inner_self_eq_norm_sq, show ⟪Aᵀ.toEuclideanLin u, Aᵀ.toEuclideanLin u⟫_ℝ =
        ⟪u, ((Aᵀ)ᴴ * Aᵀ).toEuclideanLin u⟫_ℝ by
        simpa using Matrix.inner_toEuclideanLin_toEuclideanLin Aᵀ 1 u,
        hw_eig, inner_smul_right, real_inner_self_eq_norm_sq, hunorm, one_pow, mul_one]
    have hct : (Aᵀ)ᴴ * Aᵀ = A * Aᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hmul : A.toEuclideanLin (Aᵀ.toEuclideanLin u) = (A * Aᵀ).toEuclideanLin u :=
      WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec u.ofLp A Aᵀ)
    have hlo := (gramMinEig_mul_norm_sq_le A (Aᵀ.toEuclideanLin u)).1
    rw [hw_sq, hmul, ← hct, hw_eig, norm_smul, Real.norm_eq_abs, hunorm, mul_one,
      sq_abs, sq] at hlo
    exact le_of_mul_le_mul_right hlo hpos

/-- Equality $\lambda_{\min}(A A^T) = \lambda_{\min}(A^T A)$ for square matrices
$A \in \mathbb{R}^{n \times n}$, together with the lower bound
$\lambda_{\min}(A^T A)\|v\|^2 \le \|A^T v\|^2$. -/
theorem gramMinEig_transpose {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    gramMinEig Aᵀ = gramMinEig A ∧
      ∀ v : EuclideanSpace ℝ (Fin n), gramMinEig A * ‖v‖ ^ 2 ≤ ‖Aᵀ.toEuclideanLin v‖ ^ 2 := by
  have heq := le_antisymm (by simpa using gramMinEig_le_transpose Aᵀ) (gramMinEig_le_transpose A)
  exact ⟨heq, fun v ↦ heq ▸ (gramMinEig_mul_norm_sq_le Aᵀ v).1⟩

/-- Milestone 1: upper bound on $\|z_{t+1} - z_t\|^2$ for $t \ge 1$ in terms of consecutive primal
step norms $\|x_{t+1} - x_t\|^2$, $\|x_t - x_{t-1}\|^2$, squared empirical Lipschitz constants of
$\nabla h + \nabla \phi$ and $\nabla \phi$, and dual estimation errors. -/
theorem milestone1_dual_step_sq_le {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ)
    (hP : IsProperEReal P) (hσ : 0 < gramMinEig A) (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsMetaISADRun h P φ MBar β x y z) {t : ℕ} (ht : 1 ≤ t) :
    let σ := gramMinEig A
    let μ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
    let ν := empiricalLipschitz (gradient φ) x ^ 2
    ‖z (t + 1) - z t‖ ^ 2 ≤
      (4 * μ / σ) * ‖x (t + 1) - x t‖ ^ 2 + (4 * ν / σ) * ‖x t - x (t - 1)‖ ^ 2 +
        (2 / σ) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
          ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 := by
  intro σ μ ν
  have hh1 := hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hφ1 := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  obtain ⟨hfin_sum, hfin_φ⟩ :=
    eEmpiricalLipschitz_gradient_add_ne_top_of_isBoundedTrajectory hh hφ hbdd
  have hopt_t := (hrun.step_optimality hh1 hφ1 hP t).2.1
  have hopt_prev := (hrun.step_optimality hh1 hφ1 hP (t - 1)).2.1
  rw [Nat.sub_add_cancel ht] at hopt_prev
  let u₁ := (gradient h (x (t + 1)) + gradient φ (x (t + 1))) -
    (gradient h (x t) + gradient φ (x t))
  let u₂ := gradient φ (x t) - gradient φ (x (t - 1))
  have hu₁_sq : ‖u₁‖ ^ 2 ≤ μ * ‖x (t + 1) - x t‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_empiricalLipschitz_mul
      (fun u ↦ gradient h u + gradient φ u) hfin_sum t) 2).trans_eq (by dsimp [μ]; ring)
  have hu₂_sq : ‖u₂‖ ^ 2 ≤ ν * ‖x t - x (t - 1)‖ ^ 2 := by
    have hsec := norm_sub_le_empiricalLipschitz_mul (gradient φ) hfin_φ (t - 1)
    rw [Nat.sub_add_cancel ht] at hsec
    exact (pow_le_pow_left₀ (norm_nonneg _) hsec 2).trans_eq (by dsimp [ν]; ring)
  have hMz_sq : ‖(MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) -
      (MBar t)ᵀ.toEuclideanLin (z t)‖ ^ 2 ≤
      2 * μ * ‖x (t + 1) - x t‖ ^ 2 + 2 * ν * ‖x t - x (t - 1)‖ ^ 2 := by
    have h1 : (MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) =
        gradient h (x (t + 1)) + gradient φ (x (t + 1)) - gradient φ (x t) := by
      rw [← sub_eq_zero] at hopt_t ⊢; convert neg_eq_zero.mpr hopt_t using 1; abel
    have h2 : (MBar t)ᵀ.toEuclideanLin (z t) =
        gradient h (x t) + gradient φ (x t) - gradient φ (x (t - 1)) := by
      rw [← sub_eq_zero] at hopt_prev ⊢; convert neg_eq_zero.mpr hopt_prev using 1; abel
    have heq : (MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) - (MBar t)ᵀ.toEuclideanLin (z t) =
        u₁ - u₂ := by rw [h1, h2]; dsimp [u₁, u₂]; abel
    have hle := pow_le_pow_left₀ (norm_nonneg _) (heq ▸ norm_sub_le u₁ u₂) 2
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖)]
  let errSum := ‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
    ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖
  have hAT_norm : ‖Aᵀ.toEuclideanLin (z (t + 1) - z t)‖ ≤
      ‖(MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) - (MBar t)ᵀ.toEuclideanLin (z t)‖ + errSum := by
    rw [show Aᵀ.toEuclideanLin (z (t + 1) - z t) =
        ((MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) - (MBar t)ᵀ.toEuclideanLin (z t)) -
          (MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1)) +
          (MBar t - A)ᵀ.toEuclideanLin (z t) by
      simp only [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans_eq
      (by dsimp only [errSum]; ring)
  have hlo := (gramMinEig_transpose A).2 (z (t + 1) - z t)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hAT_norm 2
  have hsq2 : (‖(MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) -
        (MBar t)ᵀ.toEuclideanLin (z t)‖ + errSum) ^ 2 ≤
      2 * ‖(MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) - (MBar t)ᵀ.toEuclideanLin (z t)‖ ^ 2 +
        2 * errSum ^ 2 := by
    nlinarith [sq_nonneg
      (‖(MBar (t + 1))ᵀ.toEuclideanLin (z (t + 1)) - (MBar t)ᵀ.toEuclideanLin (z t)‖ - errSum)]
  have hcomb : σ * ‖z (t + 1) - z t‖ ^ 2 ≤
      4 * μ * ‖x (t + 1) - x t‖ ^ 2 + 4 * ν * ‖x t - x (t - 1)‖ ^ 2 + 2 * errSum ^ 2 := by
    have h1 := (hlo.trans hsq).trans hsq2; dsimp only [σ]; linarith
  exact ((le_div_iff₀' hσ).mpr hcomb).trans_eq (by dsimp only [errSum]; ring)

/-- Milestone 2: vanishing primal steps $\|x_{t+1} - x_t\|^2 \to 0$ imply joint primal-dual step
vanishing $\|x_{t+1} - x_t\|^2 + \|y_{t+1} - y_t\|^2 + \|z_{t+1} - z_t\|^2 \to 0$ when
$\bar{M}^t \to A$ with $\lambda_{\min}(A^T A) > 0$, $\beta_t$ stabilizes, and the trajectory is
bounded. -/
theorem milestone2_all_steps_tendsto_zero {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ)
    (hP : IsProperEReal P) (hσ : 0 < gramMinEig A) (hrun : IsMetaISADRun h P φ MBar β x y z)
    (hstab : ∃ K_stable : ℕ, ∀ k > K_stable, β k = β K_stable)
    (htendM : Tendsto MBar atTop (nhds A)) (hbdd : IsBoundedTrajectory x y z)
    (hx_sq : Tendsto (fun t ↦ ‖x (t + 1) - x t‖ ^ 2) atTop (nhds 0)) :
    Tendsto (fun t ↦ ‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖z (t + 1) - z t‖ ^ 2)
      atTop (nhds 0) := by
  obtain ⟨K_stable, hK_stab⟩ := hstab
  obtain ⟨D, -, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
  have hM_err := tendsto_iff_norm_sub_tendsto_zero.mp htendM
  have hδz : Tendsto (fun t ↦ ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ (norm_transpose_toEuclideanLin_le _ _).trans
      (mul_le_mul_of_nonneg_left (hD t).2.2 (norm_nonneg _))) (by simpa using hM_err.mul_const D)
  have hx_prev_sq : Tendsto (fun t ↦ ‖x t - x (t - 1)‖ ^ 2) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <| hx_sq.congr fun t ↦ by simp
  let σ := gramMinEig A
  let μ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
  let ν := empiricalLipschitz (gradient φ) x ^ 2
  have hz_sq : Tendsto (fun t ↦ ‖z (t + 1) - z t‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((Filter.eventually_ge_atTop 1).mono fun t ht ↦
        milestone1_dual_step_sq_le hh hφ hP hσ hbdd hrun ht) (by
        simpa using ((hx_sq.const_mul (4 * μ / σ)).add (hx_prev_sq.const_mul (4 * ν / σ))).add
          (((((tendsto_add_atTop_iff_nat 1).mpr hδz).add hδz).pow 2).const_mul (2 / σ)))
  have hx_diff := tendsto_diff_of_sq_tendsto hx_sq
  have hz_diff := tendsto_diff_of_sq_tendsto hz_sq
  have hz_prev_diff : Tendsto (fun t ↦ z t - z (t - 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp <| hz_diff.congr fun t ↦ by simp
  have hδx : Tendsto (fun t ↦ (MBar t - A).toEuclideanLin (x t)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ (norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul_of_nonneg_left (hD t).1 (norm_nonneg _))) (by simpa using hM_err.mul_const D)
  let βBar := β K_stable
  have hy_rhs : Tendsto (fun t ↦ A.toEuclideanLin (x (t + 1) - x t) +
      (MBar (t + 1) - A).toEuclideanLin (x (t + 1)) - (MBar t - A).toEuclideanLin (x t) +
      βBar⁻¹ • (z (t + 1) - z t) - βBar⁻¹ • (z t - z (t - 1))) atTop (nhds 0) := by
    have hAx : Tendsto (fun t ↦ A.toEuclideanLin (x (t + 1) - x t)) atTop (nhds 0) := by
      simpa using tendsto_toEuclideanLin tendsto_const_nhds hx_diff
    simpa using (((hAx.add ((tendsto_add_atTop_iff_nat 1).mpr hδx)).sub hδx).add
      (hz_diff.const_smul βBar⁻¹)).sub (hz_prev_diff.const_smul βBar⁻¹)
  have hy_diff : Tendsto (fun t ↦ y (t + 1) - y t) atTop (nhds 0) := by
    refine hy_rhs.congr' ((Filter.eventually_ge_atTop (K_stable + 2)).mono fun t ht ↦ ?_)
    have hr1 := (hrun.step_optimality (hh.of_le (by norm_num)) (hφ.of_le (by norm_num)) hP t).2.2
    have hr2 :=
      (hrun.step_optimality (hh.of_le (by norm_num)) (hφ.of_le (by norm_num)) hP (t - 1)).2.2
    rw [hK_stab t (by omega)] at hr1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), hK_stab (t - 1) (by omega)] at hr2
    dsimp only; rw [eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hr1).symm,
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hr2).symm]
    simp only [map_sub, LinearMap.sub_apply, smul_sub]; abel
  simpa using (hx_sq.add (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hy_diff).pow 2 :
    Tendsto (fun t ↦ ‖y (t + 1) - y t‖ ^ 2) atTop (nhds 0))).add hz_sq

/-- Matrix-update drift $e_{t+1} = \mathcal{L}_{\bar{\beta}}(x_t, y_t, z_t; \bar{M}^{t+1}) -
\mathcal{L}_{\bar{\beta}}(x_t, y_t, z_t; \bar{M}^t)$ of the Augmented Lagrangian between
consecutive sample-mean matrices. -/
def augLagrangianMatrixStep {n : ℕ} (βBar : ℝ) (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  ⟪z t, (MBar t - MBar (t + 1)).toEuclideanLin (x t)⟫_ℝ + (βBar / 2) *
    (‖(MBar (t + 1)).toEuclideanLin (x t) - y t‖ ^ 2 - ‖(MBar t).toEuclideanLin (x t) - y t‖ ^ 2)

theorem augLagrangianMatrixStep_def {n : ℕ} (βBar : ℝ) (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    augLagrangianMatrixStep βBar MBar x y z t =
      ⟪z t, (MBar t - MBar (t + 1)).toEuclideanLin (x t)⟫_ℝ + (βBar / 2) *
        (‖(MBar (t + 1)).toEuclideanLin (x t) - y t‖ ^ 2 -
          ‖(MBar t).toEuclideanLin (x t) - y t‖ ^ 2) := by rfl

@[simp, grind =]
theorem augLagrangianMatrixStep_apply {n : ℕ} (βBar : ℝ) (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    augLagrangianMatrixStep βBar MBar x y z t =
      ⟪z t, (MBar t - MBar (t + 1)).toEuclideanLin (x t)⟫_ℝ + (βBar / 2) *
        (‖(MBar (t + 1)).toEuclideanLin (x t) - y t‖ ^ 2 -
          ‖(MBar t).toEuclideanLin (x t) - y t‖ ^ 2) := by rfl

/-- Exact identification of `augLagrangianMatrixStep` with the real Augmented Lagrangian
difference at any iterate with finite $P(y_t)$. -/
theorem augLagrangian_toReal_sub_matrix_eq {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (P : EuclideanSpace ℝ (Fin n) → EReal) (βBar : ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ)
    (hbot : P (y t) ≠ ⊥) (htop : P (y t) ≠ ⊤) :
    (augLagrangian h P βBar (MBar (t + 1)) (x t) (y t) (z t)).toReal -
        (augLagrangian h P βBar (MBar t) (x t) (y t) (z t)).toReal =
      augLagrangianMatrixStep βBar MBar x y z t := by
  rw [toReal_augLagrangian h P βBar (MBar (t + 1)) (x t) (y t) (z t) hbot htop,
    toReal_augLagrangian h P βBar (MBar t) (x t) (y t) (z t) hbot htop,
    augLagrangianSmoothPart_def, augLagrangianSmoothPart_def, augLagrangianMatrixStep_def,
    map_sub, LinearMap.sub_apply, inner_sub_right, inner_sub_right, inner_sub_right]; ring

/-- Algebraic decomposition of `augLagrangianMatrixStep` around a reference matrix $A$ in terms of
$\bar{M}^{t+1} - \bar{M}^t$ and estimation errors $\delta_k = \bar{M}^k - A$. -/
theorem augLagrangianMatrixStep_eq_expansion {n : ℕ} (βBar : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    augLagrangianMatrixStep βBar MBar x y z t =
      ⟪z t, (MBar t - MBar (t + 1)).toEuclideanLin (x t)⟫_ℝ + (βBar / 2) *
        (2 * ⟪A.toEuclideanLin (x t), (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ +
          ‖(MBar (t + 1) - A).toEuclideanLin (x t)‖ ^ 2 -
          ‖(MBar t - A).toEuclideanLin (x t)‖ ^ 2 -
          2 * ⟪y t, (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ) := by
  rw [augLagrangianMatrixStep_def]; congr 2
  rw [norm_sub_sq_real _ (y t), norm_sub_sq_real _ (y t),
    show (MBar (t + 1) - A).toEuclideanLin (x t) =
      (MBar (t + 1)).toEuclideanLin (x t) - A.toEuclideanLin (x t) by
      rw [map_sub, LinearMap.sub_apply],
    show (MBar t - A).toEuclideanLin (x t) =
      (MBar t).toEuclideanLin (x t) - A.toEuclideanLin (x t) by rw [map_sub, LinearMap.sub_apply],
    norm_sub_sq_real _ (A.toEuclideanLin (x t)), norm_sub_sq_real _ (A.toEuclideanLin (x t))]
  simp only [map_sub, LinearMap.sub_apply, inner_sub_right,
    real_inner_comm (A.toEuclideanLin (x t)), real_inner_comm (y t)]; ring

/-- Batch-difference identity $\bar{M}^{t+1} - \bar{M}^t =
\frac{\theta_{t+1} - \theta_t}{\theta_{t+1}} (\hat{\delta}_{t+1} - \delta_t)$ whenever
$\theta_t < \theta_{t+1}$. -/
theorem sampleMeanMatrix_sub_eq_step_smul {m n : ℕ}
    (M : ℕ → Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) {θ : ℕ → ℕ} {t : ℕ}
    (hlt : θ t < θ (t + 1)) :
    sampleMeanMatrix M θ (t + 1) - sampleMeanMatrix M θ t =
      (((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)) •
        ((batchMeanMatrix M θ t - A) - (sampleMeanMatrix M θ t - A)) := by
  have ht1_pos : (0 : ℝ) < (θ (t + 1) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hlt)
  rw [sampleMeanMatrix_succ_eq_convex_comb M hlt, sub_sub_sub_cancel_right, smul_sub]
  have hcoef : (θ t : ℝ) / (θ (t + 1) : ℝ) - 1 =
      -(((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)) := by
    rw [Nat.cast_sub hlt.le]; field_simp [ht1_pos.ne']; ring
  rw [show ((θ t : ℝ) / (θ (t + 1) : ℝ)) • sampleMeanMatrix M θ t +
      (((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)) • batchMeanMatrix M θ t -
      sampleMeanMatrix M θ t = ((θ t : ℝ) / (θ (t + 1) : ℝ) - 1) • sampleMeanMatrix M θ t +
      (((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)) • batchMeanMatrix M θ t by
    rw [sub_smul, one_smul]; abel, hcoef, neg_smul]; abel

/-- Stochastic error sequence $\{d_t\}_{t \ge 0}$ with $d_0 = 0$ and
$d_{t+1} = \frac{2}{\sigma \bar{\beta}} (\|\delta_{t+1}^T z_{t+1}\| + \|\delta_t^T z_t\|)^2 +
e_{t+1}$. -/
def augLagrangianErrorSeq {n : ℕ} (σ βBar : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (x y z : ℕ → EuclideanSpace ℝ (Fin n)) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (2 / (σ * βBar)) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
      ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 + augLagrangianMatrixStep βBar MBar x y z t

theorem augLagrangianErrorSeq_def {n : ℕ} (σ βBar : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    augLagrangianErrorSeq σ βBar A MBar x y z k = match k with
      | 0 => 0
      | t + 1 => (2 / (σ * βBar)) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
          ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 +
          augLagrangianMatrixStep βBar MBar x y z t := by cases k <;> rfl

@[simp]
theorem augLagrangianErrorSeq_zero {n : ℕ} (σ βBar : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (x y z : ℕ → EuclideanSpace ℝ (Fin n)) :
    augLagrangianErrorSeq σ βBar A MBar x y z 0 = 0 := by rfl

@[simp, grind =]
theorem augLagrangianErrorSeq_succ {n : ℕ} (σ βBar : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (MBar : ℕ → Matrix (Fin n) (Fin n) ℝ) (x y z : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    augLagrangianErrorSeq σ βBar A MBar x y z (t + 1) =
      (2 / (σ * βBar)) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
        ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 +
        augLagrangianMatrixStep βBar MBar x y z t := by rfl

private lemma abs_augLagrangianErrorSeq_succ_le {n : ℕ} {σ βBar B : ℝ}
    (hσ : 0 < σ) (hβ : 0 < βBar) (hB : 0 ≤ B)
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar MHat : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {s : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ}
    (hx : ‖x t‖ ≤ B) (hAx : ‖A.toEuclideanLin (x t)‖ ≤ B) (hy : ‖y t‖ ≤ B)
    (hz : ‖z t‖ ≤ B) (hz1 : ‖z (t + 1)‖ ≤ B) (hs0 : 0 ≤ s t)
    (hstepM : MBar (t + 1) - MBar t = s t • ((MHat t - A) - (MBar t - A))) :
    |augLagrangianErrorSeq σ βBar A MBar x y z (t + 1)| ≤
      (4 * B ^ 2 / (σ * βBar) + (βBar / 2) * B ^ 2) *
        (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) +
        (2 * βBar + 1) * B ^ 2 * s t * (‖MHat t - A‖ + ‖MBar t - A‖) := by
  have hΔx : ‖(MBar (t + 1) - MBar t).toEuclideanLin (x t)‖ ≤
      s t * (‖MHat t - A‖ + ‖MBar t - A‖) * B :=
    (norm_toEuclideanLin_le_local _ _).trans <| mul_le_mul (by
      rw [hstepM, norm_smul, Real.norm_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs0) hx (norm_nonneg _) (by positivity)
  have hinner : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ ≤ B →
      |⟪w, (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ| ≤
        B ^ 2 * s t * (‖MHat t - A‖ + ‖MBar t - A‖) := fun w hw ↦
    (abs_real_inner_le_norm w _).trans <|
      (mul_le_mul hw hΔx (norm_nonneg _) hB).trans_eq (by ring)
  have ht1 : |⟪z t, (MBar t - MBar (t + 1)).toEuclideanLin (x t)⟫_ℝ| ≤
      B ^ 2 * s t * (‖MHat t - A‖ + ‖MBar t - A‖) := by
    rw [show (MBar t - MBar (t + 1)).toEuclideanLin (x t) =
        -((MBar (t + 1) - MBar t).toEuclideanLin (x t)) by
      rw [← neg_sub (MBar (t + 1)), map_neg, LinearMap.neg_apply], inner_neg_right, abs_neg]
    exact hinner (z t) hz
  have hsq_le : ∀ C : Matrix (Fin n) (Fin n) ℝ,
      ‖(C - A).toEuclideanLin (x t)‖ ^ 2 ≤ ‖C - A‖ ^ 2 * B ^ 2 := fun C ↦
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) 2).trans_eq (by ring)
  have hsq_diff : |‖(MBar (t + 1) - A).toEuclideanLin (x t)‖ ^ 2 -
      ‖(MBar t - A).toEuclideanLin (x t)‖ ^ 2| ≤
      B ^ 2 * (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) := by
    refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    linarith [hsq_le (MBar (t + 1)), hsq_le (MBar t)]
  have he_abs : |augLagrangianMatrixStep βBar MBar x y z t| ≤
      (2 * βBar + 1) * B ^ 2 * s t * (‖MHat t - A‖ + ‖MBar t - A‖) +
        (βBar / 2) * B ^ 2 * (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) := by
    rw [augLagrangianMatrixStep_eq_expansion βBar A MBar x y z t]
    have hinner_abs :
        |2 * ⟪A.toEuclideanLin (x t), (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ +
          (‖(MBar (t + 1) - A).toEuclideanLin (x t)‖ ^ 2 -
            ‖(MBar t - A).toEuclideanLin (x t)‖ ^ 2) -
          2 * ⟪y t, (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ| ≤
        4 * B ^ 2 * s t * (‖MHat t - A‖ + ‖MBar t - A‖) +
          B ^ 2 * (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) := by
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      linarith [hsq_diff, hinner _ hAx, hinner _ hy]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (half_pos hβ)]
    have hmul := mul_le_mul_of_nonneg_left hinner_abs (half_pos hβ).le
    rw [show 2 * ⟪A.toEuclideanLin (x t), (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ +
        (‖(MBar (t + 1) - A).toEuclideanLin (x t)‖ ^ 2 -
          ‖(MBar t - A).toEuclideanLin (x t)‖ ^ 2) -
        2 * ⟪y t, (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ =
      2 * ⟪A.toEuclideanLin (x t), (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ +
        ‖(MBar (t + 1) - A).toEuclideanLin (x t)‖ ^ 2 -
        ‖(MBar t - A).toEuclideanLin (x t)‖ ^ 2 -
        2 * ⟪y t, (MBar (t + 1) - MBar t).toEuclideanLin (x t)⟫_ℝ by ring] at hmul
    nlinarith
  have hz_err : (2 / (σ * βBar)) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
      ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 ≤
      (4 * B ^ 2 / (σ * βBar)) * (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) := by
    have h1 := (norm_transpose_toEuclideanLin_le (MBar (t + 1) - A) (z (t + 1))).trans
      (mul_le_mul_of_nonneg_left hz1 (norm_nonneg _))
    have h2 := (norm_transpose_toEuclideanLin_le (MBar t - A) (z t)).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    have hsq : (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
        ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 ≤
        2 * B ^ 2 * (‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2) :=
      (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤
        (‖MBar (t + 1) - A‖ + ‖MBar t - A‖) * B) 2).trans
        (by nlinarith [sq_nonneg (‖MBar (t + 1) - A‖ - ‖MBar t - A‖), sq_nonneg B])
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  rw [augLagrangianErrorSeq_succ]
  refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (by positivity)]; linarith

/-- Milestone 3: four-term Augmented Lagrangian one-step decrease inequality for
$t > K_{\mathrm{stable}}$ under convex $\phi \in C^2$, together with absolute summability
$\sum_{t=0}^\infty |d_{t+1}| < \infty$ (and $\sum_{t=0}^\infty d_{t+1} < \infty$) under the
$O(1/t)$ step-ratio and polynomial cumulative and batch matrix-error rates. -/
theorem milestone3_augLagrangian_step_bound {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {K_stable : ℕ} {ρ : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hP : IsProperEReal P) (hσ : 0 < gramMinEig A) (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsMetaISADRun h P φ MBar β x y z) (hK_pos : 0 < K_stable)
    (hstab : ∀ k > K_stable, β k = β K_stable)
    (hdec : ∀ k > K_stable,
      xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
        xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
        -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) :
    let σ := gramMinEig A
    let βBar := β K_stable
    let μ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
    let ν := empiricalLipschitz (gradient φ) x ^ 2
    let d := augLagrangianErrorSeq σ βBar A MBar x y z
    (∀ t > K_stable,
      (augLagrangian h P βBar (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z (t + 1))).toReal -
          (augLagrangian h P βBar (MBar t) (x t) (y t) (z t)).toReal ≤
        (4 / (σ * βBar)) * (μ * ‖x (t + 1) - x t‖ ^ 2 + ν * ‖x t - x (t - 1)‖ ^ 2) -
          (ρ / 2) * ‖x (t + 1) - x t‖ ^ 2 + d (t + 1)) ∧
    (∀ {ε A₂ C_δ C_hat : ℝ} {K₀ : ℕ} {s : ℕ → ℝ} {MHat : ℕ → Matrix (Fin n) (Fin n) ℝ},
      0 < ε →
      (∀ t > K₀, MBar (t + 1) - MBar t = s t • ((MHat t - A) - (MBar t - A)) ∧
        0 ≤ s t ∧ s t ≤ A₂ / (t : ℝ) ∧
        ‖MBar t - A‖ ≤ C_δ / (t : ℝ) ^ (0.5 + 0.25 * ε) ∧
        ‖MHat t - A‖ ≤ C_hat / (t : ℝ) ^ (0.25 * ε)) →
      Summable (fun t ↦ |d (t + 1)|) ∧ Summable (fun t ↦ d (t + 1))) := by
  intro σ βBar μ ν d
  have hβBar_pos : 0 < βBar := (isMetaISADStep_def .. ▸ isMetaISADRun_step hrun K_stable).1
  have hP_bot : ∀ u, P u ≠ ⊥ := (isProperEReal_iff.mp hP).1
  have hy_top : ∀ k, 1 ≤ k → P (y k) ≠ ⊤ := fun _ hk ↦ isMetaISADRun_y_ne_top hrun hk
  refine ⟨fun t ht ↦ ?_, fun {ε A₂ C_δ C_hat K₀ s MHat} hε hrates ↦ ?_⟩
  · have ht1 : 1 ≤ t := by omega
    have hβt : β t = βBar := hstab t ht
    let LReal := fun (B : Matrix (Fin n) (Fin n) ℝ) (u v w : EuclideanSpace ℝ (Fin n)) ↦
      (augLagrangian h P βBar B u v w).toReal
    have hz_part : LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z (t + 1)) -
        LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z t) ≤
        (4 / (σ * βBar)) * (μ * ‖x (t + 1) - x t‖ ^ 2 + ν * ‖x t - x (t - 1)‖ ^ 2) +
          (2 / (σ * βBar)) * (‖(MBar (t + 1) - A)ᵀ.toEuclideanLin (z (t + 1))‖ +
            ‖(MBar t - A)ᵀ.toEuclideanLin (z t)‖) ^ 2 := by
      have hres := (hrun.step_optimality (hh.of_le (by norm_num))
        (hφ.of_le (by norm_num)) hP t).2.2
      rw [hβt] at hres
      have hdiff_z : LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z (t + 1)) -
          LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z t) = ‖z (t + 1) - z t‖ ^ 2 / βBar := by
        dsimp only [LReal]
        rw [toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top (t + 1) (by omega)),
          toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top (t + 1) (by omega)),
          augLagrangianSmoothPart_def, augLagrangianSmoothPart_def]
        have hlin : ∀ u : EuclideanSpace ℝ (Fin n), ∀ a b : ℝ,
            (a + (b - ⟪z (t + 1), u⟫_ℝ + (βBar / 2) * ‖u‖ ^ 2)) -
              (a + (b - ⟪z t, u⟫_ℝ + (βBar / 2) * ‖u‖ ^ 2)) = -⟪z (t + 1) - z t, u⟫_ℝ :=
          fun u a b ↦ by rw [inner_sub_left]; ring
        rw [hlin, show (MBar (t + 1)).toEuclideanLin (x (t + 1)) - y (t + 1) =
            -(βBar⁻¹ • (z (t + 1) - z t)) by rw [hres, ← smul_neg, neg_sub],
          inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, neg_neg, inv_mul_eq_div]
      rw [hdiff_z]
      refine (div_le_div_of_nonneg_right (milestone1_dual_step_sq_le hh hφ hP hσ hbdd hrun ht1)
        hβBar_pos.le).trans_eq ?_
      dsimp only [σ, μ, ν]; field_simp [hσ.ne', hβBar_pos.ne']
    have hx_part : LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z t) -
        LReal (MBar (t + 1)) (x t) (y (t + 1)) (z t) ≤ -(ρ / 2) * ‖x (t + 1) - x t‖ ^ 2 := by
      dsimp only [LReal]
      rw [toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top (t + 1) (by omega)),
        toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top (t + 1) (by omega)),
        add_sub_add_left_eq_sub]
      have hid := augLagrangianSmoothPart_sub_add_bregman_eq_xSubproblemObj_sub
        h φ (MBar (t + 1)) (y (t + 1)) (z t) (x t) (x (t + 1)) (x t) βBar
      rw [bregmanDivergence_self] at hid
      have hbreg_nn := (convexOn_univ_iff_bregmanDivergence_nonneg
        (hφ.differentiable (by norm_num))).mp hφ_conv (x (t + 1)) (x t)
      have hdec_t := hdec t ht; rw [hβt] at hdec_t; linarith
    have hy_part : LReal (MBar (t + 1)) (x t) (y (t + 1)) (z t) -
        LReal (MBar (t + 1)) (x t) (y t) (z t) ≤ 0 := by
      have hs := isMetaISADRun_step hrun t; rw [isMetaISADStep_def, hβt] at hs
      have hmin := real_add_le_of_ereal_le hP_bot (hy_top (t + 1) (by omega)) (hy_top t ht1)
        (hs.2.2.1 (Set.mem_univ (y t)))
      dsimp only [LReal]
      rw [toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top (t + 1) (by omega)),
        toReal_augLagrangian _ _ _ _ _ _ _ (hP_bot _) (hy_top t ht1), augLagrangianSmoothPart_def,
        augLagrangianSmoothPart_def, inner_sub_right, inner_sub_right]; linarith
    have he := augLagrangian_toReal_sub_matrix_eq h P βBar MBar x y z t (hP_bot _) (hy_top t ht1)
    dsimp only [d]; rw [augLagrangianErrorSeq_succ]
    change LReal (MBar (t + 1)) (x (t + 1)) (y (t + 1)) (z (t + 1)) -
      LReal (MBar t) (x t) (y t) (z t) ≤ _
    change LReal (MBar (t + 1)) (x t) (y t) (z t) - LReal (MBar t) (x t) (y t) (z t) = _ at he
    linarith
  · obtain ⟨D, hD_pos, hD⟩ := isBoundedTrajectory_iff_exists_bound.mp hbdd
    let B := max D (‖A‖ * D); have hB_nn : 0 ≤ B := le_trans hD_pos.le (le_max_left _ _)
    let A₂' := max A₂ 0; let Cδ' := max C_δ 0; let Chat' := max C_hat 0
    let C_tot : ℝ := (4 * B ^ 2 / (σ * βBar) + (βBar / 2) * B ^ 2) * (2 * Cδ' ^ 2) +
      (2 * βBar + 1) * B ^ 2 * (A₂' * (Chat' + Cδ'))
    have hsum_abs : Summable (fun t ↦ |d (t + 1)|) := by
      let K_lo := max K₀ 1
      refine (summable_nat_add_iff (K_lo + 1)).mp <| Summable.of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (((summable_nat_add_iff (K_lo + 1)).mpr
          (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + 0.25 * ε))).mul_left C_tot)
      let t := m + (K_lo + 1); have ht1_lt : 1 < t := by dsimp [t, K_lo]; omega
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1_lt.le
      obtain ⟨hstepM, hs0, hs_ub, hδt, hδhat⟩ := hrates t (by dsimp [t, K_lo]; omega)
      obtain ⟨-, -, -, hδt1, -⟩ := hrates (t + 1) (by dsimp [t, K_lo]; omega)
      have hsq_rpow : ∀ {M : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}, t ≤ k →
          ‖M - A‖ ≤ C_δ / (k : ℝ) ^ (0.5 + 0.25 * ε) →
          ‖M - A‖ ^ 2 ≤ Cδ' ^ 2 / (t : ℝ) ^ (1 + 0.25 * ε) := fun {M k} htk hb ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : ‖M - A‖ ^ 2 ≤ Cδ' ^ 2 / (k : ℝ) ^ (1 + 0.5 * ε) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (div_le_div_of_nonneg_right
            (le_max_left C_δ 0) (by positivity))) 2).trans_eq ?_
          rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (0.5 + 0.25 * ε)) 2,
            ← Real.rpow_mul hk_pos.le]; congr 2; push_cast; ring
        exact h1.trans <| div_le_div_of_nonneg_left (sq_nonneg Cδ') (by positivity) <|
          (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)).trans
            (Real.rpow_le_rpow ht_pos.le (by exact_mod_cast htk) (by linarith))
      have hsum_sq : ‖MBar (t + 1) - A‖ ^ 2 + ‖MBar t - A‖ ^ 2 ≤
          (2 * Cδ' ^ 2) / (t : ℝ) ^ (1 + 0.25 * ε) :=
        (add_le_add (hsq_rpow (Nat.le_succ t) hδt1) (hsq_rpow le_rfl hδt)).trans_eq
          (by rw [← add_div, ← two_mul])
      have hprod_err : s t * (‖MHat t - A‖ + ‖MBar t - A‖) ≤
          (A₂' * (Chat' + Cδ')) / (t : ℝ) ^ (1 + 0.25 * ε) := by
        have hδt' : ‖MBar t - A‖ ≤ Cδ' / (t : ℝ) ^ (0.25 * ε) :=
          (hδt.trans (div_le_div_of_nonneg_right (le_max_left C_δ 0) (by positivity))).trans
            (div_le_div_of_nonneg_left (le_max_right C_δ 0) (by positivity)
              (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)))
        refine (mul_le_mul (hs_ub.trans (div_le_div_of_nonneg_right (le_max_left A₂ 0) ht_pos.le))
          ((add_le_add (hδhat.trans (div_le_div_of_nonneg_right (le_max_left C_hat 0)
            (by positivity))) hδt').trans_eq (add_div _ _ _).symm)
          (by positivity) (div_nonneg (le_max_right A₂ 0) ht_pos.le)).trans_eq ?_
        rw [div_mul_div_comm, Real.rpow_add ht_pos, Real.rpow_one]
      have hAxB : ‖A.toEuclideanLin (x t)‖ ≤ B := ((norm_toEuclideanLin_le_local A (x t)).trans
        (mul_le_mul_of_nonneg_left (hD t).1 (norm_nonneg A))).trans (le_max_right _ _)
      have hd_le := abs_augLagrangianErrorSeq_succ_le hσ hβBar_pos hB_nn
        ((hD t).1.trans (le_max_left _ _)) hAxB ((hD t).2.1.trans (le_max_left _ _))
        ((hD t).2.2.trans (le_max_left _ _)) ((hD (t + 1)).2.2.trans (le_max_left _ _)) hs0 hstepM
      have hp1 := mul_le_mul_of_nonneg_left hsum_sq (by positivity :
        0 ≤ 4 * B ^ 2 / (σ * βBar) + (βBar / 2) * B ^ 2)
      have hp2 := mul_le_mul_of_nonneg_left hprod_err (by positivity : 0 ≤ (2 * βBar + 1) * B ^ 2)
      exact hd_le.trans ((add_le_add hp1 (hp2.trans_eq' (by ring))).trans_eq
        (by dsimp only [C_tot]; ring))
    exact ⟨hsum_abs, hsum_abs.of_abs⟩

/-- Milestone 4: finite-horizon Augmented Lagrangian telescoping bound after $K_{\mathrm{stable}}$
with negative primal coefficient $C_1 < 0$ and finite constant $C_2 \in \mathbb{R}$. -/
theorem milestone4_augLagrangian_telescope_bound {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin n) (Fin n) ℝ} {β : ℕ → ℝ}
    {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {K_stable : ℕ} {ρ : ℝ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hP : IsProperEReal P) (hσ : 0 < gramMinEig A) (hbdd : IsBoundedTrajectory x y z)
    (hrun : IsMetaISADRun h P φ MBar β x y z) (hK_pos : 0 < K_stable)
    (hstab : ∀ k > K_stable, β k = β K_stable)
    (hdec : ∀ k > K_stable,
      xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x (k + 1)) -
        xSubproblemObj h φ (MBar (k + 1)) (y (k + 1)) (z k) (x k) (β k) (x k) ≤
        -(ρ / 2) * ‖x (k + 1) - x k‖ ^ 2)
    (hρ_gt : ∀ k > K_stable, (8 / (β k * gramMinEig A)) *
      (empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2 +
        empiricalLipschitz (gradient φ) x ^ 2) < ρ) :
    let σ := gramMinEig A
    let βBar := β K_stable
    let μ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
    let ν := empiricalLipschitz (gradient φ) x ^ 2
    let d := augLagrangianErrorSeq σ βBar A MBar x y z
    let C₁ := -(1 / 2 : ℝ) * (ρ - (8 * (μ + ν)) / (σ * βBar))
    let C₂ := (4 * ν / (σ * βBar)) * ‖x (K_stable + 1) - x K_stable‖ ^ 2 +
      (augLagrangian h P βBar (MBar (K_stable + 1))
        (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1))).toReal
    C₁ < 0 ∧
      augLagrangian h P βBar (MBar (K_stable + 1))
        (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1)) ≠ ⊤ ∧
      augLagrangian h P βBar (MBar (K_stable + 1))
        (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1)) ≠ ⊥ ∧
      ∀ t ≥ K_stable + 1,
        (augLagrangian h P βBar (MBar t) (x t) (y t) (z t)).toReal ≤
          (∑ i ∈ Finset.Ico (K_stable + 1) (t - 1), C₁ * ‖x (i + 1) - x i‖ ^ 2) +
            (∑ i ∈ Finset.Ico (K_stable + 1) t, d (i + 1)) + C₂ := by
  intro σ βBar μ ν d C₁ C₂
  have hβBar_pos : 0 < βBar := (isMetaISADStep_def .. ▸ isMetaISADRun_step hrun K_stable).1
  have hρ_bar : (8 * (μ + ν)) / (σ * βBar) < ρ := by
    have h1 := hρ_gt (K_stable + 1) (by omega); rw [hstab (K_stable + 1) (by omega)] at h1
    exact h1.trans_eq' (by dsimp [σ, βBar, μ, ν]; ring)
  have hyK_top : P (y (K_stable + 1)) ≠ ⊤ := isMetaISADRun_y_ne_top hrun (by omega)
  have hyK_bot : P (y (K_stable + 1)) ≠ ⊥ := (isProperEReal_iff.mp hP).1 _
  have hLK_eq : augLagrangian h P βBar (MBar (K_stable + 1))
      (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1)) =
      (((P (y (K_stable + 1))).toReal + augLagrangianSmoothPart h βBar (MBar (K_stable + 1))
        (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1)) : ℝ) : EReal) := by
    rw [augLagrangian_eq_add_smoothPart]
    conv_lhs => rw [← EReal.coe_toReal hyK_top hyK_bot, ← EReal.coe_add]
  have hstep_m3 :=
    (milestone3_augLagrangian_step_bound hh hφ hφ_conv hP hσ hbdd hrun hK_pos hstab hdec).1
  refine ⟨by dsimp [C₁]; linarith, by rw [hLK_eq]; exact EReal.coe_ne_top _,
    by rw [hLK_eq]; exact EReal.coe_ne_bot _, fun t ht ↦ ?_⟩
  let LSeq : ℕ → ℝ := fun k ↦ (augLagrangian h P βBar (MBar k) (x k) (y k) (z k)).toReal
  let p : ℕ := K_stable + 1
  rcases eq_or_lt_of_le ht with rfl | hpt
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_self p, Finset.sum_empty, Finset.sum_empty]
    dsimp only [C₂, p]; linarith [show 0 ≤ (4 * ν / (σ * βBar)) *
      ‖x (K_stable + 1) - x K_stable‖ ^ 2 by dsimp [ν]; positivity]
  · have hsum_le : LSeq t - LSeq p ≤
        (∑ k ∈ Finset.Ico p t, ((4 * μ / (σ * βBar) - ρ / 2) * ‖x (k + 1) - x k‖ ^ 2)) +
        (∑ k ∈ Finset.Ico p t, (4 * ν / (σ * βBar)) * ‖x k - x (k - 1)‖ ^ 2) +
        ∑ k ∈ Finset.Ico p t, d (k + 1) := by
      rw [← Finset.sum_Ico_sub LSeq hpt.le, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hm := hstep_m3 k (by have := (Finset.mem_Ico.mp hk).1; omega)
      dsimp only [LSeq, σ, βBar, μ, ν, d] at hm ⊢
      exact hm.trans_eq (by ring)
    have hcoef_mu_neg : 4 * μ / (σ * βBar) - ρ / 2 ≤ 0 := by
      have hν0 : 0 ≤ ν := by dsimp [ν]; positivity
      have h8 := lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith : 8 * μ ≤ 8 * (μ + ν))
        (by positivity : 0 ≤ σ * βBar)) hρ_bar
      linarith [show 4 * μ / (σ * βBar) = (8 * μ / (σ * βBar)) / 2 by ring]
    have hfirst_le : (∑ k ∈ Finset.Ico p t,
        ((4 * μ / (σ * βBar) - ρ / 2) * ‖x (k + 1) - x k‖ ^ 2)) ≤
        ∑ k ∈ Finset.Ico p (t - 1),
          ((4 * μ / (σ * βBar) - ρ / 2) * ‖x (k + 1) - x k‖ ^ 2) := by
      rw [show Finset.Ico p t = Finset.Ico p ((t - 1) + 1) by rw [Nat.sub_add_cancel (by omega)],
        Finset.sum_Ico_succ_top (by omega : p ≤ t - 1)]
      linarith [mul_nonpos_of_nonpos_of_nonneg hcoef_mu_neg
        (sq_nonneg ‖x (t - 1 + 1) - x (t - 1)‖)]
    have hreidx : (∑ k ∈ Finset.Ico p t, (4 * ν / (σ * βBar)) * ‖x k - x (k - 1)‖ ^ 2) =
        (4 * ν / (σ * βBar)) * ‖x p - x (p - 1)‖ ^ 2 +
          ∑ i ∈ Finset.Ico p (t - 1), (4 * ν / (σ * βBar)) * ‖x (i + 1) - x i‖ ^ 2 := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hpt, show Finset.Ico (p + 1) t =
        Finset.Ico (p + 1) ((t - 1) + 1) by rw [Nat.sub_add_cancel (by omega)],
        ← Finset.sum_Ico_add' (fun k ↦ (4 * ν / (σ * βBar)) * ‖x k - x (k - 1)‖ ^ 2) p (t - 1) 1]
      simp only [Nat.add_sub_cancel, p]
    have hmerge : (∑ i ∈ Finset.Ico p (t - 1),
          ((4 * μ / (σ * βBar) - ρ / 2) * ‖x (i + 1) - x i‖ ^ 2)) +
        (∑ i ∈ Finset.Ico p (t - 1), (4 * ν / (σ * βBar)) * ‖x (i + 1) - x i‖ ^ 2) =
        ∑ i ∈ Finset.Ico p (t - 1), C₁ * ‖x (i + 1) - x i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [C₁]; ring
    rw [hreidx, show p - 1 = K_stable by dsimp [p]] at hsum_le
    dsimp only [LSeq, p, C₂] at hsum_le hfirst_le hmerge ⊢; linarith

end Milestones

/-! ### 5. Main Convergence Theorems and End-to-End Corollaries -/

section MainConvergenceAndCorollaries

/-- Deterministic pathwise `Meta-ISAD` convergence: vanishing steps, cluster-point existence, KKT
stationarity, and composite criticality under `IsAdaptivePenaltySeq` and polynomial rates. -/
theorem metaISAD_converges_of_rates {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin n) (Fin n) ℝ} {MBar MHat : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {β s : ℕ → ℝ} {x y z : ℕ → EuclideanSpace ℝ (Fin n)} {ε A₂ C_δ C_hat : ℝ} {K₀ : ℕ}
    (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ) (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hP : IsProperEReal P) (hlsc : LowerSemicontinuous P) (hσ : 0 < gramMinEig A) (hε : 0 < ε)
    (hrun : IsMetaISADRun h P φ MBar β x y z)
    (hapo : IsAdaptivePenaltySeq h φ (gramMinEig A) MBar β x y z)
    (hbdd : IsBoundedTrajectory x y z) (htendM : Tendsto MBar atTop (nhds A))
    (hrates : ∀ t > K₀, MBar (t + 1) - MBar t = s t • ((MHat t - A) - (MBar t - A)) ∧
      0 ≤ s t ∧ s t ≤ A₂ / (t : ℝ) ∧ ‖MBar t - A‖ ≤ C_δ / (t : ℝ) ^ (0.5 + 0.25 * ε) ∧
      ‖MHat t - A‖ ≤ C_hat / (t : ℝ) ^ (0.25 * ε)) :
    Tendsto (fun t ↦ ‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖z (t + 1) - z t‖ ^ 2)
      atTop (nhds 0) ∧
    (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x t, y t, z t))) ∧
    (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
      MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x t, y t, z t)) →
        -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
          gradient h xStar = Aᵀ.toEuclideanLin zStar ∧ A.toEuclideanLin xStar = yStar ∧
          xStar ∈ criticalSet (compositeObj h P A)) := by
  obtain ⟨K_stable, hK_pos, ρ, -, hstab, hdec, hρ_gt⟩ := isAdaptivePenaltySeq_iff.mp hapo
  let σ := gramMinEig A; let βBar := β K_stable
  let μ := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
  let ν := empiricalLipschitz (gradient φ) x ^ 2
  let d := augLagrangianErrorSeq σ βBar A MBar x y z
  let C₁ := -(1 / 2 : ℝ) * (ρ - (8 * (μ + ν)) / (σ * βBar))
  let C₂ := (4 * ν / (σ * βBar)) * ‖x (K_stable + 1) - x K_stable‖ ^ 2 +
    (augLagrangian h P βBar (MBar (K_stable + 1))
      (x (K_stable + 1)) (y (K_stable + 1)) (z (K_stable + 1))).toReal
  have hm3_sum := (milestone3_augLagrangian_step_bound hh hφ hφ_conv hP hσ hbdd hrun
    hK_pos hstab hdec).2 hε hrates
  obtain ⟨hC₁_neg, -, -, hm4⟩ := milestone4_augLagrangian_telescope_bound hh hφ hφ_conv hP hσ
    hbdd hrun hK_pos hstab hdec hρ_gt
  change C₁ < 0 at hC₁_neg
  obtain ⟨⟨x₀, y₀, z₀⟩, -, φ₀, hφ₀_mono, hφ₀_tend⟩ :=
    (isBoundedTrajectory_iff.mp hbdd).isCompact_closure.tendsto_subseq
      fun t ↦ subset_closure (Set.mem_range_self t)
  have hcl₀ : MapClusterPt (x₀, y₀, z₀) atTop (fun t ↦ (x t, y t, z t)) :=
    MapClusterPt.of_comp hφ₀_mono.tendsto_atTop hφ₀_tend.mapClusterPt
  obtain ⟨tSub, htSub_mono, htSub_ge, hx_sub, hy_sub, hz_sub⟩ :=
    exists_subseq_ge_tendsto hcl₀ (K_stable + 2)
  have hM_sub := htendM.comp htSub_mono.tendsto_atTop
  have hP_bot : ∀ u, P u ≠ ⊥ := (isProperEReal_iff.mp hP).1
  have hy_sub_top : ∀ j, P (y (tSub j)) ≠ ⊤ :=
    fun j ↦ isMetaISADRun_y_ne_top hrun (by have := htSub_ge j; omega)
  obtain ⟨m_P, hm_P⟩ := exists_subseq_P_lower_bound hP_bot hlsc hy_sub hy_sub_top
  let sStar : ℝ := augLagrangianSmoothPart h βBar A x₀ y₀ z₀
  have hsmooth_tend : Tendsto (fun j ↦
      augLagrangianSmoothPart h βBar (MBar (tSub j)) (x (tSub j)) (y (tSub j)) (z (tSub j)))
      atTop (nhds sStar) := by
    simp only [augLagrangianSmoothPart_def, sStar]
    have hMx := tendsto_toEuclideanLin hM_sub hx_sub
    exact (((hh.continuous.tendsto x₀ |>.comp hx_sub).sub (hz_sub.inner (hMx.sub hy_sub)))).add
      ((((hMx.sub hy_sub).norm).pow 2).const_mul (βBar / 2))
  have hL_ev_lb : ∀ᶠ j in atTop, m_P + sStar - 1 ≤
      (augLagrangian h P βBar (MBar (tSub j)) (x (tSub j)) (y (tSub j)) (z (tSub j))).toReal := by
    filter_upwards [hm_P, (tendsto_order.mp hsmooth_tend).1 (sStar - 1) (by linarith)]
      with j hjP hjS
    rw [toReal_augLagrangian h P βBar _ _ _ _ (hP_bot _) (hy_sub_top j)]; linarith
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hL_ev_lb
  let D_sum : ℝ := ∑' i : ℕ, |d (i + 1)|; let cPos : ℝ := -C₁
  have hcPos : 0 < cPos := by dsimp [cPos]; linarith
  have hx_range_bdd : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, ‖x (m + (K_stable + 1) + 1) - x (m + (K_stable + 1))‖ ^ 2) ≤
        max 0 ((D_sum + C₂ - (m_P + sStar - 1)) / cPos) := fun M ↦ by
    obtain ⟨j, hjJ₀, hjM⟩ := (Filter.eventually_ge_atTop J₀ |>.and
      ((tendsto_sub_one_atTop htSub_mono.tendsto_atTop).eventually_ge_atTop
        (M + (K_stable + 1)))).exists
    have hL_lo := hJ₀ j hjJ₀; have hL_hi := hm4 (tSub j) (by have := htSub_ge j; omega)
    have hd_le : (∑ i ∈ Finset.Ico (K_stable + 1) (tSub j), d (i + 1)) ≤ D_sum :=
      (Finset.sum_le_sum fun i _ ↦ le_abs_self _).trans
        (hm3_sum.1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)
    have hneg_sum : (∑ i ∈ Finset.Ico (K_stable + 1) (tSub j - 1), C₁ * ‖x (i + 1) - x i‖ ^ 2) =
        -(cPos * ∑ i ∈ Finset.Ico (K_stable + 1) (tSub j - 1), ‖x (i + 1) - x i‖ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [cPos]; ring
    change _ ≤ (∑ i ∈ Finset.Ico (K_stable + 1) (tSub j - 1), C₁ * ‖x (i + 1) - x i‖ ^ 2) +
      (∑ i ∈ Finset.Ico (K_stable + 1) (tSub j), d (i + 1)) + C₂ at hL_hi
    have hc_sum : cPos * (∑ i ∈ Finset.Ico (K_stable + 1) (tSub j - 1), ‖x (i + 1) - x i‖ ^ 2) ≤
        D_sum + C₂ - (m_P + sStar - 1) := by linarith
    have h_eq := Finset.sum_Ico_add' (fun i ↦ ‖x (i + 1) - x i‖ ^ 2) 0 M (K_stable + 1)
    rw [Nat.Ico_zero_eq_range, zero_add] at h_eq; rw [h_eq]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hjM)
      fun _ _ _ ↦ sq_nonneg _).trans ((le_div_iff₀' hcPos).mpr hc_sum)).trans (le_max_right 0 _)
  have hx_summable : Summable (fun t ↦ ‖x (t + 1) - x t‖ ^ 2) :=
    (summable_nat_add_iff (K_stable + 1)).mp
      (summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hx_range_bdd)
  have hall_steps := milestone2_all_steps_tendsto_zero hh hφ hP hσ hrun ⟨K_stable, hstab⟩
    htendM hbdd hx_summable.tendsto_atTop_zero
  refine ⟨hall_steps, ⟨x₀, y₀, z₀, hcl₀⟩, fun xStar yStar zStar hcl ↦ ?_⟩
  obtain ⟨hk1, hk2, hk3⟩ := metaISAD_clusterPt_kkt_of_step_tendsto (hh.of_le (by norm_num))
    (hφ.of_le (by norm_num)) hP hlsc hrun ⟨K_stable, hstab⟩ htendM hall_steps hbdd hcl
  exact ⟨hk1, hk2, hk3,
    mem_criticalSet_compositeObj_of_kkt hσ (hh.of_le (by norm_num)) hk1 hk2 hk3⟩

private lemma metaISAD_clusterPt_critical_ae_of_errors {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} [NeZero n] {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (subGaussian : Bool) {ε a : ℝ} {β : Ω → ℕ → ℝ}
    {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hP : IsProperEReal P) (hlsc : LowerSemicontinuous P)
    (hσ : 0 < gramMinEig (expectedMatrix μ M₀)) (hε : 0 < ε) (ha : 0 < a)
    (hslln : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω)
      (samplingSchedule subGaussian ε a) t) atTop (nhds (expectedMatrix μ M₀)))
    (hcum : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K, ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω)
      (samplingSchedule subGaussian ε a) t) M₀‖ ≤ (n ^ 2 : ℝ) / ((t : ℝ) ^ (0.5 + 0.25 * ε)))
    (hbat : ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K, ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω)
      (samplingSchedule subGaussian ε a) t) M₀‖ ≤ (n ^ 2 : ℝ) / ((t : ℝ) ^ (0.25 * ε)))
    (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsMetaISADRun h P φ (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω)
      (samplingSchedule subGaussian ε a) t) (β ω) (x ω) (y ω) (z ω))
    (hapo : ∀ᵐ ω ∂μ, IsAdaptivePenaltySeq h φ (gramMinEig (expectedMatrix μ M₀))
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule subGaussian ε a) t)
      (β ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 + ‖y ω (t + 1) - y ω t‖ ^ 2 +
        ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0) ∧
      (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t))) ∧
      (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
            gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀))) := by
  let θ := samplingSchedule subGaussian ε a
  obtain ⟨T₀, hT₀, _, _, hbatch⟩ := eventually_batch_size_ge (subGaussian := subGaussian) hε ha
  obtain ⟨A₂, _, hratio⟩ := exists_step_ratio_le (subGaussian := subGaussian) hε ha
  let s : ℕ → ℝ := fun t ↦ ((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)
  filter_upwards [hslln, hcum, hbat, hbdd, hrun, hapo]
    with ω hω_M ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ hω_bdd hω_run hω_apo
  refine metaISAD_converges_of_rates hh hφ hφ_conv hP hlsc hσ hε hω_run hω_apo hω_bdd hω_M
    (K₀ := max T₀ (max K₁ K₂)) (s := s) (MHat := fun t ↦ batchMeanMatrix (fun k ↦ MSeq k ω) θ t)
    (A₂ := A₂) (C_δ := (n ^ 2 : ℝ)) (C_hat := (n ^ 2 : ℝ)) (fun t ht ↦ ?_)
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht.le
  exact ⟨sampleMeanMatrix_sub_eq_step_smul (fun k ↦ MSeq k ω) (expectedMatrix μ M₀)
    (hbatch t htT₀).1, by dsimp [s]; positivity, hratio t (hT₀.trans htT₀),
    by simpa [estimatorError_def] using
      hK₁ t (lt_of_le_of_lt ((le_max_left K₁ K₂).trans (le_max_right _ _)) ht),
    by simpa [estimatorError_def] using
      hK₂ t (lt_of_le_of_lt ((le_max_right K₁ K₂).trans (le_max_right _ _)) ht)⟩

/-- Almost-sure convergence of `Meta-ISAD` under the bounded-variance polynomial sampling schedule
(`subGaussian = false`) assuming pairwise independent identically distributed samples and
`HasSurjectiveBoundedVar`. -/
theorem metaISAD_clusterPt_critical_ae_boundedVar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → EReal}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} {ε a : ℝ}
    {β : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h)
    (hφ : ContDiff ℝ 2 φ) (hφ_conv : ConvexOn ℝ Set.univ φ) (hP : IsProperEReal P)
    (hlsc : LowerSemicontinuous P)
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hε : 0 < ε) (ha : 0 < a) (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsMetaISADRun h P φ
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule false ε a) t)
      (β ω) (x ω) (y ω) (z ω))
    (hapo : ∀ᵐ ω ∂μ, IsAdaptivePenaltySeq h φ (gramMinEig (expectedMatrix μ M₀))
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule false ε a) t)
      (β ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 + ‖y ω (t + 1) - y ω t‖ ^ 2 +
        ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0) ∧
      (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t))) ∧
      (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
            gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀))) := by
  have hlp := (hasSurjectiveBoundedVar_iff.mp hassum1).2
  exact metaISAD_clusterPt_critical_ae_of_errors false hh hφ hφ_conv hP hlsc
    (hasFullRankExpectation_iff.mp hassum1.hasFullRankExpectation) hε ha
    (tendsto_sampleMeanMatrix_ae (θ := samplingSchedule false ε a) hindep hident
      (fun i j ↦ (hlp i j).integrable one_le_two)
      (tendsto_samplingSchedule_atTop (subGaussian := false) hε ha))
    (boundedVar_estimatorError_infinitelyOften_eq_zero hindep hident hlp hε ha
      (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2
    (boundedVar_batchError_infinitelyOften_eq_zero hindep hident hlp hε ha
      (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2 hbdd hrun hapo

/-- Unified almost-sure `Meta-ISAD` convergence across both sampling regimes (`subGaussian : Bool`)
under `HasSurjectiveBoundedVar` (and `HasSubgaussianEntries` when `subGaussian = true`). -/
theorem metaISAD_clusterPt_critical_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (subGaussian : Bool) {ε a : ℝ} {β : Ω → ℕ → ℝ}
    {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hP : IsProperEReal P) (hlsc : LowerSemicontinuous P)
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hassum4 : subGaussian = true → HasSubgaussianEntries μ MSeq) (hε : 0 < ε) (ha : 0 < a)
    (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsMetaISADRun h P φ
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule subGaussian ε a) t)
      (β ω) (x ω) (y ω) (z ω))
    (hapo : ∀ᵐ ω ∂μ, IsAdaptivePenaltySeq h φ (gramMinEig (expectedMatrix μ M₀))
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule subGaussian ε a) t)
      (β ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 + ‖y ω (t + 1) - y ω t‖ ^ 2 +
        ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0) ∧
      (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t))) ∧
      (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
            gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀))) := by
  have hlp := (hasSurjectiveBoundedVar_iff.mp hassum1).2
  have hs := (samplingRegime_summary subGaussian hindep hident hassum1 hassum4 hε ha).1
  refine metaISAD_clusterPt_critical_ae_of_errors subGaussian hh hφ hφ_conv hP hlsc
    (hasFullRankExpectation_iff.mp hassum1.hasFullRankExpectation) hε ha hs ?_ ?_ hbdd hrun hapo
  · cases subGaussian with
    | false => exact (boundedVar_estimatorError_infinitelyOften_eq_zero_of_iIndepFun
        hindep hident hlp hε ha (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2
    | true => exact (subgaussian_estimatorError_infinitelyOften_eq_zero
        hindep hident (hassum4 rfl) hε ha (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2
  · cases subGaussian with
    | false => exact (boundedVar_batchError_infinitelyOften_eq_zero (fun _ _ hne ↦
        hindep.indepFun hne) hident hlp hε ha (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2
    | true => exact (subgaussian_batchError_infinitelyOften_eq_zero
        hindep hident (hassum4 rfl) hε ha (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))).2.2

/-- End-to-end almost-sure convergence of `ISAD - Bounded Hessian` without an external oracle. -/
theorem boundedHessianISAD_clusterPt_critical_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (subGaussian : Bool) {γ ε_sample a ε_apo : ℝ}
    {β : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h)
    (hbh : HasBoundedHessian γ h) (hγ : 0 < γ) (hP : IsProperEReal P)
    (hlsc : LowerSemicontinuous P) (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hassum4 : subGaussian = true → HasSubgaussianEntries μ MSeq) (hε_sample : 0 < ε_sample)
    (ha : 0 < a) (hε_apo : 0 < ε_apo) (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsBoundedHessianISADRun h P γ ε_apo
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule subGaussian ε_sample a) t)
      (β ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 + ‖y ω (t + 1) - y ω t‖ ^ 2 +
        ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0) ∧
      (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t))) ∧
      (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
            gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀))) := by
  have hφ_cd : ContDiff ℝ 2 (boundedHessianPhi γ h) := by
    rw [show boundedHessianPhi γ h = (fun u ↦ (γ / 2) * ‖u‖ ^ 2) - h from
      funext fun u ↦ by simp [boundedHessianPhi_apply]]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub hh
  have hslln := (samplingRegime_summary subGaussian hindep hident hassum1 hassum4 hε_sample ha).1
  exact metaISAD_clusterPt_critical_ae subGaussian hh hφ_cd (convexOn_boundedHessianPhi hh hbh)
    hP hlsc hindep hident hassum1 hassum4 hε_sample ha hbdd
    (hrun.mono fun _ hω ↦ hω.isMetaISADRun (hh.of_le (by norm_num)) hγ hε_apo)
    (boundedHessianISAD_isAdaptivePenaltySeq_ae hh hbh hγ hε_apo
      hassum1.hasFullRankExpectation hslln hrun)

/-- End-to-end almost-sure convergence of `ISAD - General Case` without an external oracle. -/
theorem generalISAD_clusterPt_critical_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n] {h φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → EReal} {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} (subGaussian : Bool) {ε_sample a ε_apo : ℝ}
    {β ζ ξ : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)} (hh : ContDiff ℝ 2 h)
    (hφ : ContDiff ℝ 2 φ) (hφ_conv : ConvexOn ℝ Set.univ φ) (hP : IsProperEReal P)
    (hlsc : LowerSemicontinuous P) (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hassum4 : subGaussian = true → HasSubgaussianEntries μ MSeq) (hε_sample : 0 < ε_sample)
    (ha : 0 < a) (hε_apo : 0 < ε_apo) (hbdd : ∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω))
    (hrun : ∀ᵐ ω ∂μ, IsGeneralISADRun h P φ ε_apo
      (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) (samplingSchedule subGaussian ε_sample a) t)
      (β ω) (ζ ω) (ξ ω) (x ω) (y ω) (z ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t ↦ ‖x ω (t + 1) - x ω t‖ ^ 2 + ‖y ω (t + 1) - y ω t‖ ^ 2 +
        ‖z ω (t + 1) - z ω t‖ ^ 2) atTop (nhds 0) ∧
      (∃ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t))) ∧
      (∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff P yStar ∧
            gradient h xStar = (expectedMatrix μ M₀)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix μ M₀).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀))) := by
  have hslln := (samplingRegime_summary subGaussian hindep hident hassum1 hassum4 hε_sample ha).1
  exact metaISAD_clusterPt_critical_ae subGaussian hh hφ hφ_conv hP hlsc hindep hident hassum1
    hassum4 hε_sample ha hbdd (hrun.mono fun _ hω ↦ hω.isMetaISADRun)
    (generalISAD_isAdaptivePenaltySeq_ae hh hφ hε_apo hassum1.hasFullRankExpectation
      hslln hbdd hrun)

/-- End-to-end rectangular-to-square bridge ($m \le n$): extends any `HasSurjectiveBoundedVar`
model to a full-rank square model with identical composite critical set and almost-sure `ISAD`
criticality. -/
theorem rectangular_compositeObj_critical_bridge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} [NeZero n] (hmn : m ≤ n)
    {h φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin m) → EReal}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    (subGaussian : Bool) {ε_sample a ε_apo : ℝ} (hh : ContDiff ℝ 2 h) (hφ : ContDiff ℝ 2 φ)
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hP : IsProperEReal P) (hlsc : LowerSemicontinuous P)
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hassum4 : subGaussian = true →
      ∀ (t : ℕ) (r : Fin m) (c : Fin n), IsSubgaussianRV μ (fun ω ↦ MSeq t ω r c))
    (hε_sample : 0 < ε_sample) (ha : 0 < a) (hε_apo : 0 < ε_apo) :
    ∃ v : Fin (n - m) → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      let P' := extendNonsmoothObj hmn P
      let MSeq' : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ :=
        fun k ω ↦ extendMatrixSquare hmn (MSeq k ω) v
      let M₀' : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ extendMatrixSquare hmn (M₀ ω) v
      HasFullRankExpectation μ M₀' ∧ HasSurjectiveBoundedVar μ M₀' ∧
        criticalSet (compositeObj h P' (expectedMatrix μ M₀')) =
          criticalSet (compositeObj h P (expectedMatrix μ M₀)) ∧
        ∀ {β ζ ξ : Ω → ℕ → ℝ} {x y z : Ω → ℕ → EuclideanSpace ℝ (Fin n)},
          (∀ᵐ ω ∂μ, IsBoundedTrajectory (x ω) (y ω) (z ω)) →
          (∀ᵐ ω ∂μ, IsGeneralISADRun h P' φ ε_apo
            (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq' k ω)
              (samplingSchedule subGaussian ε_sample a) t)
            (β ω) (ζ ω) (ξ ω) (x ω) (y ω) (z ω)) →
          ∀ᵐ ω ∂μ, ∀ xStar yStar zStar : EuclideanSpace ℝ (Fin n),
            MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (x ω t, y ω t, z ω t)) →
              xStar ∈ criticalSet (compositeObj h P (expectedMatrix μ M₀)) := by
  obtain ⟨v, hfull, hsurj'⟩ := exists_extendMatrixSquare_hasFullRankExpectation hmn hassum1
  refine ⟨v, ?_⟩; dsimp only
  let P' := extendNonsmoothObj hmn P
  let MSeq' : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ := fun k ω ↦ extendMatrixSquare hmn (MSeq k ω) v
  have hcrit_eq : criticalSet (compositeObj h P'
      (expectedMatrix μ (fun ω ↦ extendMatrixSquare hmn (M₀ ω) v))) =
      criticalSet (compositeObj h P (expectedMatrix μ M₀)) := by
    rw [expectedMatrix_extendMatrixSquare hmn μ M₀ v]
    exact (criticalSet_compositeObj_extendMatrixSquare_eq hmn h P (expectedMatrix μ M₀) v).symm
  have hmeas_ext : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ extendMatrixSquare hmn A v) :=
    (continuous_matrix fun r c ↦ by
      by_cases hr : (r : ℕ) < m
      · simpa [hr] using continuous_id.matrix_elem (⟨r, hr⟩ : Fin m) c
      · simpa [hr] using continuous_const).measurable
  have hassum4' : subGaussian = true → HasSubgaussianEntries μ MSeq' := fun hsg ↦ by
    rw [hasSubgaussianEntries_iff]; intro t r c
    by_cases hr : (r : ℕ) < m
    · simpa [MSeq', hr] using hassum4 hsg t ⟨r, hr⟩ c
    · let val : ℝ := (v ⟨(r : ℕ) - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hr) (by omega)⟩ :
        EuclideanSpace ℝ (Fin n)).ofLp c
      rw [show (fun ω ↦ MSeq' t ω r c) = fun _ ↦ val by ext ω; simp [MSeq', hr, val]]
      exact isSubgaussianRV_of_ae_abs_le measurable_const.aestronglyMeasurable (abs_nonneg val)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  refine ⟨hfull, hsurj', hcrit_eq, fun hbdd hrun ↦ ?_⟩
  filter_upwards [generalISAD_clusterPt_critical_ae subGaussian hh hφ hφ_conv
    ((isProperEReal_extendNonsmoothObj_iff hmn).mpr hP)
    (lowerSemicontinuous_extendNonsmoothObj hmn hlsc)
    (hindep.comp (fun _ A ↦ extendMatrixSquare hmn A v) fun _ ↦ hmeas_ext)
    (fun k ↦ (hident k).comp hmeas_ext) hsurj' hassum4' hε_sample ha hε_apo hbdd hrun]
    with ω hω xStar yStar zStar hcl
  rw [← hcrit_eq]; exact (hω.2.2 xStar yStar zStar hcl).2.2.2

/-- End-to-end instantiation of `boundedHessianISAD_clusterPt_critical_ae` and
`generalISAD_clusterPt_critical_ae` on the 2D Rademacher witness across both sampling regimes,
deducing $0 \in \mathrm{Crit}(h + P \circ \mathbb{E}[M_0])$. -/
theorem witness_endToEnd_convergence :
    (∀ subGaussian : Bool,
      let θ := samplingSchedule subGaussian 1 1
      (∀ᵐ _ω ∂rademacherSeqMeasure, ∀ xStar yStar zStar : EuclideanSpace ℝ (Fin 2),
        MapClusterPt (xStar, yStar, zStar) atTop (fun t ↦ (witnessX t, witnessY t, witnessZ t)) →
          -zStar ∈ VariationalAnalysis.innerLimitingSubdiff witnessP yStar ∧
            gradient witnessH xStar =
              (expectedMatrix rademacherSeqMeasure witnessM0)ᵀ.toEuclideanLin zStar ∧
            (expectedMatrix rademacherSeqMeasure witnessM0).toEuclideanLin xStar = yStar ∧
            xStar ∈ criticalSet
              (compositeObj witnessH witnessP (expectedMatrix rademacherSeqMeasure witnessM0))) ∧
      (∀ᵐ ω ∂rademacherSeqMeasure,
        IsAdaptivePenaltySeq witnessH (boundedHessianPhi 1 witnessH)
          (gramMinEig (expectedMatrix rademacherSeqMeasure witnessM0))
          (fun t ↦ sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ t)
          (witnessBetaBH θ ω) witnessX witnessY witnessZ ∧
        IsAdaptivePenaltySeq witnessH 0
          (gramMinEig (expectedMatrix rademacherSeqMeasure witnessM0))
          (fun t ↦ sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ t)
          (witnessBetaGen θ ω) witnessX witnessY witnessZ)) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ criticalSet
      (compositeObj witnessH witnessP (expectedMatrix rademacherSeqMeasure witnessM0)) := by
  obtain ⟨hindep, hident, -, hfull, hsurj, hsubG, -, hh_cd, hh_bh, h0_cd, h0_conv,
    hP_prop, hP_lsc, -, -, hbdd, htend0, hruns⟩ := witness_joint_nonvacuity
  have hslln : ∀ subG : Bool, ∀ᵐ ω ∂rademacherSeqMeasure,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ witnessMSeq k ω) (samplingSchedule subG 1 1) t)
        atTop (nhds (expectedMatrix rademacherSeqMeasure witnessM0)) := fun subG ↦
    (samplingRegime_summary subG hindep (fun k ↦ hident (k + 1)) hsurj (fun _ ↦ hsubG)
      zero_lt_one zero_lt_one).1
  refine ⟨fun subG ↦ ⟨(boundedHessianISAD_clusterPt_critical_ae subG hh_cd hh_bh zero_lt_one
      hP_prop hP_lsc hindep (fun k ↦ hident (k + 1)) hsurj (fun _ ↦ hsubG) zero_lt_one zero_lt_one
      zero_lt_one (Filter.Eventually.of_forall fun _ ↦ hbdd)
      (Filter.Eventually.of_forall fun ω ↦ (hruns subG ω).1)).mono fun _ h ↦ h.2.2, by
    filter_upwards [boundedHessianISAD_isAdaptivePenaltySeq_ae hh_cd hh_bh zero_lt_one zero_lt_one
        hfull (hslln subG) (Filter.Eventually.of_forall fun ω ↦ (hruns subG ω).1),
      generalISAD_isAdaptivePenaltySeq_ae hh_cd h0_cd zero_lt_one hfull (hslln subG)
        (Filter.Eventually.of_forall fun _ ↦ hbdd)
        (Filter.Eventually.of_forall fun ω ↦ (hruns subG ω).2)] with ω h1 h2
    exact ⟨h1, h2⟩⟩, ?_⟩
  obtain ⟨_, hω⟩ := (generalISAD_clusterPt_critical_ae true hh_cd h0_cd h0_conv hP_prop hP_lsc
    hindep (fun k ↦ hident (k + 1)) hsurj (fun _ ↦ hsubG) zero_lt_one zero_lt_one zero_lt_one
    (Filter.Eventually.of_forall fun _ ↦ hbdd)
    (Filter.Eventually.of_forall fun ω ↦ (hruns true ω).2)).exists
  exact (hω.2.2 0 0 0 htend0.mapClusterPt).2.2.2

end MainConvergenceAndCorollaries

end Papers.arxiv_2305_01055
