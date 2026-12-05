module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Decentralized
   Constraint-Coupled Optimization with Inexact Oracle", arXiv:2309.06330,
   https://arxiv.org/abs/2309.06330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06330.MainConvergence
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples and Non-Vacuity Witness for `Theorem main_theorem`

Provides:
1. `iddgtMatrix_not_isIrreducible_completeConsensus`: Case-1 counterexample refuting the proof claim
   (`iDDGT.tex:798`) that `M` is always irreducible under `Assumption 2 (W)` (when `σ = 0`).
2. `main_theorem_max_divergence_counterexample`: Case-1 counterexample on
   `Matrix.nearBipartiteGossipFin2` refuting the literal `\max` step-size bound in `step_condition`
   (`iDDGT.tex:785`), proving unbounded divergence of the iDDGT iterates via a quadratic Lyapunov
   invariant `Q(u, v) = u^2 + 0.9898 u v + 1.9306 v^2` with multiplier `1.9306 > 1`.
3. `main_theorem_nonvacuity_witness`: concrete joint non-vacuity witness on the non-symmetric
   `Matrix.lazyDirectedCycleFin3` with heterogeneous `μ ≠ l`, rank-deficient `A`, nonzero `b`,
   and explicit `Nat.ceil` AGD iteration counts driving `main_theorem_agd`.

## Main declarations

* `iddgtMatrix_not_isIrreducible_completeConsensus`
* `main_theorem_max_divergence_counterexample`
* `main_theorem_nonvacuity_witness`
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace
open Filter Set

namespace Papers.arxiv_2309_06330

/-! ### 1. Shared Local Helpers for Concrete Mixing and Coupling Constants -/

section ConcreteHelpers

private lemma half_norm_sq_sc (c : ℝ) {d_i : ℕ} :
    StrongConvexOn Set.univ c (fun x : EuclideanSpace ℝ (Fin d_i) ↦ (c / 2) * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun x : EuclideanSpace ℝ (Fin d_i) ↦
      (c / 2) * ‖x‖ ^ 2 - c / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x; ring
  rw [hzero]
  exact convexOn_const (0 : ℝ) convex_univ

private lemma half_norm_sq_sm (c : ℝ) (hc : 0 ≤ c) {d_i : ℕ} :
    TauCeti.HasLipschitzGrad c
      (fun x : EuclideanSpace ℝ (Fin d_i) ↦ (c / 2) * ‖x‖ ^ 2)
      (fun x : EuclideanSpace ℝ (Fin d_i) ↦ c • x) := by
  have h1 : TauCeti.HasLipschitzGrad (1 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin d_i) ↦ ‖x‖ ^ 2 / 2) id :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hc, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := (h1.hasFDerivAt x).const_smul c
    have hfn : c • (fun z : EuclideanSpace ℝ (Fin d_i) ↦ ‖z‖ ^ 2 / 2) =
        fun z : EuclideanSpace ℝ (Fin d_i) ↦ (c / 2) * ‖z‖ ^ 2 := by
      ext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfn] at hfd
    refine hfd.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, id_eq, smul_eq_mul, real_inner_smul_left]
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]

private lemma sigma_consts_id_fin2 :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    globalCouplingCLM A ≠ 0 ∧ sigmaMaxA A = Real.sqrt 2 ∧
      sigmaMinA A = Real.sqrt 2 ∧ sigmaMaxBoldA A = 1 := by
  intro d A
  have hnorm_eq : ∀ u : StackedX d, ‖u‖ ^ 2 = (u 0 0) ^ 2 + (u 1 0) ^ 2 := fun u ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hA_sq : ∀ u : StackedX d, ‖globalCouplingCLM A u‖ ^ 2 = (u 0 0 + u 1 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, globalCouplingCLM_apply, Fin.sum_univ_two, PiLp.add_apply]
    simp_rw [localCLM_apply]
    have h0 : ((A 0).toEuclideanLin (u 0)).ofLp 0 = u 0 0 := by simp [A, Matrix.toEuclideanLin]
    have h1 : ((A 1).toEuclideanLin (u 1)).ofLp 0 = u 1 0 := by simp [A, Matrix.toEuclideanLin]
    rw [h0, h1]
  let onesX : StackedX d := WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 ![1]
  have hones_sq : ‖onesX‖ ^ 2 = 2 := by
    rw [hnorm_eq]; simp [onesX]; norm_num
  have hones_norm : ‖onesX‖ = Real.sqrt 2 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hones_sq.symm).symm
  have hAones : ‖globalCouplingCLM A onesX‖ = 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hA_sq]; simp [onesX]; norm_num
  have hA_ne : globalCouplingCLM A ≠ 0 := fun h0 ↦ by
    have h1 := hAones
    simp [h0] at h1
  have hσ_max : sigmaMaxA A = Real.sqrt 2 := by
    rw [sigmaMaxA_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun u ↦ ?_
      have hsq : ‖globalCouplingCLM A u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hA_sq, hnorm_eq]
        have hdiff_sq : 0 ≤ (u 0 0 - u 1 0) ^ 2 := sq_nonneg _
        have hid : (u 0 0 + u 1 0) ^ 2 + (u 0 0 - u 1 0) ^ 2 =
            2 * ((u 0 0) ^ 2 + (u 1 0) ^ 2) := by ring
        linarith only [hdiff_sq, hid]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u))
    · have hle := (globalCouplingCLM A).le_opNorm onesX
      rw [hAones, hones_norm] at hle
      have h2_eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
      have hmul : Real.sqrt 2 * Real.sqrt 2 ≤ ‖globalCouplingCLM A‖ * Real.sqrt 2 := by
        linarith
      exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr (by norm_num))
  have hσ_min : sigmaMinA A = Real.sqrt 2 := by
    obtain ⟨v, hv_orth, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_ne
    let kerVec : StackedX d := WithLp.toLp 2 fun i : Fin 2 ↦
      WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1]
    have hker : kerVec ∈ LinearMap.ker (globalCouplingCLM A).toLinearMap := by
      rw [LinearMap.mem_ker]
      ext j
      simp [globalCouplingCLM_apply, localCLM_apply, Fin.sum_univ_two, kerVec, A,
        Matrix.toEuclideanLin]
    have hinner0 : ⟪kerVec, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hv_orth kerVec hker
    have hv_eq_coord : v 0 0 = v 1 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct] at hinner0
      simp [kerVec, dotProduct] at hinner0
      linarith
    have hv_sq : (v 0 0) ^ 2 + (v 1 0) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rwa [hnorm_eq] at h1
    have hAv_sq : ‖globalCouplingCLM A v‖ ^ 2 = 2 := by
      rw [hA_sq, hv_eq_coord]
      rw [hv_eq_coord] at hv_sq
      have h1 : (v 1 0 + v 1 0) ^ 2 = 4 * (v 1 0) ^ 2 := by ring
      linarith only [h1, hv_sq]
    rw [sigmaMinA_def, ← hv_eq]
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hAv_sq.symm).symm
  have hbold : sigmaMaxBoldA A = 1 := by
    have hnorm_bold : ∀ u : StackedX d, ‖blockDiagCLM A u‖ = ‖u‖ := fun u ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockDiagCLM_apply, localCLM_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [A, Matrix.toEuclideanLin]
    let e0 : StackedX d := WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then WithLp.toLp 2 ![1] else 0
    have he0 : ‖e0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hnorm_eq]; simp [e0]
    rw [sigmaMaxBoldA_def]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [hnorm_bold u, one_mul]) ?_
    have hle := (blockDiagCLM A).le_opNorm e0
    rwa [hnorm_bold e0, he0, mul_one] at hle
  exact ⟨hA_ne, hσ_max, hσ_min, hbold⟩

end ConcreteHelpers

/-! ### 2. Proof-Step Refutation: Reducibility of `M` when `σ = 0` (`iDDGT.tex:798`) -/

section IrreducibilityCounterexample

/-- **Case-1 proof-claim refutation (`iDDGT.tex:798`)**:
all hypotheses of `Theorem main_theorem` (including the repaired `min` step-size bound) hold for
`W = Matrix.completeConsensus (Fin 2)`, yet `iddgtMatrix W A μ l β` has an identically zero
second row (`σ = 0`) and hence is not irreducible (`¬ IsIrreducible`). -/
theorem iddgtMatrix_not_isIrreducible_completeConsensus :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let l : Fin 2 → ℝ := fun _ ↦ 1
    let W := Matrix.completeConsensus (Fin 2)
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let β : ℝ := 1 / 32
    AgentSmoothStrongConvex f g μ l ∧ IsValidMixingMatrix W ∧
      globalCouplingCLM A ≠ 0 ∧ IsCoupledProblemFeasible A b ∧
      0 < β ∧
      β < min (muMin μ / sigmaMaxBoldA A ^ 2)
        ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
          (16 * sigmaMaxBoldA A ^ 4 * (2 : ℕ) * lMax l)) ∧
      ¬ (iddgtMatrix W A μ l β).IsIrreducible := by
  intro d f g μ l W A b β
  have hsc_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = f 0 :=
    funext fun x ↦ by dsimp [f]; ring
  have hsc : ∀ i : Fin 2, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦
    hsc_eq ▸ half_norm_sq_sc 1
  have hsm : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hposW : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    simp [W, Matrix.completeConsensus_apply]
  have hW : IsValidMixingMatrix W := by
    refine (isValidMixingMatrix_def W).mpr ⟨?_, ?_, fun i ↦ hposW i i⟩
    · exact ⟨fun i j ↦ (hposW i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hposW i j⟩
    · rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ (hposW i j).le, ?_, ?_⟩ <;>
        intro k <;> simp [W, Matrix.completeConsensus_apply]
  obtain ⟨hA_ne, _, hσ_min, hsbA⟩ := sigma_consts_id_fin2
  have hσ0 : consensusCoeff W = 0 := by simp [consensusCoeff_def, W]
  have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
  have hlM : lMax l = 1 := by rw [lMax_def]; simp [l]
  have hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * (2 : ℕ) * lMax l)) := by
    rw [hσ0, hσ_min, hsbA, hμm, hlM, Real.sq_sqrt (by norm_num)]
    norm_num [β]
  have hnot_irr : ¬ (iddgtMatrix W A μ l β).IsIrreducible := fun h_irr ↦ by
    obtain ⟨j, hj⟩ := h_irr.exists_pos (1 : Fin 4)
    have hzero : iddgtMatrix W A μ l β 1 j = 0 := by
      rw [iddgtMatrix_def]
      fin_cases j <;> simp [hσ0]
    linarith
  refine ⟨hAssump, hW, hA_ne, (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩,
    by norm_num [β], hβ_lt, hnot_irr⟩

end IrreducibilityCounterexample

/-! ### 3. Refutation of the Literal `\max` in `step_condition` (`iDDGT.tex:785`) -/

section MaxStepConditionCounterexample

private def divergenceState : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | k + 1 =>
    let (xk, pk, qk) := divergenceState k
    let xnext := if k = 0 then (1 : ℝ) else -qk
    let pnext := (-98 / 100 : ℝ) * pk + (xnext - xk)
    let qnext := (-98 / 100 : ℝ) * (qk + (99 / 100 : ℝ) * pnext)
    (xnext, pnext, qnext)

private lemma divergenceState_rec (m : ℕ) :
    (divergenceState (m + 3)).2.2 =
      -(9898 / 10000 : ℝ) * (divergenceState (m + 2)).2.2 -
        (19306 / 10000 : ℝ) * (divergenceState (m + 1)).2.2 := by
  have hx2 : (divergenceState (m + 2)).1 = -(divergenceState (m + 1)).2.2 := rfl
  have hx3 : (divergenceState (m + 3)).1 = -(divergenceState (m + 2)).2.2 := rfl
  have hq2 : (divergenceState (m + 2)).2.2 =
      (-98 / 100 : ℝ) * ((divergenceState (m + 1)).2.2 +
        (99 / 100 : ℝ) * (divergenceState (m + 2)).2.1) := rfl
  have hp3 : (divergenceState (m + 3)).2.1 =
      (-98 / 100 : ℝ) * (divergenceState (m + 2)).2.1 +
        ((divergenceState (m + 3)).1 - (divergenceState (m + 2)).1) := rfl
  have hq3 : (divergenceState (m + 3)).2.2 =
      (-98 / 100 : ℝ) * ((divergenceState (m + 2)).2.2 +
        (99 / 100 : ℝ) * (divergenceState (m + 3)).2.1) := rfl
  have hp2_solve : (99 / 100 : ℝ) * (divergenceState (m + 2)).2.1 =
      -(100 / 98 : ℝ) * (divergenceState (m + 2)).2.2 - (divergenceState (m + 1)).2.2 := by
    linarith [hq2]
  rw [hq3, hp3, hx3, hx2]
  linarith [hp2_solve]

private lemma divergenceState_succ_z (k : ℕ) :
    (divergenceState (k + 1)).2.1 =
      (divergenceState k).2.1 * (-98 / 100 : ℝ) +
        ((divergenceState (k + 1)).1 - (divergenceState k).1) := by
  dsimp only [divergenceState]; ring

private lemma divergenceState_succ_lam (k : ℕ) :
    (divergenceState (k + 1)).2.2 =
      ((divergenceState k).2.2 + (99 / 100 : ℝ) * (divergenceState (k + 1)).2.1) *
        (-98 / 100 : ℝ) := by
  dsimp only [divergenceState]; ring

private lemma quadLyap_step {a b u v w : ℝ} (hrec : w = -a * u - b * v) :
    w ^ 2 + a * w * u + b * u ^ 2 = b * (u ^ 2 + a * u * v + b * v ^ 2) := by
  rw [hrec]
  ring

/-- **Case-1 counterexample (`Theorem main_theorem` literal `\max` in `step_condition`)**:
on `W = Matrix.nearBipartiteGossipFin2` (`σ = 0.98 < 1`) with `n = 2`, `f_i(x) = ‖x‖^2 / 2`,
`A_i = I_1`, `b = 0`, `δ^k = 4 · (1/2)^k` (`γ = 1/2`), and `β = 99/100`:
* all hypotheses of `Theorem main_theorem` with the paper's literal `\max` bound (`iDDGT.tex:785`)
  hold (`0 < β < max(...) = 1`),
* `iddgtConvRate W A μ l β γ > 1`, and
* the resulting iDDGT sequence diverges unboundedly (`∀ R, ∃ k, R < ‖x k - x^*‖`), refuting
  linear convergence at any rate `θ ≤ 1`. -/
theorem main_theorem_max_divergence_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let f : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : ∀ i : Fin 2, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun _ x ↦ x
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let l : Fin 2 → ℝ := fun _ ↦ 1
    let W := Matrix.nearBipartiteGossipFin2
    let A : ∀ i : Fin 2, Matrix (Fin 1) (Fin (d i)) ℝ := fun _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let β : ℝ := 99 / 100
    let δ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k * 4
    let γ : ℝ := 1 / 2
    ∃ (x : ℕ → StackedX d) (z lam : ℕ → StackedZ 2 1),
      AgentSmoothStrongConvex f g μ l ∧ IsValidMixingMatrix W ∧
      globalCouplingCLM A ≠ 0 ∧ IsCoupledProblemFeasible A b ∧
      0 < β ∧
      β < max (muMin μ / sigmaMaxBoldA A ^ 2)
        ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
          (16 * sigmaMaxBoldA A ^ 4 * (2 : ℕ) * lMax l)) ∧
      IsIDDGTSeq W A b β x z lam ∧ lam 0 = 0 ∧ x 0 = 0 ∧
      ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0 ∧
      (∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1)) ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ k : ℕ, δ (k + 1) = γ * δ k) ∧
      1 < iddgtConvRate W A μ l β γ ∧
      (∀ R : ℝ, ∃ k : ℕ, R < ‖x k - primalOpt f A b‖) ∧
      (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ¬ ∃ C : ℝ, ∀ k : ℕ, ‖x k - primalOpt f A b‖ ≤ C * θ ^ k) := by
  intro d f g μ l W A b β δ γ
  let dVec : StackedZ 2 1 := WithLp.toLp 2 fun i : Fin 2 ↦
    WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1]
  let x : ℕ → StackedX d := fun k ↦ (divergenceState k).1 • dVec
  let z : ℕ → StackedZ 2 1 := fun k ↦ (divergenceState k).2.1 • dVec
  let lam : ℕ → StackedZ 2 1 := fun k ↦ (divergenceState k).2.2 • dVec
  have hsc_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = f 0 :=
    funext fun x ↦ by dsimp [f]; ring
  have hsc : ∀ i : Fin 2, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun _ ↦
    hsc_eq ▸ half_norm_sq_sc 1
  have hsm : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ TauCeti.hasLipschitzGrad_half_norm_sq
  have hAssump : AgentSmoothStrongConvex f g μ l :=
    ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hsc, hsm⟩
  have hposW : ∀ i j : Fin 2, 0 < W i j := fun i j ↦ by
    simp only [W, Matrix.nearBipartiteGossipFin2_apply]
    split_ifs <;> norm_num
  have hW : IsValidMixingMatrix W :=
    (isValidMixingMatrix_def W).mpr
      ⟨⟨fun i j ↦ (hposW i j).le, 1, Nat.one_pos, fun i j ↦ by simpa using hposW i j⟩,
        Matrix.nearBipartiteGossipFin2_mem_doublyStochastic, fun i ↦ hposW i i⟩
  obtain ⟨hA_ne, hσ_max, hσ_min, hsbA⟩ := sigma_consts_id_fin2
  have hfeas : IsCoupledProblemFeasible A b :=
    (isCoupledProblemFeasible_def A b).mpr ⟨0, map_zero _⟩
  have hσ_val : consensusCoeff W = 0.98 := by
    rw [consensusCoeff_eq_l2OpNorm]
    exact Matrix.l2OpNorm_nearBipartiteGossipFin2_sub_completeConsensus
  have hμm : muMin μ = 1 := by rw [muMin_def]; simp [μ]
  have hlM : lMax l = 1 := by rw [lMax_def]; simp [l]
  have hβ_max : β < max (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * (2 : ℕ) * lMax l)) := by
    rw [hsbA, hμm]
    exact lt_of_lt_of_le (by norm_num [β]) (le_max_left _ _)
  have hWdVec : Matrix.kronIdMap W dVec = (-98 / 100 : ℝ) • dVec := by
    ext i j
    fin_cases i <;>
      simp [Matrix.kronIdMap_apply, Fin.sum_univ_two, W, Matrix.nearBipartiteGossipFin2_apply,
        dVec] <;>
      norm_num
  have hAdVec : ∀ u : StackedX d, blockDiagCLM A u = u := fun u ↦ by
    ext i j
    simp [blockDiagCLM_apply, localCLM_apply, A, Matrix.toEuclideanLin]
  have hseq : IsIDDGTSeq W A b β x z lam := by
    refine ⟨fun i ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · simp only [z, x, b, divergenceState, zero_smul, PiLp.zero_apply, map_zero, smul_zero,
        sub_zero]
    · rw [iddgtZUpdate_def, hAdVec, show z k = (divergenceState k).2.1 • dVec from rfl,
        show x (k + 1) - x k = ((divergenceState (k + 1)).1 - (divergenceState k).1) • dVec by
          simp only [x, sub_smul],
        map_smul, hWdVec, smul_smul, ← add_smul]
      change (divergenceState (k + 1)).2.1 • dVec = _
      congr 1
      exact divergenceState_succ_z k
    · rw [iddgtLamUpdate_def, show lam k = (divergenceState k).2.2 • dVec from rfl,
        show z (k + 1) = (divergenceState (k + 1)).2.1 • dVec from rfl,
        smul_smul, ← add_smul, map_smul, hWdVec, smul_smul]
      change (divergenceState (k + 1)).2.2 • dVec = _
      congr 1
      dsimp only [β]
      exact divergenceState_succ_lam k
  have hopt_lam : ∀ v : StackedZ 2 1, primalFullOpt f A v = -v := fun v ↦ by
    ext i j
    have hg := grad_primalBlockOpt hAssump A (v i) i
    have hadj : (localCLM A i).adjoint (v i) = v i := by
      refine ext_inner_right ℝ fun u ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hAe : localCLM A i u = u := by
        ext k; simp [localCLM_apply, A, Matrix.toEuclideanLin]
      rw [hAe, real_inner_comm]
    rw [hadj] at hg
    simp only [g] at hg
    have hv := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w j) hg
    simpa only [primalFullOpt_apply, PiLp.neg_apply] using hv
  have hdVec_sq : ‖dVec‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [dVec]; norm_num
  have hdVec_norm : ‖dVec‖ = Real.sqrt 2 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hdVec_sq.symm).symm
  have herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ 0 := by
    simp [x, lam, divergenceState, hopt_lam, δ]
  have herr : ∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ δ (k + 1) := fun k ↦ by
    cases k with
    | zero =>
      have hx1 : x 1 = dVec := by simp [x, divergenceState]
      have hlam0 : lam 0 = 0 := by simp [lam, divergenceState]
      rw [hx1, hlam0, hopt_lam 0, neg_zero, sub_zero, hdVec_norm]
      have hsqrt_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hδ1 : δ (0 + 1) = 2 := by dsimp only [δ]; norm_num
      linarith
    | succ m =>
      have hx_eq : x (m + 2) = -lam (m + 1) := by
        simp [x, lam, divergenceState, neg_smul]
      rw [hx_eq, hopt_lam (lam (m + 1)), sub_self, norm_zero]
      positivity
  have hθ_gt : 1 < iddgtConvRate W A μ l β γ := by
    rw [iddgtConvRate_def, iddgtRate_def, hσ_val, hσ_min, hsbA, hμm, hlM,
      Real.sq_sqrt (by norm_num)]
    have hrad : (0.98 : ℝ) + 4 * Real.sqrt (β * 1 ^ 4 * (2 : ℕ) * 1 / (2 * 1 ^ 2)) > 1 := by
      have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (β * 1 ^ 4 * (2 : ℕ) * 1 / (2 * 1 ^ 2)) := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num [β]
      linarith
    exact lt_of_lt_of_le hrad (le_trans (le_max_right _ _) (le_max_left _ _))
  have hprimal_opt0 : primalOpt f A b = 0 := by
    refine (primalOpt_unique hAssump A b hA_ne hfeas (x := 0) (map_zero _) fun y _ ↦ ?_).symm
    simp only [Set.mem_ofPred_eq, totalCost_def, f, PiLp.zero_apply, norm_zero]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    norm_num
    positivity
  let q : ℕ → ℝ := fun k ↦ (divergenceState k).2.2
  let Q : ℝ → ℝ → ℝ := fun u v ↦
    u ^ 2 + (9898 / 10000 : ℝ) * u * v + (19306 / 10000 : ℝ) * v ^ 2
  have hQ_lower : ∀ u v : ℝ, v ^ 2 ≤ Q u v := fun u v ↦ by
    have hident : Q u v - v ^ 2 =
        (u + (4949 / 10000 : ℝ) * v) ^ 2 + (68567399 / 100000000 : ℝ) * v ^ 2 := by
      dsimp only [Q]; ring
    have hnn : 0 ≤ Q u v - v ^ 2 := by rw [hident]; positivity
    linarith
  have hQ_upper : ∀ u v : ℝ, Q u v ≤ 4 * max (u ^ 2) (v ^ 2) := fun u v ↦ by
    have huv : u * v ≤ max (u ^ 2) (v ^ 2) := by
      have h1 : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by linarith [sq_nonneg (u - v)]
      linarith [le_max_left (u ^ 2) (v ^ 2), le_max_right (u ^ 2) (v ^ 2)]
    have huv_scaled : (9898 / 10000 : ℝ) * u * v ≤ (9898 / 10000 : ℝ) * max (u ^ 2) (v ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left huv (by norm_num)
    have hu : u ^ 2 ≤ max (u ^ 2) (v ^ 2) := le_max_left _ _
    have hv : v ^ 2 ≤ max (u ^ 2) (v ^ 2) := le_max_right _ _
    have hmax_nn : 0 ≤ max (u ^ 2) (v ^ 2) := le_max_of_le_left (sq_nonneg u)
    dsimp only [Q]
    linarith [huv_scaled, hu, hv, hmax_nn]
  have hQ_pow : ∀ k : ℕ, Q (q (k + 2)) (q (k + 1)) = (19306 / 10000 : ℝ) ^ k * Q (q 2) (q 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      exact quadLyap_step (divergenceState_rec k)
  have hq1_val : q 1 = (-9702 / 10000 : ℝ) := by
    dsimp only [q, divergenceState]
    norm_num
  have hQ0_pos : 0 < Q (q 2) (q 1) := by
    have h1 : (q 1) ^ 2 ≤ Q (q 2) (q 1) := hQ_lower (q 2) (q 1)
    have hq1_sq : (q 1) ^ 2 = (-9702 / 10000 : ℝ) ^ 2 := by rw [hq1_val]
    linarith [h1, hq1_sq, show (0 : ℝ) < (-9702 / 10000 : ℝ) ^ 2 by norm_num]
  have hdiv : ∀ R : ℝ, ∃ k : ℕ, R < ‖x k - primalOpt f A b‖ := fun R ↦ by
    let B : ℝ := max R 0
    have hB0 : 0 ≤ B := le_max_right _ _
    have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 19306 / 10000)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_atTop.mp htend) (4 * B ^ 2 / Q (q 2) (q 1) + 1))
    have hk_strict : 4 * B ^ 2 / Q (q 2) (q 1) < (19306 / 10000 : ℝ) ^ k := by
      linarith [hk k le_rfl]
    have hmul : 4 * B ^ 2 < Q (q (k + 2)) (q (k + 1)) := by
      rw [hQ_pow k, mul_comm]
      exact (div_lt_iff₀ hQ0_pos).mp (by rw [mul_comm (B ^ 2) 4]; exact hk_strict)
    have hmax_gt : B ^ 2 < max (q (k + 2) ^ 2) (q (k + 1) ^ 2) := by
      have hup := hQ_upper (q (k + 2)) (q (k + 1))
      linarith
    have hnorm_step : ∀ m : ℕ, q (m + 1) ^ 2 ≤ ‖x (m + 2) - primalOpt f A b‖ ^ 2 := fun m ↦ by
      rw [hprimal_opt0, sub_zero]
      have hx_eq : x (m + 2) = (-q (m + 1)) • dVec := by
        simp [x, q, divergenceState, neg_smul]
      rw [hx_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hdVec_sq]
      linarith only [sq_nonneg (q (m + 1))]
    rcases lt_max_iff.mp hmax_gt with h_left | h_right
    · refine ⟨k + 3, ?_⟩
      have hsq : B ^ 2 < ‖x (k + 3) - primalOpt f A b‖ ^ 2 :=
        h_left.trans_le (hnorm_step (k + 1))
      have hB_lt : B < ‖x (k + 3) - primalOpt f A b‖ := by
        by_contra! hle
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      exact (le_max_left R 0).trans_lt hB_lt
    · refine ⟨k + 2, ?_⟩
      have hsq : B ^ 2 < ‖x (k + 2) - primalOpt f A b‖ ^ 2 :=
        h_right.trans_le (hnorm_step k)
      have hB_lt : B < ‖x (k + 2) - primalOpt f A b‖ := by
        by_contra! hle
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith
      exact (le_max_left R 0).trans_lt hB_lt
  refine ⟨x, z, lam, hAssump, hW, hA_ne, hfeas, by norm_num [β], hβ_max, hseq,
    by simp [lam, divergenceState], by simp [x, divergenceState], herr0, herr,
    ⟨by norm_num [γ], by norm_num [γ]⟩, fun k ↦ by dsimp only [δ]; rw [pow_succ']; ring,
    hθ_gt, hdiv, fun θ hθ0 hθ1 ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hdiv (max C 0)
  have hle : ‖x k - primalOpt f A b‖ ≤ max C 0 := by
    have h1 := hC k
    have hpow : θ ^ k ≤ 1 := pow_le_one₀ hθ0 hθ1
    have h2a : C * θ ^ k ≤ max C 0 * θ ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hθ0 k)
    have h2b : max C 0 * θ ^ k ≤ max C 0 * 1 :=
      mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
    linarith only [h1, h2a, h2b]
  linarith

end MaxStepConditionCounterexample

/-! ### 4. Joint Non-Vacuity Witness (`Theorem main_theorem` + `main_theorem_agd`) -/

section NonvacuityWitness

private lemma sigma_consts_rankdef_fin3 :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let A : ∀ i : Fin 3, Matrix (Fin 2) (Fin (d i)) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    globalCouplingCLM A ≠ 0 ∧ colSpace A ≠ ⊤ ∧ sigmaMaxA A = Real.sqrt 3 ∧
      sigmaMinA A = Real.sqrt 3 ∧ sigmaMaxBoldA A = 1 := by
  intro d A
  have hA_apply : ∀ u : StackedX d,
      globalCouplingCLM A u = WithLp.toLp 2 ![u 0 0 + u 1 0 + u 2 0, 0] := fun u ↦ by
    ext j
    fin_cases j <;>
      simp [globalCouplingCLM_apply, localCLM_apply, Fin.sum_univ_three, A,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hnorm_eq : ∀ u : StackedX d,
      ‖u‖ ^ 2 = (u 0 0) ^ 2 + (u 1 0) ^ 2 + (u 2 0) ^ 2 := fun u ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hA_sq : ∀ u : StackedX d,
      ‖globalCouplingCLM A u‖ ^ 2 = (u 0 0 + u 1 0 + u 2 0) ^ 2 := fun u ↦ by
    rw [hA_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  let onesX : StackedX d := WithLp.toLp 2 fun _ : Fin 3 ↦ WithLp.toLp 2 ![1]
  have hones_sq : ‖onesX‖ ^ 2 = 3 := by
    rw [hnorm_eq]; simp [onesX]; norm_num
  have hones_norm : ‖onesX‖ = Real.sqrt 3 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hones_sq.symm).symm
  have hAones : ‖globalCouplingCLM A onesX‖ = 3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hA_sq]; simp [onesX]; norm_num
  have hA_ne : globalCouplingCLM A ≠ 0 := fun h0 ↦ by
    have h1 := hAones
    simp [h0] at h1
  have hnot_top : colSpace A ≠ ⊤ := fun htop ↦ by
    let wBad : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hw : wBad ∈ colSpace A := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := (mem_colSpace_iff A wBad).mp hw
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hu
    rw [hA_apply] at h1
    simp [wBad] at h1
  have hσ_max : sigmaMaxA A = Real.sqrt 3 := by
    rw [sigmaMaxA_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 3) fun u ↦ ?_
      have hsq : ‖globalCouplingCLM A u‖ ^ 2 ≤ (Real.sqrt 3 * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), hA_sq, hnorm_eq]
        have h01 : 0 ≤ (u 0 0 - u 1 0) ^ 2 := sq_nonneg _
        have h12 : 0 ≤ (u 1 0 - u 2 0) ^ 2 := sq_nonneg _
        have h02 : 0 ≤ (u 0 0 - u 2 0) ^ 2 := sq_nonneg _
        have hid : (u 0 0 + u 1 0 + u 2 0) ^ 2 +
            (u 0 0 - u 1 0) ^ 2 + (u 1 0 - u 2 0) ^ 2 + (u 0 0 - u 2 0) ^ 2 =
            3 * ((u 0 0) ^ 2 + (u 1 0) ^ 2 + (u 2 0) ^ 2) := by ring
        linarith only [h01, h12, h02, hid]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg u))
    · have hle := (globalCouplingCLM A).le_opNorm onesX
      rw [hAones, hones_norm] at hle
      have h3_eq : (3 : ℝ) = Real.sqrt 3 * Real.sqrt 3 := (Real.mul_self_sqrt (by norm_num)).symm
      have hmul : Real.sqrt 3 * Real.sqrt 3 ≤ ‖globalCouplingCLM A‖ * Real.sqrt 3 := by
        linarith
      exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr (by norm_num))
  have hσ_min : sigmaMinA A = Real.sqrt 3 := by
    obtain ⟨v, hv_orth, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_ne
    let k01 : StackedX d := WithLp.toLp 2 fun i : Fin 3 ↦
      if i = 0 then WithLp.toLp 2 ![1] else if i = 1 then WithLp.toLp 2 ![-1] else 0
    let k12 : StackedX d := WithLp.toLp 2 fun i : Fin 3 ↦
      if i = 1 then WithLp.toLp 2 ![1] else if i = 2 then WithLp.toLp 2 ![-1] else 0
    have hk01 : k01 ∈ LinearMap.ker (globalCouplingCLM A).toLinearMap := by
      rw [LinearMap.mem_ker]
      change globalCouplingCLM A k01 = 0
      rw [hA_apply]
      ext j; fin_cases j <;> simp [k01]
    have hk12 : k12 ∈ LinearMap.ker (globalCouplingCLM A).toLinearMap := by
      rw [LinearMap.mem_ker]
      change globalCouplingCLM A k12 = 0
      rw [hA_apply]
      ext j; fin_cases j <;> simp [k12]
    have hi01 : ⟪k01, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hv_orth k01 hk01
    have hi12 : ⟪k12, v⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hv_orth k12 hk12
    have hv01 : v 0 0 = v 1 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hi01
      simp [k01, dotProduct] at hi01
      linarith
    have hv12 : v 1 0 = v 2 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hi12
      simp [k12, dotProduct] at hi12
      linarith
    have hv_sq : (v 0 0) ^ 2 + (v 1 0) ^ 2 + (v 2 0) ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rwa [hnorm_eq] at h1
    have hAv_sq : ‖globalCouplingCLM A v‖ ^ 2 = 3 := by
      rw [hA_sq, hv01, hv12]
      rw [hv01, hv12] at hv_sq
      have h1 : (v 2 0 + v 2 0 + v 2 0) ^ 2 = 9 * (v 2 0) ^ 2 := by ring
      linarith only [h1, hv_sq]
    rw [sigmaMinA_def, ← hv_eq]
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hAv_sq.symm).symm
  have hbold : sigmaMaxBoldA A = 1 := by
    have hnorm_bold : ∀ u : StackedX d, ‖blockDiagCLM A u‖ = ‖u‖ := fun u ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [blockDiagCLM_apply, localCLM_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp [A, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    let e0 : StackedX d := WithLp.toLp 2 fun i : Fin 3 ↦
      if i = 0 then WithLp.toLp 2 ![1] else 0
    have he0 : ‖e0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [hnorm_eq]; simp [e0]
    rw [sigmaMaxBoldA_def]
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [hnorm_bold u, one_mul]) ?_
    have hle := (blockDiagCLM A).le_opNorm e0
    rwa [hnorm_bold e0, he0, mul_one] at hle
  exact ⟨hA_ne, hnot_top, hσ_max, hσ_min, hbold⟩

private lemma isPrimitive_lazyDirectedCycleFin3 : Matrix.lazyDirectedCycleFin3.IsPrimitive := by
  have hnn : ∀ i j : Fin 3, 0 ≤ Matrix.lazyDirectedCycleFin3 i j := fun i j ↦ by
    simp only [Matrix.lazyDirectedCycleFin3_apply]
    split_ifs <;> norm_num
  refine ⟨hnn, 2, by norm_num, fun i j ↦ ?_⟩
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.lazyDirectedCycleFin3_apply] <;> norm_num

private def witnessAGDT
    (A : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ)
    (g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (μ l : Fin 3 → ℝ) (γ δ0 : ℝ) (k : ℕ) (lamk : StackedZ 3 2) (i : Fin 3) : ℕ :=
  Nat.ceil (Real.sqrt (l i / μ i) * Real.log
    ((3 : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lamk i) i 0‖ ^ 2 /
      ((γ ^ (k + 1) * δ0) ^ 2 * muMin μ ^ 3)))

private def witnessAGDStep
    (W : Matrix (Fin 3) (Fin 3) ℝ) (A : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ)
    (β : ℝ) (g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (μ l : Fin 3 → ℝ) (γ δ0 : ℝ) (k : ℕ)
    (st : StackedX (fun _ : Fin 3 ↦ 1) × StackedZ 3 2 × StackedZ 3 2) :
    StackedX (fun _ : Fin 3 ↦ 1) × StackedZ 3 2 × StackedZ 3 2 :=
  let T := witnessAGDT A g μ l γ δ0 k st.2.2
  let xnext : StackedX (fun _ : Fin 3 ↦ 1) := WithLp.toLp 2 fun i : Fin 3 ↦
    agdIter (μ i) (l i) (innerSubGrad g A (st.2.2 i) i) 0 (T i)
  let znext := iddgtZUpdate W A st.2.1 st.1 xnext
  let lamnext := iddgtLamUpdate W β st.2.2 znext
  (xnext, znext, lamnext)

private def witnessAGDSeq
    (W : Matrix (Fin 3) (Fin 3) ℝ) (A : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ)
    (b : EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (g : Fin 3 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (μ l : Fin 3 → ℝ) (γ δ0 : ℝ) :
    ℕ → StackedX (fun _ : Fin 3 ↦ 1) × StackedZ 3 2 × StackedZ 3 2
  | 0 => (0, WithLp.toLp 2 fun _ : Fin 3 ↦ -(1 / 3 : ℝ) • b, 0)
  | k + 1 => witnessAGDStep W A β g μ l γ δ0 k (witnessAGDSeq W A b β g μ l γ δ0 k)

/-- **Joint non-vacuity witness (`Theorem main_theorem` + `main_theorem_agd`)**:
verifies that every standing and local hypothesis of `main_theorem` and `main_theorem_agd`
holds simultaneously on a concrete non-symmetric directed graph (`Matrix.lazyDirectedCycleFin3`),
rank-deficient coupling matrix (`colSpace A ≠ ⊤`), heterogeneous strong-convexity and smoothness
constants (`μ = ![1, 2, 3]`, `l = ![2, 2, 3]`), nonzero `b = (3, 0)`, `β = 1/400`, and explicit
`Nat.ceil`-step Nesterov AGD schedules, yielding linear convergence `O(θ^k)` with `θ ∈ (0, 1)`. -/
theorem main_theorem_nonvacuity_witness :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let μ : Fin 3 → ℝ := ![1, 2, 3]
    let l : Fin 3 → ℝ := ![2, 2, 3]
    let f : ∀ i : Fin 3, EuclideanSpace ℝ (Fin (d i)) → ℝ :=
      fun i x ↦ (μ i / 2) * ‖x‖ ^ 2
    let g : ∀ i : Fin 3, EuclideanSpace ℝ (Fin (d i)) → EuclideanSpace ℝ (Fin (d i)) :=
      fun i x ↦ μ i • x
    let W := Matrix.lazyDirectedCycleFin3
    let A : ∀ i : Fin 3, Matrix (Fin 2) (Fin (d i)) ℝ := fun _ ↦ Matrix.of ![![1], ![0]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    let β : ℝ := 1 / 400
    let δ0 : ℝ := 1
    let γ : ℝ := 1 / 2
    ∃ (x x0 : ℕ → StackedX d) (z lam : ℕ → StackedZ 3 2) (T : ℕ → Fin 3 → ℕ),
      AgentSmoothStrongConvex f g μ l ∧
      IsValidMixingMatrix W ∧ ¬ W.IsSymm ∧
      globalCouplingCLM A ≠ 0 ∧ colSpace A ≠ ⊤ ∧ IsCoupledProblemFeasible A b ∧
      μ 0 < l 0 ∧ μ 1 = l 1 ∧
      0 < β ∧
      β < min (muMin μ / sigmaMaxBoldA A ^ 2)
        ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
          (16 * sigmaMaxBoldA A ^ 4 * (3 : ℕ) * lMax l)) ∧
      0 < δ0 ∧ γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsIDDGTSeq W A b β x z lam ∧ lam 0 = 0 ∧ x 0 = 0 ∧
      ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ0 ∧
      (∀ k : ℕ, x (k + 1) = WithLp.toLp 2 fun i : Fin 3 ↦
        agdIter (μ i) (l i) (innerSubGrad g A (lam k i) i) (x0 k i) (T k i)) ∧
      (∀ k : ℕ, ∀ i : Fin 3, innerSubGrad g A (lam k i) i (x0 k i) = 0 ∨
        Real.sqrt (l i / μ i) * Real.log
          ((3 : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lam k i) i (x0 k i)‖ ^ 2 /
            ((γ ^ (k + 1) * δ0) ^ 2 * muMin μ ^ 3)) ≤ (T k i : ℝ)) ∧
      (let θ := iddgtConvRate W A μ l β γ
       θ ∈ Set.Ioo (0 : ℝ) 1 ∧
         Matrix.perronRoot (iddgtMatrix W A μ l β) < iddgtRate W A μ l β ∧
         (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, ‖x k - primalOpt f A b‖ ≤ C * θ ^ k) ∧
         (fun k : ℕ ↦ ‖x k - primalOpt f A b‖) =O[atTop] (fun k : ℕ ↦ θ ^ k)) := by
  intro d μ l f g W A b β δ0 γ
  have hμ_pos : ∀ i : Fin 3, 0 < μ i := fun i ↦ by fin_cases i <;> simp [μ]
  have hl_pos : ∀ i : Fin 3, 0 < l i := fun i ↦ by fin_cases i <;> simp [l]
  have hμl : ∀ i : Fin 3, μ i ≤ l i := fun i ↦ by fin_cases i <;> simp [μ, l]
  have hsc : ∀ i : Fin 3, StrongConvexOn Set.univ (μ i) (f i) :=
    fun i ↦ half_norm_sq_sc (μ i)
  have hsm : ∀ i : Fin 3, TauCeti.HasLipschitzGrad (l i) (f i) (g i) :=
    fun i ↦ (half_norm_sq_sm (μ i) (hμ_pos i).le).mono (hμl i)
  have hAssump : AgentSmoothStrongConvex f g μ l := ⟨hμ_pos, hl_pos, hsc, hsm⟩
  have hW : IsValidMixingMatrix W :=
    (isValidMixingMatrix_def W).mpr
      ⟨isPrimitive_lazyDirectedCycleFin3, Matrix.lazyDirectedCycleFin3_mem_doublyStochastic,
        fun i ↦ by simp [W, Matrix.lazyDirectedCycleFin3_apply]⟩
  obtain ⟨hA_ne, hnot_top, _, hσ_min, hsbA⟩ := sigma_consts_rankdef_fin3
  have hfeas : IsCoupledProblemFeasible A b := by
    refine (isCoupledProblemFeasible_def A b).mpr
      ⟨WithLp.toLp 2 fun _ : Fin 3 ↦ WithLp.toLp 2 ![1], ?_⟩
    ext j
    fin_cases j <;>
      simp [globalCouplingCLM_apply, localCLM_apply, Fin.sum_univ_three, A, b,
        Matrix.toEuclideanLin]
    norm_num
  have hσ_val : consensusCoeff W = 1 / 2 := by
    rw [consensusCoeff_eq_l2OpNorm]
    exact Matrix.l2OpNorm_lazyDirectedCycleFin3_sub_completeConsensus
  have hμm : muMin μ = 1 := by
    refine le_antisymm (muMin_le μ 0) ?_
    rw [muMin_def]
    exact Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp [μ]
  have hlM : lMax l = 3 := by
    refine le_antisymm ?_ (by simpa [l] using le_lMax l 2)
    rw [lMax_def]
    exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [l] <;> norm_num
  have hβ_lt : β < min (muMin μ / sigmaMaxBoldA A ^ 2)
      ((1 - consensusCoeff W) ^ 2 * sigmaMinA A ^ 2 * muMin μ ^ 2 /
        (16 * sigmaMaxBoldA A ^ 4 * (3 : ℕ) * lMax l)) := by
    rw [hσ_val, hσ_min, hsbA, hμm, hlM, Real.sq_sqrt (by norm_num)]
    norm_num [β]
  let seq := witnessAGDSeq W A b β g μ l γ δ0
  let x : ℕ → StackedX d := fun k ↦ (seq k).1
  let z : ℕ → StackedZ 3 2 := fun k ↦ (seq k).2.1
  let lam : ℕ → StackedZ 3 2 := fun k ↦ (seq k).2.2
  let x0 : ℕ → StackedX d := fun _ ↦ 0
  let T : ℕ → Fin 3 → ℕ := fun k i ↦ witnessAGDT A g μ l γ δ0 k (lam k) i
  have hseq : IsIDDGTSeq W A b β x z lam := by
    refine ⟨fun i ↦ ?_, fun k ↦ rfl, fun k ↦ rfl⟩
    simp only [z, x, seq, witnessAGDSeq, PiLp.zero_apply, map_zero, zero_sub]
    change (-(1 / 3 : ℝ)) • b = -(((3 : ℕ) : ℝ)⁻¹ • b)
    rw [neg_smul]
    congr 2
    norm_num
  have hlam0 : lam 0 = 0 := rfl
  have hx0 : x 0 = 0 := rfl
  have herr0 : ‖x 0 - primalFullOpt f A (lam 0)‖ ≤ δ0 := by
    have hopt0 : primalFullOpt f A 0 = 0 := by
      ext i j
      have hg := grad_primalBlockOpt hAssump A 0 i
      rw [map_zero, neg_zero] at hg
      have hsm_mul := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v j) hg
      simp only [g, PiLp.smul_apply, smul_eq_mul] at hsm_mul
      have hne : μ i ≠ 0 := (hμ_pos i).ne'
      simp [primalFullOpt_apply, mul_eq_zero.mp hsm_mul |>.resolve_left hne]
    rw [hx0, hlam0, hopt0, sub_self, norm_zero]
    norm_num [δ0]
  have hstep_agd : ∀ k : ℕ, x (k + 1) = WithLp.toLp 2 fun i : Fin 3 ↦
      agdIter (μ i) (l i) (innerSubGrad g A (lam k i) i) (x0 k i) (T k i) := fun _ ↦ rfl
  have hT : ∀ k : ℕ, ∀ i : Fin 3, innerSubGrad g A (lam k i) i (x0 k i) = 0 ∨
      Real.sqrt (l i / μ i) * Real.log
        ((3 : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lam k i) i (x0 k i)‖ ^ 2 /
          ((γ ^ (k + 1) * δ0) ^ 2 * muMin μ ^ 3)) ≤ (T k i : ℝ) := fun k i ↦
    Or.inr (Nat.le_ceil _)
  have herr : ∀ k : ℕ, ‖x (k + 1) - primalFullOpt f A (lam k)‖ ≤ γ ^ (k + 1) * δ0 := fun k ↦ by
    rw [hstep_agd k]
    have hδ_pos : 0 < γ ^ (k + 1) * δ0 := by positivity
    have hTk : ∀ i : Fin 3, innerSubGrad g A (lam k i) i (x0 k i) = 0 ∨
        Real.sqrt (l i / μ i) * Real.log
          (((3 : ℕ) : ℝ) * (l i + μ i) * ‖innerSubGrad g A (lam k i) i (x0 k i)‖ ^ 2 /
            ((γ ^ (k + 1) * δ0) ^ 2 * muMin μ ^ 3)) ≤ (T k i : ℝ) := fun i ↦ by
      simpa only [Nat.cast_ofNat] using hT k i
    exact inner_iteration_stacked hAssump A b (lam k) (x0 k) hδ_pos (T k) hTk
  obtain ⟨hθ_mem, hρ_lt, hC, hO⟩ := main_theorem hAssump hW hA_ne hfeas (by norm_num [β]) hβ_lt
    (δ := fun k ↦ γ ^ k * δ0) (γ := γ) hseq hlam0
    (by simpa only [pow_zero, one_mul] using herr0) herr
    ⟨by norm_num [γ], by norm_num [γ]⟩ (fun k ↦ by rw [pow_succ']; ring)
  exact ⟨x, x0, z, lam, T, hAssump, hW, Matrix.not_isSymm_lazyDirectedCycleFin3, hA_ne, hnot_top,
    hfeas, by norm_num [μ, l], by norm_num [μ, l], by norm_num [β], hβ_lt, by norm_num [δ0],
    ⟨by norm_num [γ], by norm_num [γ]⟩, hseq, hlam0, hx0, herr0, hstep_agd, hT, hθ_mem, hρ_lt, hC,
    hO⟩

end NonvacuityWitness

end Papers.arxiv_2309_06330

end
