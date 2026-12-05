module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04966.QuadraticDualityRemarks
public import Papers.arxiv_2307_04966.TractableFormulation
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Fixed-$\gamma$ SDP Convexity and LQG / RO-MF Limiting Regimes (`subsec::subopt`, `sub::special`)

Formalizes Sections IV-B (`subsec::subopt`, `main.tex:455–457`) and IV-C (`sub::special`,
`main.tex:464–471`) of `arXiv:2307.04966v1`:
- Joint convexity of the fixed-$\gamma$ feasible $(Y, X)$ SDP set and affine/convex objective
  (`convex_fixedGamma_tractableSdpFeasible`, `convexOn_fixedGamma_drRoMfEpigraphObj`).
- Zero-radius ($r = 0$) and right-continuous ($r \to 0^+$) reduction of DR-RO-MF to stochastic LQG
  control up to the constant expected benchmark cost $\mathrm{Tr}(T_{K_0}^T T_{K_0} M_0)$
  (`expected_regret_eq_closedLoopCost_sub_benchmark`,
  `drRoMfValue_zero_radius_eq_lqg_sub_benchmark`, `tendsto_drRoMfValue_nhdsWithin_zero`,
  `drRoMfValue_zero_radius_ne_lqg_counterexample`).
- Infinite-radius ($r \to \infty$) reduction of $r^{-2}$-normalized DR-RO-MF worst-case regret and
  optimal problem value to the RO-MF operator norm $\|\mathcal{C}_K\|_2$ and `roMfValue`
  (`roMfWorstCase_eq_l2_opNorm_regretMat`, `roMfValue_eq_sInf_l2_opNorm_regretMat`,
  `tendsto_drRoMfWorstCase_div_sq_atTop`, `tendsto_drRoMfValue_div_sq_atTop`).

## Main declarations

- `convex_fixedGamma_tractableSdpFeasible`, `convexOn_fixedGamma_drRoMfEpigraphObj`
- `expected_regret_eq_closedLoopCost_sub_benchmark`,
  `drRoMfValue_zero_radius_eq_lqg_sub_benchmark`, `tendsto_drRoMfValue_nhdsWithin_zero`,
  `drRoMfValue_zero_radius_ne_lqg_counterexample`
- `roMfWorstCase_eq_l2_opNorm_regretMat`, `roMfValue_eq_sInf_l2_opNorm_regretMat`,
  `tendsto_drRoMfWorstCase_div_sq_atTop`, `tendsto_drRoMfValue_div_sq_atTop`

## Source correspondence

- `main.tex:455–457` (`subsec::subopt`): `convex_fixedGamma_tractableSdpFeasible`,
  `convexOn_fixedGamma_drRoMfEpigraphObj`.
- `main.tex:466–469` (`sub::special`, $r \to 0$): `expected_regret_eq_closedLoopCost_sub_benchmark`,
  `drRoMfValue_zero_radius_eq_lqg_sub_benchmark`, `tendsto_drRoMfValue_nhdsWithin_zero`.
- `main.tex:470–471` (`sub::special`, $r \to \infty$): `roMfWorstCase_eq_l2_opNorm_regretMat`,
  `roMfValue_eq_sInf_l2_opNorm_regretMat`, `tendsto_drRoMfWorstCase_div_sq_atTop`,
  `tendsto_drRoMfValue_div_sq_atTop`.

## Formalization notes

- In `sub::special` (`main.tex:468`), at $r = 0$ the expected regret equals
  $\mathbb{E}_{P_0}[J(K, w, v)] - \mathbb{E}_{P_0}[\|T_{K_0}[w; v]\|^2]$, differing in objective
  value from the nominal LQG cost $\mathbb{E}_{P_0}[J(K, w, v)]$ by the controller-independent
  constant $-\mathrm{Tr}(T_{K_0}^T T_{K_0} M_0)$ (`drRoMfValue_zero_radius_ne_lqg_counterexample`).
-/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Fixed-$\gamma$ Jointly Convex SDP Structure (`subsec::subopt`, `main.tex:455–457`) -/

section FixedGammaConvexity

variable {N n m p : ℕ}

/-- **Fixed-$\gamma$ SDP convexity (`subsec::subopt`, `main.tex:455–457`)**: for any fixed
$\gamma > 0$, the feasible $(Y, X)$ set of `eq::finalpb` is jointly convex over $\mathbb{R}$,
reducing the fixed-$\gamma$ subproblem to a standard convex semidefinite program. -/
theorem convex_fixedGamma_tractableSdpFeasible
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Convex ℝ { yx : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ ×
        Matrix (JointIdx N n p) (JointIdx N n p) ℝ |
      IsCausalController yx.1 ∧
      yx.2.PosSemidef ∧
      (tractableSdpLmi F G L hγ yx.1 yx.2).PosSemidef ∧
      (nehariContractionLmi F G L hγ yx.1).PosDef } := by
  rintro ⟨Y₁, X₁⟩ ⟨hY₁, hX₁, hlmi₁, hcontr₁⟩ ⟨Y₂, X₂⟩ ⟨hY₂, hX₂, hlmi₂, hcontr₂⟩ a b ha hb hab
  have hY : IsCausalController (a • Y₁ + b • Y₂) :=
    (hY₁.smul a).add (hY₂.smul b)
  have hX : (a • X₁ + b • X₂).PosSemidef :=
    (hX₁.smul ha).add (hX₂.smul hb)
  have hlmi_comb : tractableSdpLmi F G L hγ (a • Y₁ + b • Y₂) (a • X₁ + b • X₂) =
      a • tractableSdpLmi F G L hγ Y₁ X₁ + b • tractableSdpLmi F G L hγ Y₂ X₂ := by
    let Z₁ := (nehariFactorM F G L hγ)⁻¹ * Y₁ + nehariH F G L hγ
    let Z₂ := (nehariFactorM F G L hγ)⁻¹ * Y₂ + nehariH F G L hγ
    have hZ_comb : (nehariFactorM F G L hγ)⁻¹ * (a • Y₁ + b • Y₂) + nehariH F G L hγ =
        a • Z₁ + b • Z₂ := by
      have habH : nehariH F G L hγ = a • nehariH F G L hγ + b • nehariH F G L hγ := by
        rw [← add_smul, hab, one_smul]
      dsimp only [Z₁, Z₂]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, smul_add, smul_add]
      nth_rw 1 [habH]
      abel
    have hL₁ : tractableSdpLmi F G L hγ Y₁ X₁ = drRoMfLmi5 (nehariP F G L) Z₁ γ X₁ := rfl
    have hL₂ : tractableSdpLmi F G L hγ Y₂ X₂ = drRoMfLmi5 (nehariP F G L) Z₂ γ X₂ := rfl
    rw [tractableSdpLmi_def, hZ_comb, hL₁, hL₂]
    ext ((i₁ | j₁) | k₁) ((i₂ | j₂) | k₂)
    · simp [drRoMfLmi5_def]
    · simp only [drRoMfLmi5_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.add_apply, Matrix.smul_apply]
      rw [← add_smul, hab, one_smul]
    · simp [drRoMfLmi5_def]
    · simp only [drRoMfLmi5_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.add_apply, Matrix.smul_apply]
      rw [← add_smul, hab, one_smul]
    · cases j₁ <;> cases j₂
      · simp only [drRoMfLmi5_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply]
        rw [← add_smul, hab, one_smul]
      · simp [drRoMfLmi5_def, Matrix.mul_add, Matrix.mul_smul]
        ring
      · simp [drRoMfLmi5_def, Matrix.add_mul, Matrix.smul_mul]
        ring
      · simp only [drRoMfLmi5_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
          Matrix.add_apply, Matrix.smul_apply]
        rw [← add_smul, hab, one_smul]
    · cases j₁ <;> simp [drRoMfLmi5_def]
    · simp [drRoMfLmi5_def]
    · cases j₂ <;> simp [drRoMfLmi5_def]
    · simp only [drRoMfLmi5_def, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply]
      rw [← add_smul, hab, one_smul]
  have hlmi : (tractableSdpLmi F G L hγ (a • Y₁ + b • Y₂) (a • X₁ + b • X₂)).PosSemidef := by
    rw [hlmi_comb]
    exact (hlmi₁.smul ha).add (hlmi₂.smul hb)
  have hcontr_comb : nehariContractionLmi F G L hγ (a • Y₁ + b • Y₂) =
      a • nehariContractionLmi F G L hγ Y₁ + b • nehariContractionLmi F G L hγ Y₂ := by
    have hdiff : a • Y₁ + b • Y₂ - nehariWMinus F G L hγ =
        a • (Y₁ - nehariWMinus F G L hγ) + b • (Y₂ - nehariWMinus F G L hγ) := by
      have habW : nehariWMinus F G L hγ =
          a • nehariWMinus F G L hγ + b • nehariWMinus F G L hγ := by
        rw [← add_smul, hab, one_smul]
      rw [smul_sub, smul_sub]
      nth_rw 1 [habW]
      abel
    ext (i₁ | j₁) (i₂ | j₂)
    · simp only [nehariContractionLmi_def, Matrix.fromBlocks_apply₁₁,
        Matrix.add_apply, Matrix.smul_apply]
      rw [← add_smul, hab, one_smul]
    · simp [nehariContractionLmi_def, hdiff]
    · simp [nehariContractionLmi_def, hdiff]
    · simp only [nehariContractionLmi_def, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply]
      rw [← add_smul, hab, one_smul]
  have hcontr : (nehariContractionLmi F G L hγ (a • Y₁ + b • Y₂)).PosDef := by
    let M₁ := nehariContractionLmi F G L hγ Y₁
    let M₂ := nehariContractionLmi F G L hγ Y₂
    have hm₁ : -M₁ ∈ {M : Matrix _ _ ℝ | (-M).PosDef} := by
      change (-(-M₁)).PosDef
      rwa [neg_neg]
    have hm₂ : -M₂ ∈ {M : Matrix _ _ ℝ | (-M).PosDef} := by
      change (-(-M₂)).PosDef
      rwa [neg_neg]
    have hconv := Matrix.convex_setOf_neg_posDef hm₁ hm₂ ha hb hab
    change (-(a • -M₁ + b • -M₂)).PosDef at hconv
    rw [smul_neg, smul_neg, neg_add_rev, neg_neg, neg_neg, add_comm] at hconv
    rw [hcontr_comb]
    exact hconv
  change IsCausalController (a • Y₁ + b • Y₂) ∧ (a • X₁ + b • X₂).PosSemidef ∧
    (tractableSdpLmi F G L hγ (a • Y₁ + b • Y₂) (a • X₁ + b • X₂)).PosSemidef ∧
    (nehariContractionLmi F G L hγ (a • Y₁ + b • Y₂)).PosDef
  exact ⟨hY, hX, hlmi, hcontr⟩

/-- **Fixed-$\gamma$ affine/convex objective (`subsec::subopt`)**: for any fixed $\gamma$, the
objective `(Y, X) ↦ drRoMfEpigraphObj N n p r γ X` is convex on the feasible `(Y, X)` set. -/
theorem convexOn_fixedGamma_drRoMfEpigraphObj
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) (r : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ { yx : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ ×
        Matrix (JointIdx N n p) (JointIdx N n p) ℝ |
      IsCausalController yx.1 ∧
      yx.2.PosSemidef ∧
      (tractableSdpLmi F G L hγ yx.1 yx.2).PosSemidef ∧
      (nehariContractionLmi F G L hγ yx.1).PosDef }
      (fun yx ↦ drRoMfEpigraphObj N n p r γ yx.2) := by
  refine ⟨convex_fixedGamma_tractableSdpFeasible F G L hγ, ?_⟩
  rintro ⟨Y₁, X₁⟩ _ ⟨Y₂, X₂⟩ _ a b _ _ hab
  change drRoMfEpigraphObj N n p r γ (a • X₁ + b • X₂) ≤
    a * drRoMfEpigraphObj N n p r γ X₁ + b * drRoMfEpigraphObj N n p r γ X₂
  rw [drRoMfEpigraphObj_def, drRoMfEpigraphObj_def, drRoMfEpigraphObj_def,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hab1 : γ * (r ^ 2 - (N * (n + p) : ℝ)) =
      (a + b) * (γ * (r ^ 2 - (N * (n + p) : ℝ))) := by rw [hab, one_mul]
  linarith

end FixedGammaConvexity

/-! ### Special Cases: LQG ($r \to 0$) and RO-MF ($r \to \infty$) (`sub::special`) -/

section SpecialCases

variable {N n m p : ℕ}

/-- At nominal distribution $P_0$ (`IsProbabilityMeasure P₀`, `HasFiniteMoment 2 P₀`), expected
regret equals expected LQG closed-loop cost minus the controller-independent expected benchmark cost
$\mathrm{Tr}(T_{K_0}^T T_{K_0} M_0)$. -/
theorem expected_regret_eq_closedLoopCost_sub_benchmark
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P₀ =
      ∫ z, closedLoopCost F G J L K (jointFst z) (jointSnd z) ∂P₀ -
        (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
          secondMomentMatrix P₀ id).trace := by
  have hint_c : Integrable (fun z : DistSpace N n p ↦
      closedLoopCost F G J L K (jointFst z) (jointSnd z)) P₀ := by
    have hq := integrable_quadForm_of_memLp hfin.memLp_id
      ((transferOp F G J L K)ᵀ * transferOp F G J L K)
    refine hq.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [closedLoopCost_eq_quadForm, jointVec_jointFst_jointSnd]
  have hint_b : Integrable (fun z : DistSpace N n p ↦
      ‖(benchmarkTransferOp F G L).toEuclideanLin z‖ ^ 2) P₀ := by
    have hq := integrable_quadForm_of_memLp hfin.memLp_id
      ((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L)
    refine hq.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Matrix.inner_toEuclideanLin_eq_dotProduct,
      Matrix.inner_transpose_mul_self_toEuclideanLin]
  have hpt : (fun z : DistSpace N n p ↦ regret F G J L K (jointFst z) (jointSnd z)) =
      fun z : DistSpace N n p ↦
        closedLoopCost F G J L K (jointFst z) (jointSnd z) -
          ‖(benchmarkTransferOp F G L).toEuclideanLin z‖ ^ 2 := by
    funext z
    rw [regret_def, jointVec_jointFst_jointSnd]
  have hint_b_eq : ∫ z : DistSpace N n p,
      ‖(benchmarkTransferOp F G L).toEuclideanLin z‖ ^ 2 ∂P₀ =
      (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
        secondMomentMatrix P₀ id).trace := by
    rw [← integral_quadForm_eq_trace_secondMoment hfin.memLp_id]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← Matrix.inner_toEuclideanLin_eq_dotProduct,
      Matrix.inner_transpose_mul_self_toEuclideanLin]
  rw [hpt, integral_sub hint_c hint_b, hint_b_eq]

/-- **Special Case $r = 0$: LQG recovery up to constant benchmark offset** (`sub::special`,
`main.tex:466–469`): at radius $r = 0$, the Wasserstein ball collapses to $\{P_0\}$ and
`drRoMfValue F G J L P₀ 0` equals $\inf_{K \in \mathcal{K}} \mathbb{E}_{P_0}[J(K, w, v)] -
\mathrm{Tr}(T_{K_0}^T T_{K_0} M_0)$. -/
theorem drRoMfValue_zero_radius_eq_lqg_sub_benchmark
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    drRoMfValue F G J L P₀ 0 =
      sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
        IsCausalController K ∧
        val = ∫ z, closedLoopCost F G J L K (jointFst z) (jointSnd z) ∂P₀ } -
      (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
        secondMomentMatrix P₀ id).trace := by
  set c₀ := (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
    secondMomentMatrix P₀ id).trace
  have hball : wassersteinBall P₀ 0 = {P₀} := by
    rw [wassersteinBall_def]
    exact ChanceConstrained.wassersteinAmbiguityBall_zero_eq_singleton 2 Set.univ P₀
      (by norm_num) (by simp)
  have hworst : ∀ K, drRoMfWorstCase F G J L P₀ 0 K =
      ∫ z, closedLoopCost F G J L K (jointFst z) (jointSnd z) ∂P₀ - c₀ := fun K ↦ by
    rw [drRoMfWorstCase_def, hball]
    have hset : { val : ℝ | ∃ P ∈ ({P₀} : Set (Measure (DistSpace N n p))),
        val = ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P } =
        {∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P₀} := by
      ext val
      simp
    rw [hset, csSup_singleton, expected_regret_eq_closedLoopCost_sub_benchmark F G J L K hfin]
  let S_lqg : Set ℝ := { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧
    val = ∫ z, closedLoopCost F G J L K (jointFst z) (jointSnd z) ∂P₀ }
  have hS_lqg_ne : S_lqg.Nonempty :=
    ⟨_, 0, Matrix.isBlockLowerTriangular_zero, rfl⟩
  have hS_lqg_bdd : BddBelow S_lqg := by
    refine ⟨0, ?_⟩
    rintro val ⟨K, _, rfl⟩
    refine integral_nonneg fun z ↦ ?_
    rw [closedLoopCost_def]
    exact sq_nonneg _
  rw [drRoMfValue_def]
  have hset_eq : { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ 0 K } =
      (fun x ↦ x - c₀) '' S_lqg := by
    ext val
    simp only [S_lqg, hworst, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact ⟨_, ⟨K, hK, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨K, hK, rfl⟩
  rw [hset_eq]
  change sInf ((fun x ↦ x - c₀) '' S_lqg) = sInf S_lqg - c₀
  have hb_img : BddBelow ((fun y ↦ y - c₀) '' S_lqg) := by
    refine ⟨-c₀, ?_⟩
    rintro y ⟨u, ⟨K', _, rfl⟩, rfl⟩
    have hu_nn : 0 ≤ ∫ z, closedLoopCost F G J L K' (jointFst z) (jointSnd z) ∂P₀ :=
      integral_nonneg fun z ↦ by rw [closedLoopCost_def]; exact sq_nonneg _
    linarith
  refine le_antisymm ?_ ?_
  · have hadd : sInf ((fun x ↦ x - c₀) '' S_lqg) + c₀ ≤ sInf S_lqg := by
      refine le_csInf hS_lqg_ne ?_
      rintro x hx
      have hle := csInf_le hb_img ⟨x, hx, rfl⟩
      linarith
    linarith
  · refine le_csInf (hS_lqg_ne.image _) ?_
    rintro y ⟨x, hx, rfl⟩
    have hle := csInf_le hS_lqg_bdd hx
    linarith

private lemma drRoMfWorstCase_bddAbove [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    BddAbove { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
      val = ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P } := by
  let γ₀ := max 0 (isHermitian_regretMat F G J L K).maxEigenvalue + 1
  have hγ₀_nn : 0 ≤ γ₀ := by positivity
  have hγ₀_gt : (isHermitian_regretMat F G J L K).maxEigenvalue < γ₀ := by
    have := le_max_right 0 (isHermitian_regretMat F G J L K).maxEigenvalue
    linarith
  have hD : (γ₀ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K).PosDef :=
    (posDef_gamma_smul_one_sub_iff (isHermitian_regretMat F G J L K)).mpr hγ₀_gt
  refine ⟨sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ₀, ?_⟩
  rintro val ⟨P, hP, rfl⟩
  have hpt : ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P =
      ∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [regret_eq_quadForm, jointVec_jointFst_jointSnd]
  rw [hpt]
  rw [wassersteinBall_def] at hP
  exact quadForm_integral_le_sdqoDualObj hr hfin hP
    (isHermitian_regretMat F G J L K) hγ₀_nn hD

/-- **Special Case $r \to 0^+$: right-continuity of the DR-RO-MF problem value at $r = 0$**
(`sub::special`, `main.tex:466–469`): as $r \to 0$ through nonnegative radii,
`drRoMfValue F G J L P₀ r` converges to `drRoMfValue F G J L P₀ 0`. -/
theorem tendsto_drRoMfValue_nhdsWithin_zero [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    Tendsto (drRoMfValue F G J L P₀) (𝓝[≥] 0) (𝓝 (drRoMfValue F G J L P₀ 0)) := by
  set M₀ := secondMomentMatrix P₀ id
  let S (r : ℝ) : Set ℝ := { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K }
  have hS_ne : ∀ r : ℝ, (S r).Nonempty := fun r ↦
    ⟨_, 0, Matrix.isBlockLowerTriangular_zero, rfl⟩
  have hS_bdd : ∀ {r : ℝ}, 0 ≤ r → BddBelow (S r) := fun {r} hr ↦ by
    refine ⟨-(((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) * M₀).trace, ?_⟩
    rintro val ⟨K, _, rfl⟩
    exact drRoMfWorstCase_ge_neg_benchmark F G J L hfin hr K
  have hmono_worst : ∀ K {r : ℝ}, 0 ≤ r →
      drRoMfWorstCase F G J L P₀ 0 K ≤ drRoMfWorstCase F G J L P₀ r K := fun K {r} hr ↦ by
    rw [drRoMfWorstCase_def, drRoMfWorstCase_def]
    have hne0 : { val : ℝ | ∃ P ∈ wassersteinBall P₀ 0,
        val = ∫ z, regret F G J L K (jointFst z) (jointSnd z) ∂P }.Nonempty := by
      refine ⟨_, P₀, ?_, rfl⟩
      rw [mem_wassersteinBall_iff]
      exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
    refine csSup_le hne0 ?_
    rintro val ⟨P, hP, rfl⟩
    have hPr : P ∈ wassersteinBall P₀ r := by
      rw [mem_wassersteinBall_iff] at hP ⊢
      exact ⟨hP.1, hP.2.trans (ENNReal.ofReal_le_ofReal hr)⟩
    exact le_csSup (drRoMfWorstCase_bddAbove F G J L hfin hr K) ⟨P, hPr, rfl⟩
  have hmono_val : ∀ {r : ℝ}, 0 ≤ r →
      drRoMfValue F G J L P₀ 0 ≤ drRoMfValue F G J L P₀ r := fun {r} hr ↦ by
    rw [drRoMfValue_def, drRoMfValue_def]
    refine le_csInf (hS_ne r) ?_
    rintro val ⟨K, hK, rfl⟩
    exact (csInf_le (hS_bdd le_rfl) ⟨K, hK, rfl⟩).trans (hmono_worst K hr)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨val₀, ⟨Kε, hKε_c, rfl⟩, hKε_lt⟩ :=
    exists_lt_of_csInf_lt (hS_ne 0) (show drRoMfValue F G J L P₀ 0 <
      drRoMfValue F G J L P₀ 0 + ε / 2 by linarith)
  have hzero := sdqo_duality_zero_radius hfin (isHermitian_regretMat F G J L Kε)
  dsimp only at hzero
  have hworst0_eq : drRoMfWorstCase F G J L P₀ 0 Kε = (regretMat F G J L Kε * M₀).trace := by
    rw [drRoMfWorstCase_eq_quadForm, wassersteinBall_def]
    exact hzero.1.csSup_eq
  have hdual_ne : { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
      (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L Kε).PosDef ∧
      v = sdqoDualObj (regretMat F G J L Kε) M₀ 0 γ }.Nonempty := by
    let γ₁ := max 0 (isHermitian_regretMat F G J L Kε).maxEigenvalue + 1
    refine ⟨_, γ₁, by positivity,
      (posDef_gamma_smul_one_sub_iff (isHermitian_regretMat F G J L Kε)).mpr
        (by linarith [le_max_right (0 : ℝ) (isHermitian_regretMat F G J L Kε).maxEigenvalue]),
      rfl⟩
  have hcsInf_eq : sInf { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
      (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L Kε).PosDef ∧
      v = sdqoDualObj (regretMat F G J L Kε) M₀ 0 γ } =
      drRoMfWorstCase F G J L P₀ 0 Kε := by
    rw [hworst0_eq]
    exact hzero.2.1.csInf_eq hdual_ne
  obtain ⟨v₀, ⟨γ₀, hγ₀_nn, hD₀, rfl⟩, hγ₀_lt⟩ :=
    exists_lt_of_csInf_lt hdual_ne (show sInf { v : ℝ | ∃ γ : ℝ, 0 ≤ γ ∧
      (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L Kε).PosDef ∧
      v = sdqoDualObj (regretMat F G J L Kε) M₀ 0 γ } <
      drRoMfWorstCase F G J L P₀ 0 Kε + ε / 4 by rw [hcsInf_eq]; linarith)
  let δ := Real.sqrt ((ε / 4) / (γ₀ + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith))
  have hnhds : { r : ℝ | r < δ ∧ 0 ≤ r } ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio δ, Iio_mem_nhds hδ_pos, fun r ⟨hr1, hr2⟩ ↦ ⟨hr1, hr2⟩⟩
  filter_upwards [hnhds] with r ⟨hr_lt, hr_nn⟩
  have hr_sq : r ^ 2 ≤ (ε / 4) / (γ₀ + 1) := by
    have hle : r ≤ δ := hr_lt.le
    calc r ^ 2 ≤ δ ^ 2 := sq_le_sq₀ hr_nn hδ_pos.le |>.mpr hle
      _ = (ε / 4) / (γ₀ + 1) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  have hγr_lt : γ₀ * r ^ 2 < ε / 4 := by
    have h1 : γ₀ * r ^ 2 ≤ γ₀ * ((ε / 4) / (γ₀ + 1)) := mul_le_mul_of_nonneg_left hr_sq hγ₀_nn
    have h2 : γ₀ * ((ε / 4) / (γ₀ + 1)) < (γ₀ + 1) * ((ε / 4) / (γ₀ + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (div_pos (by positivity) (by linarith))
    have h3 : (γ₀ + 1) * ((ε / 4) / (γ₀ + 1)) = ε / 4 :=
      mul_div_cancel₀ _ (by linarith)
    linarith
  have hworst_le : drRoMfWorstCase F G J L P₀ r Kε ≤
      sdqoDualObj (regretMat F G J L Kε) M₀ 0 γ₀ + γ₀ * r ^ 2 := by
    rw [drRoMfWorstCase_eq_quadForm]
    have hne_r : { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
        val = ∫ z, z.ofLp ⬝ᵥ regretMat F G J L Kε *ᵥ z.ofLp ∂P }.Nonempty := by
      refine ⟨_, P₀, ?_, rfl⟩
      rw [mem_wassersteinBall_iff]
      exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
    refine csSup_le hne_r ?_
    rintro val ⟨P, hP, rfl⟩
    rw [wassersteinBall_def] at hP
    have hub := quadForm_integral_le_sdqoDualObj hr_nn hfin hP
      (isHermitian_regretMat F G J L Kε) hγ₀_nn hD₀
    have hsplit : sdqoDualObj (regretMat F G J L Kε) M₀ r γ₀ =
        sdqoDualObj (regretMat F G J L Kε) M₀ 0 γ₀ + γ₀ * r ^ 2 := by
      rw [sdqoDualObj_def, sdqoDualObj_def]
      ring
    linarith
  have hval_le : drRoMfValue F G J L P₀ r ≤ drRoMfWorstCase F G J L P₀ r Kε := by
    rw [drRoMfValue_def]
    exact csInf_le (hS_bdd hr_nn) ⟨Kε, hKε_c, rfl⟩
  have hval_ge : drRoMfValue F G J L P₀ 0 ≤ drRoMfValue F G J L P₀ r := hmono_val hr_nn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hval_ge)]
  linarith

/-- **Source erratum counterexample (`main.tex:468`)**: on the scalar $N = 2, n = m = p = 1$
strictly causal LTI system $A = [1], B = [0], C = [0]$ with standard Gaussian nominal distribution
$P_0 = \mathcal{N}(0, I_4)$, the noncausal benchmark cost is strictly positive
($\mathrm{Tr}(T_{K_0}^T T_{K_0} M_0) = 1$), so `drRoMfValue F G J L P₀ 0 = 0` whereas the nominal
LQG value $\inf_{K \in \mathcal{K}} \mathbb{E}_{P_0}[J(K, w, v)] = 1 \neq 0$. -/
theorem drRoMfValue_zero_radius_ne_lqg_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let F := stateInputOp 2 A B
    let G := stateDisturbanceOp 2 A
    let J := measInputOp 2 A B C
    let L := measDisturbanceOp 2 A C
    let P₀ : Measure (DistSpace 2 1 1) := multivariateGaussian 0 1
    P₀ ≪ volume ∧
    IsProbabilityMeasure P₀ ∧
    TauCeti.HasFiniteMoment 2 P₀ ∧
    secondMomentMatrix P₀ id = 1 ∧
    drRoMfValue F G J L P₀ 0 ≠
      sInf { val : ℝ | ∃ K : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
        IsCausalController K ∧
        val = ∫ z, closedLoopCost F G J L K (jointFst z) (jointSnd z) ∂P₀ } := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 0
  let F := stateInputOp 2 A B
  let G := stateDisturbanceOp 2 A
  let J := measInputOp 2 A B C
  let L := measDisturbanceOp 2 A C
  let P₀ : Measure (DistSpace 2 1 1) := multivariateGaussian 0 1
  have hac : P₀ ≪ volume := by
    rw [show P₀ = volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 1) from
      TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    exact withDensity_absolutelyContinuous _ _
  have hmem : MemLp id 2 P₀ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hfin : TauCeti.HasFiniteMoment 2 P₀ :=
    (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable).mpr <|
      hmem.congr_eNorm (measurable_const.edist measurable_id).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
  have hmom : secondMomentMatrix P₀ id = 1 := by
    have hmean : ∫ z : DistSpace 2 1 1, id z ∂P₀ = 0 := by
      ext i
      rw [show (∫ z : DistSpace 2 1 1, id z ∂P₀) i =
          (EuclideanSpace.proj i) (∫ z : DistSpace 2 1 1, id z ∂P₀) from rfl,
        ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
          (hmem.integrable one_le_two)]
      simpa [P₀] using TauCeti.Probability.integral_eval_multivariateGaussian
        (0 : DistSpace 2 1 1) (1 : Matrix (JointIdx 2 1 1) (JointIdx 2 1 1) ℝ) i
    rw [secondMomentMatrix_eq_covMatrix_add_outer hmem, Measure.map_id, hmean,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosDef.one.posSemidef]
    ext i j; simp
  have hF0 : F = 0 := by
    ext ⟨t, i⟩ ⟨τ, j⟩; fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [F, B, stateInputOp_apply]
  have hL0 : L = 0 := by
    ext ⟨t, i⟩ ⟨τ, j⟩; fin_cases t <;> fin_cases τ <;> fin_cases i <;> fin_cases j <;>
      simp [L, C, measDisturbanceOp_apply]
  have hE0 : noncausalE0 F G L = 0 := by simp [noncausalE0_def, hF0]
  have hbench : benchmarkTransferOp F G L = Matrix.fromBlocks G 0 0 0 := by
    rw [benchmarkTransferOp_def, transferOpOfYoula_def, hE0, hF0, hL0]; simp
  have hG_entry : G ((1 : Fin 2), (0 : Fin 1)) ((0 : Fin 2), (0 : Fin 1)) = 1 := by
    simp [G, A, stateDisturbanceOp_apply]
  have htr_pos : 0 < (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
      secondMomentMatrix P₀ id).trace := by
    rw [hmom, Matrix.mul_one, hbench, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.trace, Fintype.sum_sum_type]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.diag_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Finset.sum_const_zero]
    have hdiag_nn : ∀ p : Fin 2 × Fin 1, 0 ≤ (Gᵀ * G) p p := fun p ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun p _ ↦ hdiag_nn p)
      (Finset.mem_univ ((0 : Fin 2), (0 : Fin 1))))
    rw [Matrix.mul_apply]
    refine lt_of_lt_of_le (show 0 < (G ((1 : Fin 2), (0 : Fin 1)) ((0 : Fin 2), (0 : Fin 1))) ^ 2 by
      rw [hG_entry]; norm_num) ?_
    simpa [sq, Matrix.transpose_apply] using Finset.single_le_sum
      (f := fun q : Fin 2 × Fin 1 ↦ G q ((0 : Fin 2), (0 : Fin 1)) * G q ((0 : Fin 2), (0 : Fin 1)))
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ ((1 : Fin 2), (0 : Fin 1)))
  refine ⟨hac, inferInstance, hfin, hmom, ?_⟩
  rw [drRoMfValue_zero_radius_eq_lqg_sub_benchmark F G J L hfin]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Adversarial Rayleigh-quotient regret supremum equals $\|\mathcal{C}_K\|_2 =
\lambda_{\max}(\mathcal{C}_K)$ (`eq::ROMF`, `sub::special`, `main.tex:167, 470`). -/
theorem roMfWorstCase_eq_l2_opNorm_regretMat [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    sSup { q : ℝ | ∃ (w : EuclideanSpace ℝ (Fin N × Fin n))
        (v : EuclideanSpace ℝ (Fin N × Fin p)),
        jointVec w v ≠ 0 ∧ q = regret F G J L K w v / (‖w‖ ^ 2 + ‖v‖ ^ 2) } =
      ‖regretMat F G J L K‖ := by
  have hH := isHermitian_regretMat F G J L K
  rw [l2_opNorm_regretMat_eq_maxEigenvalue]
  obtain ⟨i₀, hi₀⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
  let z₀ : DistSpace N n p := hH.eigenvectorBasis i₀
  have hz₀_norm : ‖z₀‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hz₀_ne : jointVec (jointFst z₀) (jointSnd z₀) ≠ 0 := by
    rw [jointVec_jointFst_jointSnd]
    intro h0
    rw [h0, norm_zero] at hz₀_norm
    norm_num at hz₀_norm
  have hz₀_quad : z₀.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z₀.ofLp = hH.maxEigenvalue := by
    rw [← Matrix.inner_toEuclideanLin_eq_dotProduct]
    have heig : (regretMat F G J L K).toEuclideanLin z₀ = hH.eigenvalues i₀ • z₀ := by
      ext j
      simpa [Matrix.toLpLin_apply, z₀] using congrFun (hH.mulVec_eigenvectorBasis i₀) j
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hz₀_norm, one_pow, mul_one, hi₀]
  have hz₀_denom : ‖jointFst z₀‖ ^ 2 + ‖jointSnd z₀‖ ^ 2 = 1 := by
    rw [← norm_sq_eq_jointFst_add_jointSnd, hz₀_norm, one_pow]
  have hisG : IsGreatest { q : ℝ | ∃ (w : EuclideanSpace ℝ (Fin N × Fin n))
      (v : EuclideanSpace ℝ (Fin N × Fin p)),
      jointVec w v ≠ 0 ∧ q = regret F G J L K w v / (‖w‖ ^ 2 + ‖v‖ ^ 2) }
      hH.maxEigenvalue := by
    refine ⟨⟨jointFst z₀, jointSnd z₀, hz₀_ne, ?_⟩, ?_⟩
    · rw [regret_eq_quadForm, jointVec_jointFst_jointSnd, hz₀_quad, hz₀_denom, div_one]
    · rintro q ⟨w, v, hwv_ne, rfl⟩
      have hden_eq : ‖w‖ ^ 2 + ‖v‖ ^ 2 = (jointVec w v).ofLp ⬝ᵥ (jointVec w v).ofLp := by
        rw [← norm_sq_jointVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [dotProduct, sq]
      have hden_pos : 0 < ‖w‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [← norm_sq_jointVec]
        exact sq_pos_of_pos (norm_pos_iff.mpr hwv_ne)
      rw [regret_eq_quadForm, div_le_iff₀ hden_pos, hden_eq]
      exact hH.dotProduct_le_maxEigenvalue_mul (jointVec w v).ofLp
  exact hisG.csSup_eq

open scoped Matrix.Norms.L2Operator in
/-- **RO-MF operator-norm characterization**:
`roMfValue F G J L = sInf { val | ∃ K causal, val = ‖regretMat F G J L K‖ }`. -/
theorem roMfValue_eq_sInf_l2_opNorm_regretMat [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    roMfValue F G J L = sInf { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧ val = ‖regretMat F G J L K‖ } := by
  rw [roMfValue_def]
  congr 1
  ext val
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  rw [roMfWorstCase_eq_l2_opNorm_regretMat]

open scoped Matrix.Norms.L2Operator in
/-- **Special Case $r \to \infty$ (fixed controller): asymptotic convergence of normalized
DR-RO-MF worst-case regret to the adversarial RO-MF operator norm $\|\mathcal{C}_K\|_2$**
(`sub::special`, `main.tex:470`): for every controller $K$,
`drRoMfWorstCase F G J L P₀ r K / r ^ 2 → ‖regretMat F G J L K‖` as `r → ∞`. -/
theorem tendsto_drRoMfWorstCase_div_sq_atTop [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    Tendsto (fun r : ℝ ↦ drRoMfWorstCase F G J L P₀ r K / r ^ 2)
      atTop (𝓝 ‖regretMat F G J L K‖) := by
  rw [l2_opNorm_regretMat_eq_maxEigenvalue]
  by_cases hpos : 0 < (isHermitian_regretMat F G J L K).maxEigenvalue
  · have hlim := tendsto_sdqoWorstCase_div_sq_atTop hac hfin
      (isHermitian_regretMat F G J L K) hpos
    refine hlim.congr fun r ↦ ?_
    rw [drRoMfWorstCase_eq_quadForm, wassersteinBall_def]
  · have hmax0 : (isHermitian_regretMat F G J L K).maxEigenvalue = 0 :=
      le_antisymm (not_lt.mp hpos) (maxEigenvalue_regretMat_nonneg F G J L K)
    have hZ0 : nehariZ F G L (youlaE J K) = 0 := by
      by_contra hne
      exact hpos ((maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero F G J L K).mpr hne)
    have hC0 : regretMat F G J L K = 0 := regretMat_eq_zero_of_nehariZ_eq_zero F G J L K hZ0
    rw [hmax0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _
    have hworst0 : drRoMfWorstCase F G J L P₀ r K = 0 := by
      rw [drRoMfWorstCase_eq_quadForm, hC0]
      have hset0 : { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
          val = ∫ z : DistSpace N n p, z.ofLp ⬝ᵥ (0 : Matrix _ _ ℝ) *ᵥ z.ofLp ∂P } = {0} := by
        ext val
        simp only [Matrix.zero_mulVec, dotProduct_zero, integral_zero, Set.mem_ofPred_eq,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl
          refine ⟨P₀, ?_, rfl⟩
          rw [mem_wassersteinBall_iff]
          exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
      rw [hset0, csSup_singleton]
    simp [hworst0]

open scoped Matrix.Norms.L2Operator in
private lemma drRoMfWorstCase_ge_opNorm_mul_sq_sub_benchmark [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 < r) :
    ‖regretMat F G J L K‖ * r ^ 2 -
        (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
          secondMomentMatrix P₀ id).trace ≤
      drRoMfWorstCase F G J L P₀ r K := by
  set M₀ := secondMomentMatrix P₀ id
  set B₀ := (benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L
  have hH := isHermitian_regretMat F G J L K
  rw [l2_opNorm_regretMat_eq_maxEigenvalue]
  by_cases hpos : 0 < hH.maxEigenvalue
  · have hmain := sdqo_duality_of_maxEigenvalue_pos hac hfin hH hpos hr
    dsimp only at hmain
    set γStar := sdqoOptimalGamma hH hpos (secondMomentMatrix_posDef_of_ac_volume hac hfin) hr
    have hworst_eq : drRoMfWorstCase F G J L P₀ r K =
        sdqoDualObj (regretMat F G J L K) M₀ r γStar := by
      rw [drRoMfWorstCase_eq_quadForm, wassersteinBall_def]
      exact hmain.2.2.2.2.2.1.csSup_eq
    have hγ_gt : hH.maxEigenvalue < γStar := (posDef_gamma_smul_one_sub_iff hH).mp hmain.2.1
    have hne : ∀ i : JointIdx N n p, γStar - hH.eigenvalues i ≠ 0 := fun i ↦ by
      linarith [hH.eigenvalues_le_maxEigenvalue i]
    have hspec := sdqoDualObj_spectral (M₀ := M₀) hH hmain.2.1.isUnit hne r
    have hM₀_psd := posSemidef_secondMomentMatrix hfin.memLp_id
    have hsum_nn : 0 ≤ ∑ i : JointIdx N n p,
        ⟪hH.eigenvectorBasis i, M₀.toEuclideanLin (hH.eigenvectorBasis i)⟫_ℝ *
          hH.eigenvalues i ^ 2 / (γStar - hH.eigenvalues i) := by
      refine Finset.sum_nonneg fun i _ ↦ div_nonneg (mul_nonneg ?_ (sq_nonneg _)) ?_
      · rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
        exact hM₀_psd.dotProduct_mulVec_nonneg _
      · linarith [hH.eigenvalues_le_maxEigenvalue i]
    have htr_ge : -(B₀ * M₀).trace ≤ (regretMat F G J L K * M₀).trace := by
      have h1 : (regretMat F G J L K * M₀).trace =
          (((transferOp F G J L K)ᵀ * transferOp F G J L K) * M₀).trace - (B₀ * M₀).trace := by
        rw [regretMat_def, Matrix.sub_mul, Matrix.trace_sub]
      have h2 : 0 ≤ (((transferOp F G J L K)ᵀ * transferOp F G J L K) * M₀).trace := by
        rw [← integral_quadForm_eq_trace_secondMoment hfin.memLp_id]
        refine integral_nonneg fun z ↦ ?_
        rw [← Matrix.inner_toEuclideanLin_eq_dotProduct,
          Matrix.inner_transpose_mul_self_toEuclideanLin]
        exact sq_nonneg _
      linarith
    have hmul_le : hH.maxEigenvalue * r ^ 2 ≤ γStar * r ^ 2 :=
      mul_le_mul_of_nonneg_right hγ_gt.le (sq_nonneg r)
    rw [hworst_eq, hspec]
    linarith
  · have hmax0 : hH.maxEigenvalue = 0 :=
      le_antisymm (not_lt.mp hpos) (maxEigenvalue_regretMat_nonneg F G J L K)
    rw [hmax0, zero_mul, zero_sub]
    exact drRoMfWorstCase_ge_neg_benchmark F G J L hfin hr.le K

open scoped Matrix.Norms.L2Operator in
/-- **Special Case $r \to \infty$ (optimal problem value): asymptotic reduction of DR-RO-MF to
RO-MF** (`sub::special`, `main.tex:470–471`): as $r \to \infty$, the $r^{-2}$-normalized optimal
DR-RO-MF value `drRoMfValue F G J L P₀ r / r ^ 2` converges to the optimal RO-MF value
`roMfValue F G J L`. -/
theorem tendsto_drRoMfValue_div_sq_atTop [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) :
    Tendsto (fun r : ℝ ↦ drRoMfValue F G J L P₀ r / r ^ 2)
      atTop (𝓝 (roMfValue F G J L)) := by
  set c₀ := (((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
    secondMomentMatrix P₀ id).trace
  let S_romf : Set ℝ := { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧ val = ‖regretMat F G J L K‖ }
  have hromf_ne : S_romf.Nonempty := ⟨_, 0, Matrix.isBlockLowerTriangular_zero, rfl⟩
  have hromf_bdd : BddBelow S_romf := by
    refine ⟨0, ?_⟩
    rintro val ⟨K, _, rfl⟩
    exact norm_nonneg _
  have hromf_eq : roMfValue F G J L = sInf S_romf :=
    roMfValue_eq_sInf_l2_opNorm_regretMat F G J L
  have hval_ge : ∀ {r : ℝ}, 0 < r →
      roMfValue F G J L - c₀ / r ^ 2 ≤ drRoMfValue F G J L P₀ r / r ^ 2 := fun {r} hr ↦ by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    rw [le_div_iff₀ hr2_pos, sub_mul, div_mul_cancel₀ _ hr2_pos.ne', drRoMfValue_def]
    refine le_csInf ⟨_, 0, Matrix.isBlockLowerTriangular_zero, rfl⟩ ?_
    rintro val ⟨K, hK, rfl⟩
    have hK_ge : roMfValue F G J L ≤ ‖regretMat F G J L K‖ := by
      rw [hromf_eq]
      exact csInf_le hromf_bdd ⟨K, hK, rfl⟩
    have hmul : roMfValue F G J L * r ^ 2 ≤ ‖regretMat F G J L K‖ * r ^ 2 :=
      mul_le_mul_of_nonneg_right hK_ge hr2_pos.le
    linarith [drRoMfWorstCase_ge_opNorm_mul_sq_sub_benchmark F G J L K hac hfin hr]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcsInf_lt : sInf S_romf < roMfValue F G J L + ε / 2 := by
    rw [← hromf_eq]
    linarith
  obtain ⟨v₀, ⟨Kε, hKε_c, rfl⟩, hKε_lt⟩ := exists_lt_of_csInf_lt hromf_ne hcsInf_lt
  have hKε_lim := tendsto_drRoMfWorstCase_div_sq_atTop F G J L Kε hac hfin
  have hKε_ev : ∀ᶠ r : ℝ in atTop,
      drRoMfWorstCase F G J L P₀ r Kε / r ^ 2 < ‖regretMat F G J L Kε‖ + ε / 2 :=
    (Metric.tendsto_nhds.mp hKε_lim (ε / 2) (by positivity)).mono fun r hr ↦ by
      rw [Real.dist_eq] at hr
      linarith [(abs_lt.mp hr).2]
  have hc₀_lim : Tendsto (fun r : ℝ ↦ c₀ / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hc₀_ev : ∀ᶠ r : ℝ in atTop, |c₀ / r ^ 2| < ε :=
    (Metric.tendsto_nhds.mp hc₀_lim ε hε).mono fun r hr ↦ by
      rwa [Real.dist_eq, sub_zero] at hr
  filter_upwards [eventually_gt_atTop (0 : ℝ), hKε_ev, hc₀_ev] with r hr hup hlow
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hprimal_bdd : BddBelow { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K } := by
    refine ⟨-c₀, ?_⟩
    rintro val ⟨K, _, rfl⟩
    exact drRoMfWorstCase_ge_neg_benchmark F G J L hfin hr.le K
  have hval_le_Kε : drRoMfValue F G J L P₀ r / r ^ 2 ≤
      drRoMfWorstCase F G J L P₀ r Kε / r ^ 2 := by
    rw [div_le_div_iff_of_pos_right hr2_pos, drRoMfValue_def]
    exact csInf_le hprimal_bdd ⟨Kε, hKε_c, rfl⟩
  have hge := hval_ge hr
  have hc₀_lt : c₀ / r ^ 2 < ε := (le_abs_self _).trans_lt hlow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SpecialCases

end

end Papers.arxiv_2307_04966
