module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v1), https://arxiv.org/abs/2303.05607v1, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.SensitivityTheorems
public import Papers.arxiv_2303_05607.PredictorCorrector
public import Papers.arxiv_2303_05607.PredictorCorrectorBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Higher-Order Sensitivity, Quadratic Predictor Error, and Algorithm 1 Convergence Basin

Sharp $C^3 \Rightarrow C^2$ implicit sensitivity theory and end-to-end predictor–corrector
convergence guarantees for Sections II.A and II.C of `arXiv:2303.05607v1`:

1. **Sharp $C^3 \Rightarrow C^2$ local KKT branch (`exists_local_kkt_branch_contDiff2`)**:
   Under joint $C^3$ regularity (`ParametricNLP.HasC3Regularity`) together with KKT optimality,
   LICQ, SSOSC, and strict complementarity at `(w₀, lam₀, mu₀, p₀)`, Fiacco's local primal-dual
   branch `sStar` is $C^2$ (`ContDiffOn ℝ 2 sStar U`) on an open neighborhood `U` of `p₀`,
   preserving exact sensitivity derivative, local uniqueness, constant active set, KKT optimality,
   LICQ, strict complementarity, SSOSC, strict/isolated local optimality, and local Lipschitz
   stability.
2. **Quadratic linear-predictor remainder (`exists_quadratic_predictor_error_of_contDiff3`)**:
   The $C^2$ regularity of `sStar` yields a local Lipschitz bound on `fderiv ℝ sStar` over a
   compact ball `closedBall p₀ r`, establishing the sharp $O(\|\Delta p\|^2)$ Taylor remainder
   `‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤ (L_d / 2) * ‖Δp‖ ^ 2`
   (see `Papers/arxiv_2303_05607/README.md`, `## Formalization Notes`, for the $C^2$ vs. $C^3$
   regularity discussion) and its control-action counterpart
   `exists_quadratic_action_predictor_error_of_contDiff3`.
3. **End-to-end Algorithm 1 convergence basin (`exists_predictorCorrector_basin_of_contDiff3`)**:
   Under joint $C^3$ regularity, the KKT Jacobian is uniformly nonsingular with uniformly bounded
   inverse and uniformly Lipschitz state dependence on a compact neighborhood of `(p₀, s₀)`.
   Consequently, for all sufficiently small perturbations `Δp`, the linear predictor lands inside
   the quadratic Newton–SQP convergence basin of `sStar (p₀ + Δp)`, so Algorithm 1's corrector
   iterates `augmentSampleState` converge to `sStar (p₀ + Δp)` and enter every tolerance sublevel
   set `localKKTSublevelSet` in finitely many iterations.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v1`, lines 193–246 and 312–459):
`\label{thm:DataAugment}`, `\eqref{Eq:Taylor}`, and `\label{Eq:Errorbound}`. All proofs depend
only on standard Lean axioms. See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`)
for formalization notes on $C^2$ vs. $C^3$ regularity.
-/

public section

open Filter Matrix Metric Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Calculus and Uniform KKT Jacobian Regularity Helpers -/

section HigherOrderHelpers
variable {n_w n_p n_c n_g : ℕ}

private noncomputable def stateWCLM_ho (A : Finset (Fin n_g)) :
    ActiveState n_w n_c A →L[ℝ] EuclideanSpace ℝ (Fin n_w) :=
  LinearMap.toContinuousLinearMap
    { toFun := stateW, map_add' := stateW_add, map_smul' := stateW_smul }

private noncomputable def toEuclideanLinCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ := ContinuousLinearMap.ext fun v ↦ by
    change (M₁ + M₂).toEuclideanLin v = M₁.toEuclideanLin v + M₂.toEuclideanLin v
    rw [map_add, LinearMap.add_apply]
  map_smul' c M := ContinuousLinearMap.ext fun v ↦ by
    change (c • M).toEuclideanLin v = c • M.toEuclideanLin v
    rw [map_smul, LinearMap.smul_apply]

private lemma continuous_toEuclideanLinCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  LinearMap.continuous_of_finiteDimensional (toEuclideanLinCLM ι)

private lemma matrix_entry_eq_toEuclideanLin_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) :
    M i j = (M.toEuclideanLin.toContinuousLinearMap (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
  change M i j = (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i
  have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsingle, Matrix.mulVec_single]
  simp

private noncomputable def matrixToCLMEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hunit : IsUnit M) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  let hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hunit
  { toLinearEquiv :=
      { toFun := M.toEuclideanLin
        invFun := M⁻¹.toEuclideanLin
        left_inv := fun v ↦ PiLp.ext fun k ↦ by
          change (M⁻¹ *ᵥ (M *ᵥ v.ofLp)) k = v.ofLp k
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
        right_inv := fun v ↦ PiLp.ext fun k ↦ by
          change (M *ᵥ (M⁻¹ *ᵥ v.ofLp)) k = v.ofLp k
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
        map_add' := map_add _
        map_smul' := map_smul _ }
    continuous_toFun := M.toEuclideanLin.toContinuousLinearMap.continuous
    continuous_invFun := M⁻¹.toEuclideanLin.toContinuousLinearMap.continuous }

/-- On any compact closed ball inside an open set where `f` is $C^2$, its Fréchet derivative
`fderiv ℝ f` is globally Lipschitz on the closed ball. -/
private lemma lipschitzOnWith_fderiv_of_contDiffOn_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} {x₀ : E} {r : ℝ}
    (hU : IsOpen U) (hsub : closedBall x₀ r ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ f) (closedBall x₀ r) := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  have hf2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U :=
    hf1.fderiv_of_isOpen hU (by norm_num)
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (closedBall x₀ r) :=
    hf2.continuousOn.mono hsub
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont
  let L : NNReal := Real.toNNReal (max C 0)
  refine ⟨L, (convex_closedBall x₀ r).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) ?_ ?_⟩
  · intro x hx
    exact (hf1.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt one_ne_zero
  · intro x hx
    change (‖fderiv ℝ (fderiv ℝ f) x‖ : ℝ) ≤ (L : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right C 0)]
    exact (hC x hx).trans (le_max_left C 0)

private lemma opNorm_inr_le_one {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    ‖ContinuousLinearMap.inr ℝ E₁ E₂‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simp [Prod.norm_def]

/-- Under joint $C^3$ regularity at `(w₀, p₀)`, there exists an open neighborhood of `(w₀, p₀)` on
which `HasC3Regularity` (and hence `HasC2Regularity`) holds everywhere. -/
private lemma exists_isOpen_hasC3Regularity (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p)),
      IsOpen W ∧ (w₀, p₀) ∈ W ∧ ∀ z ∈ W, P.HasC3Regularity z.1 z.2 := by
  have hev : ∀ᶠ z in 𝓝 (w₀, p₀), P.HasC3Regularity z.1 z.2 := by
    have ho : ∀ᶠ z in 𝓝 (w₀, p₀), ContDiffAt ℝ 3 (Function.uncurry P.obj) z :=
      hC3.1.eventually (by norm_num)
    have he : ∀ᶠ z in 𝓝 (w₀, p₀), ∀ i, ContDiffAt ℝ 3 (Function.uncurry (P.eqCon i)) z :=
      Filter.eventually_all.2 fun i ↦ (hC3.2.1 i).eventually (by norm_num)
    have hi : ∀ᶠ z in 𝓝 (w₀, p₀), ∀ j, ContDiffAt ℝ 3 (Function.uncurry (P.ineqCon j)) z :=
      Filter.eventually_all.2 fun j ↦ (hC3.2.2 j).eventually (by norm_num)
    filter_upwards [ho, he, hi] with z hzo hze hzi
    exact ⟨hzo, hze, hzi⟩
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := _root_.eventually_nhds_iff.1 hev
  exact ⟨W, hW_open, hW_mem, hW_sub⟩

/-- Uniform Newton–KKT basin data on a compact product ball around `(p₀, s₀)` under joint $C^3$
regularity, KKT optimality, LICQ, and SSOSC. -/
private lemma exists_closedBall_compactKKTMap_basin_data (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    let s₀ := ofPrimalDual A w₀ lam₀ mu₀
    ∃ (r₁ M_bnd : ℝ) (L_F : NNReal),
      0 < r₁ ∧ 0 ≤ M_bnd ∧
      ∀ p ∈ closedBall p₀ r₁,
        (∀ y ∈ closedBall s₀ r₁, P.HasC2Regularity (stateW y) p) ∧
        (∀ y ∈ closedBall s₀ r₁,
          IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p)) ∧
        (∀ y ∈ closedBall s₀ r₁,
          ‖(kktMatrix P A (stateW y) (stateLam y) (stateMu y)
            p)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ M_bnd) ∧
        (∀ y ∈ closedBall s₀ r₁, HasFDerivAt (fun x ↦ compactKKTMap P A x p)
          (kktMatrix P A (stateW y) (stateLam y) (stateMu y)
            p).toEuclideanLin.toContinuousLinearMap y) ∧
        LipschitzOnWith L_F
          (fun y ↦ (kktMatrix P A (stateW y) (stateLam y) (stateMu y)
            p).toEuclideanLin.toContinuousLinearMap)
          (closedBall s₀ r₁) := by
  intro A s₀
  let F : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A → ActiveState n_w n_c A :=
    fun z ↦ compactKKTMap P A z.2 z.1
  let M_map : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →
      Matrix (ActiveIndex n_w n_c A) (ActiveIndex n_w n_c A) ℝ :=
    fun z ↦ kktMatrix P A (stateW z.2) (stateLam z.2) (stateMu z.2) z.1
  let J_map : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →
      (ActiveState n_w n_c A →L[ℝ] ActiveState n_w n_c A) :=
    fun z ↦ (M_map z).toEuclideanLin.toContinuousLinearMap
  obtain ⟨W, hW_open, hW_mem, hW_C3⟩ := exists_isOpen_hasC3Regularity P hC3
  let wpMap : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A →
      EuclideanSpace ℝ (Fin n_w) × EuclideanSpace ℝ (Fin n_p) := fun z ↦ (stateW z.2, z.1)
  let S' : Set (EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A) := wpMap ⁻¹' W
  have hS'_open : IsOpen S' :=
    hW_open.preimage (((stateWCLM_ho A).continuous.comp continuous_snd).prodMk continuous_fst)
  have hS'_mem : (p₀, s₀) ∈ S' := by simpa [S', wpMap, s₀] using hW_mem
  have hF_cdOn : ContDiffOn ℝ 2 F S' := fun z hz ↦ by
    have hcd := contDiffAt_compactKKTMap_two P A (stateLam z.2) (stateMu z.2) (hW_C3 _ hz)
    rw [ofPrimalDual_toPrimalDual] at hcd
    exact hcd.contDiffWithinAt
  have hJ_eq : ∀ z ∈ S', J_map z = fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ _ _ := by
    intro ⟨p, s⟩ hz
    have hC2z : P.HasC2Regularity (stateW s) p := (hW_C3 _ hz).hasC2Regularity
    have hF_diff : DifferentiableAt ℝ F (p, s) :=
      (hF_cdOn.contDiffAt (hS'_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hinr : HasFDerivAt (fun x : ActiveState n_w n_c A ↦ (p, x))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_p)) (ActiveState n_w n_c A)) s :=
      (hasFDerivAt_const p s).prodMk (hasFDerivAt_id s)
    have hcomp : HasFDerivAt (fun x ↦ F (p, x))
        (fderiv ℝ F (p, s) ∘L ContinuousLinearMap.inr ℝ _ _) s :=
      hF_diff.hasFDerivAt.comp s hinr
    have hstate := hasFDerivAt_compactKKTMap_state P A s p hC2z
    exact hstate.unique hcomp
  have hfderiv_cont : ContinuousOn (fderiv ℝ F) S' :=
    (hF_cdOn.fderiv_of_isOpen hS'_open (m := 1) (by norm_num)).continuousOn
  have hJ_cont : ContinuousOn J_map S' := by
    have hcomp_cont : ContinuousOn (fun z ↦ fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ _ _) S' :=
      (((ContinuousLinearMap.compL ℝ (ActiveState n_w n_c A)
        (EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A)
        (ActiveState n_w n_c A)).flip (ContinuousLinearMap.inr ℝ _ _)).continuous.continuousOn).comp
        hfderiv_cont (mapsTo_univ _ _)
    exact hcomp_cont.congr fun z hz ↦ hJ_eq z hz
  have hM_cont : ContinuousOn M_map S' := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    have heval : ContinuousOn
        (fun z ↦ (J_map z (EuclideanSpace.single j (1 : ℝ))).ofLp i) S' :=
      ((PiLp.continuous_apply 2 (fun _ : ActiveIndex n_w n_c A ↦ ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (ActiveState n_w n_c A)
          (EuclideanSpace.single j (1 : ℝ))).continuous).continuousOn.comp
        hJ_cont (mapsTo_univ _ _)
    exact heval.congr fun z _ ↦ matrix_entry_eq_toEuclideanLin_single (M_map z) i j
  have hdet_cont : ContinuousOn (fun z ↦ (M_map z).det) S' :=
    (continuous_id.matrix_det).continuousOn.comp hM_cont (mapsTo_univ _ _)
  have hmu0_inact : ∀ j ∉ A, mu₀ j = 0 := fun j hj ↦
    hkkt₀.lam_eq_zero_of_ineqCon_ne_zero (by simpa [A, P.mem_activeFinset_iff] using hj)
  have hmu_eq : stateMu s₀ = mu₀ := by
    ext j
    by_cases hj : j ∈ A
    · exact stateMu_ofPrimalDual_mem A w₀ lam₀ mu₀ hj
    · rw [stateMu_ofPrimalDual_notMem A w₀ lam₀ mu₀ hj, hmu0_inact j hj]
  have hM0_unit : IsUnit (M_map (p₀, s₀)) := by
    have hC2₀ := hC3.hasC2Regularity
    have h0 : M_map (p₀, s₀) = kktMatrix P A w₀ lam₀ mu₀ p₀ := by
      simp [M_map, s₀, hmu_eq]
    rw [h0]
    exact kktMatrix_isUnit_of_hasLICQ_hasSSOSC P hC2₀.contDiffAt_obj_x hC2₀.contDiffAt_eqCon_x
      hC2₀.contDiffAt_ineqCon_x hmu0_inact hlicq₀ hssosc₀
  have hdet0 : (M_map (p₀, s₀)).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hM0_unit).ne_zero
  have hev_det : ∀ᶠ z in 𝓝 (p₀, s₀), (M_map z).det ≠ 0 :=
    (hdet_cont.continuousAt (hS'_open.mem_nhds hS'_mem)).eventually_ne hdet0
  obtain ⟨S_det, hSdet_sub, hSdet_open, hSdet_mem⟩ := _root_.eventually_nhds_iff.1 hev_det
  let S'' := S' ∩ S_det
  have hS''_open : IsOpen S'' := hS'_open.inter hSdet_open
  have hS''_mem : (p₀, s₀) ∈ S'' := ⟨hS'_mem, hSdet_mem⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hS''_open (p₀, s₀) hS''_mem
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hball_sub : closedBall (p₀, s₀) r₁ ⊆ S'' :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨L_F, hLF_lip⟩ := lipschitzOnWith_fderiv_of_contDiffOn_two hS'_open
    (hball_sub.trans Set.inter_subset_left) hF_cdOn
  have hinv_cont : ContinuousOn (fun z ↦ (M_map z)⁻¹) S'' := by
    have hdet_inv : ContinuousOn (fun z ↦ ((M_map z).det)⁻¹) S'' :=
      (hdet_cont.mono Set.inter_subset_left).inv₀ fun z hz ↦ hSdet_sub z hz.2
    have hadj : ContinuousOn (fun z ↦ (M_map z).adjugate) S'' :=
      (continuous_id.matrix_adjugate).continuousOn.comp
        (hM_cont.mono Set.inter_subset_left) (mapsTo_univ _ _)
    refine (hdet_inv.smul hadj).congr fun z _ ↦ ?_
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hinvCLM_cont : ContinuousOn
      (fun z ↦ (M_map z)⁻¹.toEuclideanLin.toContinuousLinearMap) (closedBall (p₀, s₀) r₁) :=
    ((continuous_toEuclideanLinCLM (ActiveIndex n_w n_c A)).continuousOn.comp
      hinv_cont (mapsTo_univ _ _)).mono hball_sub
  obtain ⟨M_raw, hM_raw⟩ :=
    (isCompact_closedBall (p₀, s₀) r₁).exists_bound_of_continuousOn hinvCLM_cont
  let M_bnd : ℝ := max M_raw 0
  refine ⟨r₁, M_bnd, L_F, hr₁_pos, le_max_right M_raw 0, fun p hp ↦ ?_⟩
  have hprod_mem : ∀ {y}, y ∈ closedBall s₀ r₁ → (p, y) ∈ closedBall (p₀, s₀) r₁ := fun hy ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_closedBall.1 hp) (Metric.mem_closedBall.1 hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hW_C3 _ (hball_sub (hprod_mem hy)).1).hasC2Regularity
  · intro y hy
    exact (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hSdet_sub _ (hball_sub (hprod_mem hy)).2))
  · intro y hy
    exact (hM_raw (p, y) (hprod_mem hy)).trans (le_max_left M_raw 0)
  · intro y hy
    exact hasFDerivAt_compactKKTMap_state P A y p
      (hW_C3 _ (hball_sub (hprod_mem hy)).1).hasC2Regularity
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro y₁ hy₁ y₂ hy₂
    have hz₁ : (p, y₁) ∈ closedBall (p₀, s₀) r₁ := hprod_mem hy₁
    have hz₂ : (p, y₂) ∈ closedBall (p₀, s₀) r₁ := hprod_mem hy₂
    change ‖J_map (p, y₁) - J_map (p, y₂)‖ ≤ (L_F : ℝ) * ‖y₁ - y₂‖
    rw [hJ_eq _ (hball_sub hz₁).1, hJ_eq _ (hball_sub hz₂).1, ← ContinuousLinearMap.sub_comp]
    have hcomp_le : ‖(fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)) ∘L ContinuousLinearMap.inr ℝ _ _‖ ≤
        ‖fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)‖ := by
      calc ‖(fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)) ∘L ContinuousLinearMap.inr ℝ _ _‖
          ≤ ‖fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)‖ *
              ‖ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n_p)) (ActiveState n_w n_c A)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)‖ * 1 :=
            mul_le_mul_of_nonneg_left opNorm_inr_le_one (norm_nonneg _)
        _ = ‖fderiv ℝ F (p, y₁) - fderiv ℝ F (p, y₂)‖ := mul_one _
    have hlip_le := (lipschitzOnWith_iff_norm_sub_le.1 hLF_lip) hz₁ hz₂
    have hnorm_prod : ‖(p, y₁) - (p, y₂)‖ = ‖y₁ - y₂‖ := by
      rw [Prod.norm_def]
      simp [norm_nonneg]
    rw [hnorm_prod] at hlip_le
    exact hcomp_le.trans hlip_le

end HigherOrderHelpers

/-! ### 2. Sharp $C^3 \Rightarrow C^2$ Local KKT Solution Branch -/

section HigherOrderKKTBranch
variable {n_w n_p n_c n_g : ℕ}

/-- **Sharp $C^3 \Rightarrow C^2$ Local KKT Solution Branch**: under joint $C^3$ regularity
(`ParametricNLP.HasC3Regularity`) together with KKT optimality, LICQ, SSOSC, and strict
complementarity at `(w₀, lam₀, mu₀, p₀)`, Fiacco's local primal-dual KKT branch `sStar` is $C^2$
(`ContDiffOn ℝ 2 sStar U`) on an open neighborhood `U` of `p₀`, preserving exact strict Fréchet
derivative `sensitivityMatrix`, local uniqueness in `V`, constant active set `A`, persistence of
KKT optimality, LICQ, strict complementarity, and SSOSC, strict and isolated local optimality, and
local Lipschitz stability. -/
theorem exists_local_kkt_branch_contDiff2 (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    ∃ (sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A)
      (L_s : ℝ) (U : Set (EuclideanSpace ℝ (Fin n_p))) (V : Set (ActiveState n_w n_c A)),
      0 < L_s ∧ IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ ofPrimalDual A w₀ lam₀ mu₀ ∈ V ∧
      sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀ ∧
      ContDiffOn ℝ 2 sStar U ∧
      HasStrictFDerivAt sStar
        (sensitivityMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap p₀ ∧
      ∀ p ∈ U,
        compactKKTMap P A (sStar p) p = 0 ∧
        P.IsKKTPoint (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
        P.activeFinset (stateW (sStar p)) p = A ∧
        P.HasLICQ (stateW (sStar p)) p ∧
        P.HasStrictComplementarity (stateW (sStar p)) (stateMu (sStar p)) p ∧
        P.HasSSOSC (stateW (sStar p)) (stateLam (sStar p)) (stateMu (sStar p)) p ∧
        Optimization.IsStrictLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p) (stateW (sStar p)) ∧
        Optimization.IsIsolatedLocalMinOn (fun x ↦ P.obj x p) (P.feasibleSet p)
          (stateW (sStar p)) ∧
        ‖sStar p - ofPrimalDual A w₀ lam₀ mu₀‖ ≤ L_s * ‖p - p₀‖ ∧
        (∀ s ∈ V, compactKKTMap P A s p = 0 ↔ s = sStar p) := by
  intro A
  let s₀ := ofPrimalDual A w₀ lam₀ mu₀
  obtain ⟨sStar, L_s, U₁, V, hLs_pos, hU₁_open, hp₀_U₁, hV_open, hs₀_V, hsStar0, _, hsStar_sd,
      hprop₁⟩ :=
    exists_local_kkt_branch P hC3.hasC2Regularity hkkt₀ hlicq₀ hssosc₀ hstrict₀
  let F : EuclideanSpace ℝ (Fin n_p) × ActiveState n_w n_c A → ActiveState n_w n_c A :=
    fun z ↦ compactKKTMap P A z.2 z.1
  have hF_cdAt : ContDiffAt ℝ 2 F (p₀, s₀) := contDiffAt_compactKKTMap_two P A lam₀ mu₀ hC3
  obtain ⟨S', hS'_sub, hS'_open, hS'_mem⟩ :=
    _root_.eventually_nhds_iff.1 (hF_cdAt.eventually (by norm_num))
  have hF_cdOn : ContDiffOn ℝ 2 F S' := fun z hz ↦ (hS'_sub z hz).contDiffWithinAt
  have hmu0_inact : ∀ j ∉ A, mu₀ j = 0 := fun j hj ↦
    hkkt₀.lam_eq_zero_of_ineqCon_ne_zero (by simpa [A, P.mem_activeFinset_iff] using hj)
  have hC2₀ := hC3.hasC2Regularity
  have hunit : IsUnit (kktMatrix P A w₀ lam₀ mu₀ p₀) :=
    kktMatrix_isUnit_of_hasLICQ_hasSSOSC P hC2₀.contDiffAt_obj_x hC2₀.contDiffAt_eqCon_x
      hC2₀.contDiffAt_ineqCon_x hmu0_inact hlicq₀ hssosc₀
  have hF_fd := hasFDerivAt_compactKKTMap P A (lam₀ := lam₀) hC2₀ hmu0_inact
  have hf2_eq : fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _ =
      (kktMatrix P A w₀ lam₀ mu₀ p₀).toEuclideanLin.toContinuousLinearMap := by
    rw [hF_fd.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ PiLp.ext fun k ↦ by simp
  have hinv : (fderiv ℝ F (p₀, s₀) ∘L ContinuousLinearMap.inr ℝ _ _).IsInvertible :=
    ⟨matrixToCLMEquiv (kktMatrix P A w₀ lam₀ mu₀ p₀) hunit, hf2_eq.symm⟩
  have htwo_ne : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  obtain ⟨U₂, hU₂_open, hp₀_U₂, hs₂_cdOn⟩ :=
    hF_cdOn.exists_isOpen_contDiffOn_implicitFunction hS'_open hS'_mem htwo_ne hinv
  set s₂ := hF_cdAt.implicitFunction htwo_ne hinv
  have hs₂0 : s₂ p₀ = s₀ := hF_cdAt.implicitFunction_apply_self htwo_ne hinv
  have hF0 : F (p₀, s₀) = 0 := by
    have h0 := (hprop₁ p₀ hp₀_U₁).1
    rwa [hsStar0] at h0
  have hev_s₂_V : ∀ᶠ p in 𝓝 p₀, s₂ p ∈ V :=
    (hs₂_cdOn.continuousOn.continuousAt (hU₂_open.mem_nhds hp₀_U₂)).eventually
      (hs₂0.symm ▸ hV_open.mem_nhds hs₀_V)
  have hev_s₂_zero : ∀ᶠ p in 𝓝 p₀, compactKKTMap P A (s₂ p) p = 0 := by
    filter_upwards [hF_cdAt.eventually_apply_implicitFunction htwo_ne hinv] with p hp
    change F (p, s₂ p) = 0
    rw [hp, hF0]
  have hev_eq : ∀ᶠ p in 𝓝 p₀, sStar p = s₂ p := by
    filter_upwards [hU₁_open.mem_nhds hp₀_U₁, hev_s₂_V, hev_s₂_zero] with p hpU₁ hs₂V hs₂0p
    exact (((hprop₁ p hpU₁).2.2.2.2.2.2.2.2.2 (s₂ p) hs₂V).1 hs₂0p).symm
  obtain ⟨U_eq, hUeq_sub, hUeq_open, hp₀_Ueq⟩ := _root_.eventually_nhds_iff.1 hev_eq
  let U := (U₁ ∩ U₂) ∩ U_eq
  have hU_sub₁ : U ⊆ U₁ := fun _ hp ↦ hp.1.1
  have hU_sub₂ : U ⊆ U₂ := fun _ hp ↦ hp.1.2
  have hU_sub_eq : U ⊆ U_eq := fun _ hp ↦ hp.2
  refine ⟨sStar, L_s, U, V, hLs_pos, (hU₁_open.inter hU₂_open).inter hUeq_open,
    ⟨⟨hp₀_U₁, hp₀_U₂⟩, hp₀_Ueq⟩, hV_open, hs₀_V, hsStar0, ?_, hsStar_sd,
    fun p hp ↦ hprop₁ p (hU_sub₁ hp)⟩
  exact (hs₂_cdOn.mono hU_sub₂).congr fun p hp ↦ hUeq_sub p (hU_sub_eq hp)

end HigherOrderKKTBranch

/-! ### 3. Sharp Quadratic Linear-Predictor Remainder under $C^3$ Regularity -/

section QuadraticPredictorError
variable {n_w n_p n_c n_g n_u n_theta : ℕ}

/-- **Sharp Quadratic Linear-Predictor Error Bound (`\label{thm:DataAugment}`,
`\eqref{Eq:Taylor}`)**: under joint $C^3$ regularity (`ParametricNLP.HasC3Regularity`) together
with KKT optimality, LICQ, SSOSC, and strict complementarity at `(w₀, lam₀, mu₀, p₀)`, there exist a
local $C^2$ KKT branch `sStar`, radius `r > 0`, and constant `L_d : NNReal` such that for all
`‖Δp‖ ≤ r`, `sStar (p₀ + Δp)` is a KKT solution with preserved active set `A` and satisfies the
quadratic Taylor error bound
`‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤ (L_d / 2) * ‖Δp‖ ^ 2`. -/
theorem exists_quadratic_predictor_error_of_contDiff3 (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    ∃ (sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A)
      (r : ℝ) (L_d : NNReal),
      0 < r ∧
      sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀ ∧
      ContDiffOn ℝ 2 sStar (closedBall p₀ r) ∧
      ∀ Δp : EuclideanSpace ℝ (Fin n_p), ‖Δp‖ ≤ r →
        P.IsKKTPoint (stateW (sStar (p₀ + Δp))) (stateLam (sStar (p₀ + Δp)))
          (stateMu (sStar (p₀ + Δp))) (p₀ + Δp) ∧
        P.activeFinset (stateW (sStar (p₀ + Δp))) (p₀ + Δp) = A ∧
        ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ ≤
          ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2 := by
  intro A
  obtain ⟨sStar, _, U, _, _, hU_open, hp₀_U, _, _, hsStar0, hcd2, hsStar_sd, hprop⟩ :=
    exists_local_kkt_branch_contDiff2 P hC3 hkkt₀ hlicq₀ hssosc₀ hstrict₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU_open p₀ hp₀_U
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hball_sub : closedBall p₀ r ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨L_d, hlip⟩ := lipschitzOnWith_fderiv_of_contDiffOn_two hU_open hball_sub hcd2
  refine ⟨sStar, r, L_d, hr_pos, hsStar0, hcd2.mono hball_sub, fun Δp hΔp ↦ ?_⟩
  have hp_ball : p₀ + Δp ∈ closedBall p₀ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hΔp
  have hp_U : p₀ + Δp ∈ U := hball_sub hp_ball
  refine ⟨(hprop (p₀ + Δp) hp_U).2.1, (hprop (p₀ + Δp) hp_U).2.2.1, ?_⟩
  exact linearPredictor_quadratic_error_of_lipschitzDerivative P A
    (convex_closedBall p₀ r) (mem_closedBall_self hr_pos.le) hp_ball hsStar0
    (fun p hp ↦ (hcd2.contDiffAt (hU_open.mem_nhds (hball_sub hp))).differentiableAt (by norm_num))
    hsStar_sd.hasFDerivAt.fderiv hlip

/-- Control-action quadratic error bound under joint $C^3$ regularity:
combining `exists_quadratic_predictor_error_of_contDiff3` with `linearPredictor_action_error_le`
yields `‖π.extractActiveAction (linearPredictor ... Δp) - π.extractActiveAction (sStar (p₀ + Δp))‖`
`≤ (L_d / 2) * ‖Δp‖ ^ 2` for all `‖Δp‖ ≤ r`. -/
theorem exists_quadratic_action_predictor_error_of_contDiff3
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    ∃ (sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A)
      (r : ℝ) (L_d : NNReal),
      0 < r ∧
      sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀ ∧
      ∀ Δp : EuclideanSpace ℝ (Fin n_p), ‖Δp‖ ≤ r →
        ‖π.extractActiveAction (linearPredictor P A w₀ lam₀ mu₀ p₀ Δp) -
          π.extractActiveAction (sStar (p₀ + Δp))‖ ≤ ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2 := by
  intro A
  obtain ⟨sStar, r, L_d, hr_pos, hsStar0, _, hquad⟩ :=
    exists_quadratic_predictor_error_of_contDiff3 P hC3 hkkt₀ hlicq₀ hssosc₀ hstrict₀
  refine ⟨sStar, r, L_d, hr_pos, hsStar0, fun Δp hΔp ↦ ?_⟩
  calc ‖π.extractActiveAction (linearPredictor P A w₀ lam₀ mu₀ p₀ Δp) -
          π.extractActiveAction (sStar (p₀ + Δp))‖
      ≤ ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - sStar (p₀ + Δp)‖ :=
        linearPredictor_action_error_le π P A w₀ lam₀ mu₀ p₀ Δp (sStar (p₀ + Δp))
    _ = ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖ := norm_sub_rev _ _
    _ ≤ ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2 := (hquad Δp hΔp).2.2

end QuadraticPredictorError

/-! ### 4. End-to-End Algorithm 1 Newton Corrector Convergence Basin -/

section PredictorCorrectorBasin
variable {n_w n_p n_c n_g : ℕ}

/-- **End-to-End Algorithm 1 (`alg:SensitivityTraining2`) Local Convergence Basin**:
under joint $C^3$ regularity (`ParametricNLP.HasC3Regularity`) together with KKT optimality, LICQ,
SSOSC, and strict complementarity at `(w₀, lam₀, mu₀, p₀)`, there exist a local KKT branch `sStar`,
perturbation radius `ρ > 0`, and corrector ball radius `r_loc > 0` such that for every perturbation
`Δp` with `‖Δp‖ ≤ ρ`, `sStar (p₀ + Δp)` is a KKT point with preserved active set `A`, the
predictor–corrector iterates `augmentSampleState P A w₀ lam₀ mu₀ p₀ Δp` converge to
`sStar (p₀ + Δp)`, and for every tolerance `ε_tol > 0` they enter
`localKKTSublevelSet P A (p₀ + Δp) (sStar (p₀ + Δp)) r_loc ε_tol` in finitely many iterations. -/
theorem exists_predictorCorrector_basin_of_contDiff3 (P : ParametricNLP n_w n_p n_c n_g)
    {w₀ : EuclideanSpace ℝ (Fin n_w)} {lam₀ : Fin n_c → ℝ} {mu₀ : Fin n_g → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin n_p)}
    (hC3 : P.HasC3Regularity w₀ p₀)
    (hkkt₀ : P.IsKKTPoint w₀ lam₀ mu₀ p₀)
    (hlicq₀ : P.HasLICQ w₀ p₀)
    (hssosc₀ : P.HasSSOSC w₀ lam₀ mu₀ p₀)
    (hstrict₀ : P.HasStrictComplementarity w₀ mu₀ p₀) :
    let A := P.activeFinset w₀ p₀
    ∃ (sStar : EuclideanSpace ℝ (Fin n_p) → ActiveState n_w n_c A) (ρ r_loc : ℝ),
      0 < ρ ∧ 0 < r_loc ∧
      sStar p₀ = ofPrimalDual A w₀ lam₀ mu₀ ∧
      ∀ Δp : EuclideanSpace ℝ (Fin n_p), ‖Δp‖ ≤ ρ →
        P.IsKKTPoint (stateW (sStar (p₀ + Δp))) (stateLam (sStar (p₀ + Δp)))
          (stateMu (sStar (p₀ + Δp))) (p₀ + Δp) ∧
        P.activeFinset (stateW (sStar (p₀ + Δp))) (p₀ + Δp) = A ∧
        Tendsto (augmentSampleState P A w₀ lam₀ mu₀ p₀ Δp) atTop (𝓝 (sStar (p₀ + Δp))) ∧
        ∀ ε_tol > 0, ∃ k : ℕ,
          augmentSampleState P A w₀ lam₀ mu₀ p₀ Δp k ∈
            localKKTSublevelSet P A (p₀ + Δp) (sStar (p₀ + Δp)) r_loc ε_tol := by
  intro A
  let s₀ := ofPrimalDual A w₀ lam₀ mu₀
  obtain ⟨sStar, L_s, U, _, hLs_pos, hU_open, hp₀_U, _, _, hsStar0, hcd2, hsStar_sd, hprop⟩ :=
    exists_local_kkt_branch_contDiff2 P hC3 hkkt₀ hlicq₀ hssosc₀ hstrict₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU_open p₀ hp₀_U
  let r_q : ℝ := r₀ / 2
  have hrq_pos : 0 < r_q := half_pos hr₀_pos
  have hball_q_sub : closedBall p₀ r_q ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨L_d, hlip_sStar⟩ := lipschitzOnWith_fderiv_of_contDiffOn_two hU_open hball_q_sub hcd2
  obtain ⟨r₁, M_bnd, L_F, hr₁_pos, hM_nonneg, hbasin⟩ :=
    exists_closedBall_compactKKTMap_basin_data P hC3 hkkt₀ hlicq₀ hssosc₀
  let r_loc : ℝ := r₁ / 2
  have hrloc_pos : 0 < r_loc := half_pos hr₁_pos
  let C_q : ℝ := (L_d : ℝ) / 2 + 1
  let C_n : ℝ := M_bnd * (L_F : ℝ) / 2 + 1
  have hCq_pos : 0 < C_q := by positivity
  have hCn_pos : 0 < C_n := by positivity
  let ρ : ℝ :=
    min (min (min r_q r₁) (r_loc / L_s)) (min (min 1 (r_loc / C_q)) (1 / (2 * C_n * C_q)))
  have hρ_pos : 0 < ρ := by
    refine lt_min (lt_min (lt_min hrq_pos hr₁_pos) (div_pos hrloc_pos hLs_pos))
      (lt_min (lt_min zero_lt_one (div_pos hrloc_pos hCq_pos)) (by positivity))
  refine ⟨sStar, ρ, r_loc, hρ_pos, hrloc_pos, hsStar0, fun Δp hΔp ↦ ?_⟩
  have hΔp_rq : ‖Δp‖ ≤ r_q := hΔp.trans (by simp [ρ])
  have hΔp_r1 : ‖Δp‖ ≤ r₁ := hΔp.trans (by simp [ρ])
  have hΔp_Ls : ‖Δp‖ ≤ r_loc / L_s := hΔp.trans (by simp [ρ])
  have hΔp_one : ‖Δp‖ ≤ 1 := hΔp.trans (by simp [ρ])
  have hΔp_Cq : ‖Δp‖ ≤ r_loc / C_q := hΔp.trans (by simp [ρ])
  have hΔp_Cn : ‖Δp‖ ≤ 1 / (2 * C_n * C_q) := hΔp.trans (by simp [ρ])
  have hp_ball_q : p₀ + Δp ∈ closedBall p₀ r_q := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hΔp_rq
  have hp_ball_1 : p₀ + Δp ∈ closedBall p₀ r₁ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hΔp_r1
  obtain ⟨hroot, hkkt_p, hact_p, _, _, _, _, _, hlip_p, _⟩ :=
    hprop (p₀ + Δp) (hball_q_sub hp_ball_q)
  have hsStar_dist : ‖sStar (p₀ + Δp) - s₀‖ ≤ r_loc := by
    rw [add_sub_cancel_left] at hlip_p
    calc ‖sStar (p₀ + Δp) - s₀‖ ≤ L_s * ‖Δp‖ := hlip_p
      _ ≤ L_s * (r_loc / L_s) := mul_le_mul_of_nonneg_left hΔp_Ls hLs_pos.le
      _ = r_loc := mul_div_cancel₀ r_loc hLs_pos.ne'
  have hsub_ball : closedBall (sStar (p₀ + Δp)) r_loc ⊆ closedBall s₀ r₁ := fun y hy ↦ by
    rw [Metric.mem_closedBall] at hy ⊢
    calc dist y s₀ ≤ dist y (sStar (p₀ + Δp)) + dist (sStar (p₀ + Δp)) s₀ := dist_triangle _ _ _
      _ ≤ r_loc + r_loc := by rw [dist_eq_norm]; exact add_le_add hy hsStar_dist
      _ = r₁ := add_halves r₁
  obtain ⟨hC2_ball, hUnit_ball, hM_ball, hF_ball, hJ_ball⟩ := hbasin (p₀ + Δp) hp_ball_1
  have hpred_err : ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - sStar (p₀ + Δp)‖ ≤ C_q * ‖Δp‖ := by
    have hq := linearPredictor_quadratic_error_of_lipschitzDerivative P A
      (convex_closedBall p₀ r_q) (mem_closedBall_self hrq_pos.le) hp_ball_q hsStar0
      (fun p hp ↦
        (hcd2.contDiffAt (hU_open.mem_nhds (hball_q_sub hp))).differentiableAt (by norm_num))
      hsStar_sd.hasFDerivAt.fderiv hlip_sStar
    rw [norm_sub_rev]
    have hsq : ‖Δp‖ ^ 2 ≤ ‖Δp‖ := by
      rw [sq]; exact mul_le_of_le_one_right (norm_nonneg Δp) hΔp_one
    have hLd_le : ((L_d : ℝ) / 2) ≤ C_q := by dsimp only [C_q]; linarith
    calc ‖sStar (p₀ + Δp) - linearPredictor P A w₀ lam₀ mu₀ p₀ Δp‖
        ≤ ((L_d : ℝ) / 2) * ‖Δp‖ ^ 2 := hq
      _ ≤ C_q * ‖Δp‖ ^ 2 := mul_le_mul_of_nonneg_right hLd_le (sq_nonneg _)
      _ ≤ C_q * ‖Δp‖ := mul_le_mul_of_nonneg_left hsq hCq_pos.le
  have hpred_mem :
      linearPredictor P A w₀ lam₀ mu₀ p₀ Δp ∈ closedBall (sStar (p₀ + Δp)) r_loc := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - sStar (p₀ + Δp)‖
        ≤ C_q * ‖Δp‖ := hpred_err
      _ ≤ C_q * (r_loc / C_q) := mul_le_mul_of_nonneg_left hΔp_Cq hCq_pos.le
      _ = r_loc := mul_div_cancel₀ r_loc hCq_pos.ne'
  have hcontr : (M_bnd * (L_F : ℝ) / 2) *
      ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - sStar (p₀ + Δp)‖ < 1 := by
    have hML_le : M_bnd * (L_F : ℝ) / 2 ≤ C_n := by dsimp only [C_n]; linarith
    have hML_nonneg : 0 ≤ M_bnd * (L_F : ℝ) / 2 := by positivity
    calc (M_bnd * (L_F : ℝ) / 2) * ‖linearPredictor P A w₀ lam₀ mu₀ p₀ Δp - sStar (p₀ + Δp)‖
        ≤ (M_bnd * (L_F : ℝ) / 2) * (C_q * ‖Δp‖) :=
          mul_le_mul_of_nonneg_left hpred_err hML_nonneg
      _ ≤ C_n * (C_q * ‖Δp‖) :=
          mul_le_mul_of_nonneg_right hML_le (mul_nonneg hCq_pos.le (norm_nonneg _))
      _ ≤ C_n * (C_q * (1 / (2 * C_n * C_q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔp_Cn hCq_pos.le) hCn_pos.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hObj_loc := fun y hy ↦
    (hC2_ball y (hsub_ball hy)).contDiffAt_obj_x.differentiableAt (by norm_num)
  have hEq_loc := fun y hy i ↦
    ((hC2_ball y (hsub_ball hy)).contDiffAt_eqCon_x i).differentiableAt (by norm_num)
  have hIneq_loc := fun y hy j ↦
    ((hC2_ball y (hsub_ball hy)).contDiffAt_ineqCon_x j).differentiableAt (by norm_num)
  refine ⟨hkkt_p, hact_p,
    tendsto_predictorCorrectorIter P A (p₀ + Δp) hroot hObj_loc hEq_loc hIneq_loc
      (fun y hy ↦ hUnit_ball y (hsub_ball hy)) (fun y hy ↦ hM_ball y (hsub_ball hy))
      (fun y hy ↦ hF_ball y (hsub_ball hy)) (hJ_ball.mono hsub_ball) hpred_mem hcontr,
    fun ε_tol hε ↦ exists_predictorCorrectorIter_mem_localKKTSublevelSet P A (p₀ + Δp) hroot
      hObj_loc hEq_loc hIneq_loc (fun y hy ↦ hUnit_ball y (hsub_ball hy))
      (fun y hy ↦ hM_ball y (hsub_ball hy)) (fun y hy ↦ hF_ball y (hsub_ball hy))
      (hJ_ball.mono hsub_ball) hpred_mem hcontr hε⟩

end PredictorCorrectorBasin

end Papers.arxiv_2303_05607
