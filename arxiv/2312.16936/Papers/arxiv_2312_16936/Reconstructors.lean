module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Davide Evangelista, Stefano
   Aleotti, Marco Donatelli, Elena Loli Piccolomini, Wenbin Li, "A Data-Dependent Regularization
   Method Based on the Graph Laplacian", arXiv:2312.16936v2 (arXiv:2312.16936),
   https://arxiv.org/abs/2312.16936, DOI: https://doi.org/10.1137/23m162750x, SIAM Journal on
   Scientific Computing. Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DiscrepancyPrinciple
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2312_16936.Basic

/-!
# Preliminary Reconstructor Families for `graphLa+Ψ` and `graphLa+Net`

Concrete preliminary reconstructor families $(\Psi_\Theta, \Theta)$ and their `PsiConvergence`
and `PsiStability` properties for Davide Bianchi, Davide Evangelista, Stefano Aleotti, Marco
Donatelli, Elena Loli Piccolomini, and Wenbin Li, *A Data-Dependent Regularization Method Based
on the Graph Laplacian*, `arXiv:2312.16936v2` (`arXiv:2312.16936`), under standard Lean axioms.

## Main declarations

- **Lipschitz & locally Lipschitz reconstructors**: `constParamRule`,
  `psiStability_of_continuous`, `psiConvergence_of_locallyLipschitz`,
  `psiStability_of_locallyLipschitz`, `psiConvergence_of_lipschitzWith`,
  `psiStability_of_lipschitzWith`.
- **Residual ReLU networks (`graphLa+Net`) & MSE loss**: `lipschitzWith_relu`, `annEuclideanEval`,
  `exists_lipschitzWith_annEuclideanEval`, `residualMap`, `lipschitzWith_residualMap`,
  `resNetReconstructor`, `exists_lipschitzWith_resNetReconstructor`,
  `psiConvergence_resNetReconstructor`, `psiStability_resNetReconstructor`, `mseLoss`,
  `mseLoss_nonneg`, `mseLoss_eq_zero_iff`.
- **Regularization operators & Moore–Penrose solutions**: `IsRegularizationOperator`,
  `isRegularizationOperator_iff_psiConvergence`, `moorePenroseSol`,
  `apply_moorePenroseSol_of_existence`, `moorePenroseSol_mem_ker_orthogonal`,
  `ex_regularization_methods`.
- **Standard Tikhonov & Morozov discrepancy**: `tikhonovReconstructor`, `morozovRule`,
  `norm_tikhonovReconstructor_sub_same_data_le`, `norm_tikhonovReconstructor_sub_same_param_le`,
  `norm_tikhonovReconstructor_sub_le`, `example_Tikhonov_stability`,
  `example_Tikhonov_stability_of_existence`,
  `norm_tikhonovReconstructor_morozovRule_sub_moorePenroseSol_le`,
  `example_Tikhonov_convergence`, `example_Tikhonov_isRegularizationOperator`.

## Source correspondence

From `arXiv:2312.16936` (`revised2_graphLa+.tex`, `arXiv:2312.16936v2`):
- `\label{ex:Lipchitz}` (`SECTION_regularization.tex:21-23`): `constParamRule`,
  `psiConvergence_of_lipschitzWith`, `psiStability_of_lipschitzWith`,
  `psiConvergence_of_locallyLipschitz`, `psiStability_of_locallyLipschitz`.
- `\label{sec:DNNs}` (`SECTION_deep_neural_networks.tex:1-20`) & `\label{ssec:DNN_training}`
  (`SECTION_experimental_setup.tex:38-43`): `lipschitzWith_relu`, `annEuclideanEval`,
  `residualMap`, `resNetReconstructor`, `psiConvergence_resNetReconstructor`,
  `psiStability_resNetReconstructor`, `mseLoss`.
- `\label{ex:regularization_methods}` (`SECTION_regularization.tex:25-31`): `moorePenroseSol`,
  `IsRegularizationOperator`, `isRegularizationOperator_iff_psiConvergence`,
  `ex_regularization_methods`.
- `\label{example:Tikhonov}` (`SECTION_appendix.tex:304-325`): `tikhonovReconstructor`,
  `morozovRule`, `norm_tikhonovReconstructor_sub_le`, `example_Tikhonov_stability`,
  `example_Tikhonov_convergence`, `example_Tikhonov_isRegularizationOperator`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_16936

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Constant-Parameter Lipschitz and Locally Lipschitz Reconstructors -/

section LipschitzReconstructors

variable {Θ_space Y X : Type*}

/-- Constant parameter choice rule $\Theta(\delta, y^\delta) \equiv \hat{\Theta}$ fixing a single
preselected parameter vector $\hat{\Theta}$ across all noise levels and data. -/
def constParamRule (Θ_hat : Θ_space) (_ : ℝ) (_ : Y) : Θ_space := Θ_hat

theorem constParamRule_def (Θ_hat : Θ_space) :
    (constParamRule Θ_hat : ℝ → Y → Θ_space) = fun _ _ ↦ Θ_hat := by rfl

@[simp, grind =]
theorem constParamRule_apply (Θ_hat : Θ_space) (δ : ℝ) (y_δ : Y) :
    constParamRule Θ_hat δ y_δ = Θ_hat := by rfl

/-- Evaluating `reconstructorAt` under `constParamRule Θ_hat` reduces to applying `Ψ Θ_hat`. -/
theorem reconstructorAt_constParamRule (Ψ : Θ_space → Y → X) (Θ_hat : Θ_space) (δ : ℝ) (y_δ : Y) :
    reconstructorAt Ψ (constParamRule Θ_hat) δ y_δ = Ψ Θ_hat y_δ := by
  rw [reconstructorAt_apply, constParamRule_apply]

/-- Any continuous fixed-parameter reconstructor $\Psi_{\hat{\Theta}}$ paired with
`constParamRule Θ_hat` satisfies `PsiStability` at every $(\delta, y^\delta)$. -/
theorem psiStability_of_continuous [TopologicalSpace Θ_space] [TopologicalSpace Y]
    [TopologicalSpace X] {Ψ : Θ_space → Y → X} {Θ_hat : Θ_space}
    (hcont : Continuous (Ψ Θ_hat)) (δ : ℝ) (y_δ : Y) :
    PsiStability Ψ (constParamRule Θ_hat) δ y_δ := by
  rw [psiStability_iff]; intro δ_seq y_seq _ hy_seq
  refine ⟨by simp only [constParamRule_apply]; exact tendsto_const_nhds, ?_⟩
  simp only [reconstructorAt_apply, constParamRule_apply]
  exact (hcont.tendsto y_δ).comp hy_seq

/-- A locally Lipschitz fixed-parameter reconstructor $\Psi_{\hat{\Theta}}$ paired with
`constParamRule Θ_hat` satisfies `PsiConvergence` towards $x_0 = \Psi_{\hat{\Theta}}(y)$. -/
theorem psiConvergence_of_locallyLipschitz [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    {Ψ : Θ_space → Y → X} {Θ_hat : Θ_space} (hLoc : LocallyLipschitz (Ψ Θ_hat)) (y : Y) :
    PsiConvergence Ψ (constParamRule Θ_hat) y (Ψ Θ_hat y) := by
  rw [psiConvergence_iff]; intro ε hε
  obtain ⟨L, t, ht, hLipOn⟩ := hLoc y
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp ht
  have hden_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  refine ⟨min (r / 2) (ε / ((L : ℝ) + 1)), lt_min (half_pos hr_pos) (div_pos hε hden_pos), ?_⟩
  intro δ hδ_pos hδ_le y_δ hy_δ
  have hy_mem : y ∈ t := hball (Metric.mem_ball_self hr_pos)
  have hyδ_mem : y_δ ∈ t := hball <| by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hδ_le.trans (min_le_left _ _)]
  have hdist : ‖Ψ Θ_hat y_δ - Ψ Θ_hat y‖ ≤ (L : ℝ) * ‖y_δ - y‖ := by
    simpa only [dist_eq_norm] using hLipOn.dist_le_mul y_δ hyδ_mem y hy_mem
  have hδ_bound : δ ≤ ε / ((L : ℝ) + 1) := hδ_le.trans (min_le_right _ _)
  rw [reconstructorAt_apply, constParamRule_apply]
  calc ‖Ψ Θ_hat y_δ - Ψ Θ_hat y‖
      ≤ (L : ℝ) * ‖y_δ - y‖ := hdist
    _ ≤ (L : ℝ) * δ := by gcongr
    _ < ((L : ℝ) + 1) * δ := by linarith
    _ ≤ ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

/-- A locally Lipschitz fixed-parameter reconstructor $\Psi_{\hat{\Theta}}$ paired with
`constParamRule Θ_hat` satisfies `PsiStability` at every $(\delta, y^\delta)$. -/
theorem psiStability_of_locallyLipschitz [TopologicalSpace Θ_space] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace X] {Ψ : Θ_space → Y → X} {Θ_hat : Θ_space}
    (hLoc : LocallyLipschitz (Ψ Θ_hat)) (δ : ℝ) (y_δ : Y) :
    PsiStability Ψ (constParamRule Θ_hat) δ y_δ :=
  psiStability_of_continuous hLoc.continuous δ y_δ

/-- A globally $L$-Lipschitz fixed-parameter reconstructor $\Psi_{\hat{\Theta}}$ paired with
`constParamRule Θ_hat` satisfies `PsiConvergence` towards $x_0 = \Psi_{\hat{\Theta}}(y)$. -/
theorem psiConvergence_of_lipschitzWith [SeminormedAddCommGroup Y] [SeminormedAddCommGroup X]
    {Ψ : Θ_space → Y → X} {Θ_hat : Θ_space} {L : ℝ≥0} (hLip : LipschitzWith L (Ψ Θ_hat))
    (y : Y) : PsiConvergence Ψ (constParamRule Θ_hat) y (Ψ Θ_hat y) :=
  psiConvergence_of_locallyLipschitz hLip.locallyLipschitz y

/-- A globally $L$-Lipschitz fixed-parameter reconstructor $\Psi_{\hat{\Theta}}$ paired with
`constParamRule Θ_hat` satisfies `PsiStability` at every $(\delta, y^\delta)$. -/
theorem psiStability_of_lipschitzWith [TopologicalSpace Θ_space] [PseudoEMetricSpace Y]
    [PseudoEMetricSpace X] {Ψ : Θ_space → Y → X} {Θ_hat : Θ_space} {L : ℝ≥0}
    (hLip : LipschitzWith L (Ψ Θ_hat)) (δ : ℝ) (y_δ : Y) :
    PsiStability Ψ (constParamRule Θ_hat) δ y_δ :=
  psiStability_of_locallyLipschitz hLip.locallyLipschitz δ y_δ

end LipschitzReconstructors

/-! ### 2. Residual ReLU Networks (`graphLa+Net`) and Noiseless MSE Training Loss -/

section ResidualNeuralNetworks

/-- The ReLU activation $t \mapsto \max(0, t)$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_relu : LipschitzWith 1 (fun t : ℝ ↦ max 0 t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    exact (by linarith : x ≤ x - y).trans (le_abs_self (x - y))
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact (by linarith : y ≤ -(x - y)).trans (neg_le_abs (x - y))
  · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]

private lemma lipschitzWith_affineLayer_euclidean {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (L.eval (WithLp.ofLp x))) := by
  let linMap : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun x := WithLp.toLp 2 (L.weight.mulVec (WithLp.ofLp x))
      map_add' x y := by ext i; simp [Matrix.mulVec_add]
      map_smul' c x := by ext i; simp [Matrix.mulVec_smul] }
  let clm := linMap.toContinuousLinearMap
  refine ⟨‖clm‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hdiff : WithLp.toLp 2 (L.eval (WithLp.ofLp x)) - WithLp.toLp 2 (L.eval (WithLp.ofLp y)) =
      clm (x - y) := by
    ext i; simp [clm, linMap, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec_sub]
  rw [dist_eq_norm, dist_eq_norm, hdiff]; exact clm.le_opNorm (x - y)

private lemma lipschitzWith_multidimAct_euclidean {d : ℕ} {a : ℝ → ℝ} {La : ℝ≥0}
    (ha : LipschitzWith La a) :
    LipschitzWith La (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (NeuralNetwork.multidimAct a (WithLp.ofLp x))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (NeuralNetwork.multidimAct a (WithLp.ofLp x)) -
        WithLp.toLp 2 (NeuralNetwork.multidimAct a (WithLp.ofLp y))‖ ^ 2 ≤
      ((La : ℝ) * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖a (x i) - a (y i)‖ ≤ (La : ℝ) * ‖x i - y i‖ := by
      simpa only [dist_eq_norm] using ha.dist_le_mul (x i) (y i)
    simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, NeuralNetwork.multidimAct_apply, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hrhs : 0 ≤ (La : ℝ) * ‖x - y‖ := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 (NeuralNetwork.multidimAct a (WithLp.ofLp x)) -
    WithLp.toLp 2 (NeuralNetwork.multidimAct a (WithLp.ofLp y)))]

/-- Euclidean $\ell^2$ realization of `c : NeuralNetwork.ANNChain m n` with activation `a`. -/
def annEuclideanEval {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (c.realize a (WithLp.ofLp x))

theorem annEuclideanEval_def {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ) :
    annEuclideanEval c a = fun x ↦ WithLp.toLp 2 (c.realize a (WithLp.ofLp x)) := by rfl

@[simp, grind =]
theorem annEuclideanEval_apply {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    annEuclideanEval c a x = WithLp.toLp 2 (c.realize a (WithLp.ofLp x)) := by rfl

/-- Every `ANNChain` with a globally Lipschitz activation induces a globally Lipschitz map on
Euclidean spaces. -/
theorem exists_lipschitzWith_annEuclideanEval {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {a : ℝ → ℝ} {La : ℝ≥0} (ha : LipschitzWith La a) :
    ∃ K : ℝ≥0, LipschitzWith K (annEuclideanEval c a) := by
  induction c with
  | single L =>
    simpa only [annEuclideanEval_def, NeuralNetwork.ANNChain.realize_single] using
      lipschitzWith_affineLayer_euclidean L
  | @cons _ k _ head tail ih =>
    obtain ⟨K_head, hhead⟩ := lipschitzWith_affineLayer_euclidean head
    obtain ⟨K_tail, htail⟩ := ih
    refine ⟨K_tail * (La * K_head), ?_⟩
    convert htail.comp ((lipschitzWith_multidimAct_euclidean (d := k) ha).comp hhead) using 1
    ext x i; rfl

/-- Global residual skip-addition operator $x \mapsto x + F(x)$. -/
def residualMap {E : Type*} [AddGroup E] (F : E → E) (x : E) : E := x + F x

theorem residualMap_def {E : Type*} [AddGroup E] (F : E → E) :
    residualMap F = fun x ↦ x + F x := by rfl

@[simp, grind =]
theorem residualMap_apply {E : Type*} [AddGroup E] (F : E → E) (x : E) :
    residualMap F x = x + F x := by rfl

/-- Adding an identity skip connection to an $L$-Lipschitz map is $(1 + L)$-Lipschitz. -/
theorem lipschitzWith_residualMap {E : Type*} [SeminormedAddCommGroup E] {F : E → E} {L : ℝ≥0}
    (hF : LipschitzWith L F) : LipschitzWith (1 + L) (residualMap F) := by
  rw [residualMap_def]; exact LipschitzWith.id.add hF

variable {P Y : Type*} [Fintype P] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Residual ReLU neural network reconstructor $\Psi_c(y) = B_{\mathrm{pre}} y +
\mathcal{N}_c(B_{\mathrm{pre}} y)$ combining a linear preprocessing map $B_{\mathrm{pre}}$ with a
ReLU residual network on $\ell^2(P)$. -/
noncomputable def resNetReconstructor {n : ℕ} (B_pre : Y →L[ℝ] EuclideanSpace ℝ P) (e : P ≃ Fin n)
    (c : NeuralNetwork.ANNChain n n) (y : Y) : EuclideanSpace ℝ P :=
  residualMap (fun x ↦ (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
    (annEuclideanEval c (fun t ↦ max 0 t) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x)))
    (B_pre y)

theorem resNetReconstructor_def {n : ℕ} (B_pre : Y →L[ℝ] EuclideanSpace ℝ P) (e : P ≃ Fin n)
    (c : NeuralNetwork.ANNChain n n) :
    resNetReconstructor B_pre e c =
      fun y ↦ B_pre y + (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
        (annEuclideanEval c (fun t ↦ max 0 t)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (B_pre y))) := by rfl

@[simp, grind =]
theorem resNetReconstructor_apply {n : ℕ} (B_pre : Y →L[ℝ] EuclideanSpace ℝ P) (e : P ≃ Fin n)
    (c : NeuralNetwork.ANNChain n n) (y : Y) :
    resNetReconstructor B_pre e c y =
      B_pre y + (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
        (annEuclideanEval c (fun t ↦ max 0 t)
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (B_pre y))) := by rfl

/-- For any fixed network weights `c`, `resNetReconstructor` is globally Lipschitz on `Y`. -/
theorem exists_lipschitzWith_resNetReconstructor {n : ℕ} (B_pre : Y →L[ℝ] EuclideanSpace ℝ P)
    (e : P ≃ Fin n) (c : NeuralNetwork.ANNChain n n) :
    ∃ L : ℝ≥0, LipschitzWith L (resNetReconstructor B_pre e c) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_annEuclideanEval c lipschitzWith_relu
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hbranch : LipschitzWith (1 * (K * 1)) (fun x : EuclideanSpace ℝ P ↦
      iso.symm (annEuclideanEval c (fun t ↦ max 0 t) (iso x))) :=
    iso.symm.isometry.lipschitzWith.comp (hK.comp iso.isometry.lipschitzWith)
  refine ⟨(1 + 1 * (K * 1)) * ‖B_pre‖₊, ?_⟩
  exact (lipschitzWith_residualMap hbranch).comp B_pre.lipschitzWith

/-- A trained residual ReLU network with fixed weights `c_hat` satisfies `PsiConvergence`. -/
theorem psiConvergence_resNetReconstructor {n : ℕ} (B_pre : Y →L[ℝ] EuclideanSpace ℝ P)
    (e : P ≃ Fin n) (c_hat : NeuralNetwork.ANNChain n n) (y : Y) :
    PsiConvergence (resNetReconstructor B_pre e) (constParamRule c_hat) y
      (resNetReconstructor B_pre e c_hat y) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_resNetReconstructor B_pre e c_hat
  exact psiConvergence_of_lipschitzWith hL y

/-- A residual ReLU network family parameterized over a parameter space `Θ_space` (such as
Euclidean weight matrices and bias vectors) with fixed trained parameter `θ_hat` satisfies
`PsiConvergence`. -/
theorem psiConvergence_resNetReconstructor_param {Θ_space : Type*} {n : ℕ}
    (B_pre : Y →L[ℝ] EuclideanSpace ℝ P) (e : P ≃ Fin n)
    (param : Θ_space → NeuralNetwork.ANNChain n n) (θ_hat : Θ_space) (y : Y) :
    PsiConvergence (fun θ ↦ resNetReconstructor B_pre e (param θ)) (constParamRule θ_hat) y
      (resNetReconstructor B_pre e (param θ_hat) y) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_resNetReconstructor B_pre e (param θ_hat)
  exact psiConvergence_of_lipschitzWith
    (Ψ := fun θ ↦ resNetReconstructor B_pre e (param θ)) hL y

/-- A residual ReLU network family parameterized over a topological parameter space `Θ_space`
(such as $\mathbb{R}^k$ or a product of real weight matrices and bias vectors) with fixed trained
parameter `θ_hat` satisfies `PsiStability`. -/
theorem psiStability_resNetReconstructor {Θ_space : Type*} [TopologicalSpace Θ_space] {n : ℕ}
    (B_pre : Y →L[ℝ] EuclideanSpace ℝ P) (e : P ≃ Fin n)
    (param : Θ_space → NeuralNetwork.ANNChain n n) (θ_hat : Θ_space) (δ : ℝ) (y_δ : Y) :
    PsiStability (fun θ ↦ resNetReconstructor B_pre e (param θ)) (constParamRule θ_hat) δ y_δ := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_resNetReconstructor B_pre e (param θ_hat)
  exact psiStability_of_lipschitzWith
    (Ψ := fun θ ↦ resNetReconstructor B_pre e (param θ)) hL δ y_δ

/-- Mean squared error $\mathrm{MSE} = \frac{1}{|P|} \|\Psi(y) - x_{\mathrm{gt}}\|_2^2$ for
supervised noiseless ($\delta = 0$) training of a reconstructor against $x_{\mathrm{gt}}$. -/
noncomputable def mseLoss {Y' : Type*} (Ψ_eval : Y' → EuclideanSpace ℝ P) (y : Y')
    (x_gt : EuclideanSpace ℝ P) : ℝ :=
  (1 / (Fintype.card P : ℝ)) * ‖Ψ_eval y - x_gt‖ ^ 2

theorem mseLoss_def {Y' : Type*} (Ψ_eval : Y' → EuclideanSpace ℝ P) :
    mseLoss Ψ_eval = fun y x_gt ↦ (1 / (Fintype.card P : ℝ)) * ‖Ψ_eval y - x_gt‖ ^ 2 := by rfl

@[simp, grind =]
theorem mseLoss_apply {Y' : Type*} (Ψ_eval : Y' → EuclideanSpace ℝ P) (y : Y')
    (x_gt : EuclideanSpace ℝ P) :
    mseLoss Ψ_eval y x_gt = (1 / (Fintype.card P : ℝ)) * ‖Ψ_eval y - x_gt‖ ^ 2 := by rfl

/-- The mean squared training error is always nonnegative. -/
theorem mseLoss_nonneg {Y' : Type*} (Ψ_eval : Y' → EuclideanSpace ℝ P) (y : Y')
    (x_gt : EuclideanSpace ℝ P) : 0 ≤ mseLoss Ψ_eval y x_gt := by
  rw [mseLoss_apply]; positivity

/-- On a nonempty finite node set $P$, the mean squared error vanishes if and only if the
predicted reconstruction equals $x_{\mathrm{gt}}$. -/
theorem mseLoss_eq_zero_iff {Y' : Type*} [Nonempty P] (Ψ_eval : Y' → EuclideanSpace ℝ P)
    (y : Y') (x_gt : EuclideanSpace ℝ P) :
    mseLoss Ψ_eval y x_gt = 0 ↔ Ψ_eval y = x_gt := by
  rw [mseLoss_apply, mul_eq_zero]
  have hcard : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hinv : (1 : ℝ) / (Fintype.card P : ℝ) ≠ 0 := one_div_ne_zero hcard.ne'
  simp only [hinv, false_or, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end ResidualNeuralNetworks

/-! ### 3. Classical Regularization Operators and Moore–Penrose Solutions -/

section RegularizationOperators

section GeneralNormed

variable {Θ_space Y X : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Worst-case regularization operator convergence in the sense of Engl–Hanke–Neubauer: the
supremum error over $\|y^\delta - K x_0\| \le \delta$ is bounded for small $\delta > 0$ and tends
to $0$ as $\delta \to 0^+$. -/
def IsRegularizationOperator (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space)
    (K : X →L[ℝ] Y) (x₀ : X) : Prop :=
  (∃ δ₁ > 0, ∀ δ ∈ Set.Ioc 0 δ₁,
      BddAbove ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
        {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) ∧
    Tendsto (fun δ : ℝ ↦
      sSup ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
        {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) (𝓝[>] 0) (𝓝 0)

theorem isRegularizationOperator_def (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space)
    (K : X →L[ℝ] Y) (x₀ : X) :
    IsRegularizationOperator Ψ Θ_rule K x₀ ↔
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioc 0 δ₁,
          BddAbove ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
            {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) ∧
        Tendsto (fun δ : ℝ ↦
          sSup ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
            {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) (𝓝[>] 0) (𝓝 0) := by rfl

@[simp, grind =]
theorem isRegularizationOperator_iff (Ψ : Θ_space → Y → X) (Θ_rule : ℝ → Y → Θ_space)
    (K : X →L[ℝ] Y) (x₀ : X) :
    IsRegularizationOperator Ψ Θ_rule K x₀ ↔
      (∃ δ₁ > 0, ∀ δ ∈ Set.Ioc 0 δ₁,
          BddAbove ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
            {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) ∧
        Tendsto (fun δ : ℝ ↦
          sSup ((fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) ''
            {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ})) (𝓝[>] 0) (𝓝 0) := by rfl

/-- Worst-case regularization operator convergence at $x_0$ is equivalent to `PsiConvergence` of
$(\Psi, \Theta)$ at the noise-free datum $K x_0$ with limit $x_0$. -/
theorem isRegularizationOperator_iff_psiConvergence (Ψ : Θ_space → Y → X)
    (Θ_rule : ℝ → Y → Θ_space) (K : X →L[ℝ] Y) (x₀ : X) :
    IsRegularizationOperator Ψ Θ_rule K x₀ ↔ PsiConvergence Ψ Θ_rule (K x₀) x₀ := by
  rw [isRegularizationOperator_iff, psiConvergence_iff]
  set S : ℝ → Set ℝ := fun δ ↦
    (fun y_δ : Y ↦ ‖reconstructorAt Ψ Θ_rule δ y_δ - x₀‖) '' {y_δ : Y | ‖y_δ - K x₀‖ ≤ δ}
  have hmem_center : ∀ {δ : ℝ}, 0 ≤ δ → ‖reconstructorAt Ψ Θ_rule δ (K x₀) - x₀‖ ∈ S δ :=
    fun hδ ↦ ⟨K x₀, by simpa only [mem_ofPred, sub_self, norm_zero] using hδ, rfl⟩
  constructor
  · rintro ⟨⟨δ₁, hδ₁_pos, hbdd⟩, htend⟩ ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ₂, hδ₂_pos, hlt⟩ := htend ε hε
    refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁_pos (half_pos hδ₂_pos), fun δ hδ_pos hδ_le y_δ hy_δ ↦ ?_⟩
    have hδ_Ioc : δ ∈ Set.Ioc 0 δ₁ := ⟨hδ_pos, hδ_le.trans (min_le_left _ _)⟩
    have hδ_dist : dist δ 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith [hδ_le.trans (min_le_right _ _)]
    have hsup_lt : sSup (S δ) < ε := by
      have hd := hlt hδ_pos hδ_dist; rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    exact (le_csSup (hbdd δ hδ_Ioc) ⟨y_δ, hy_δ, rfl⟩).trans_lt hsup_lt
  · intro hconv
    refine ⟨?_, ?_⟩
    · obtain ⟨δ₁, hδ₁_pos, h1⟩ := hconv 1 one_pos
      refine ⟨δ₁, hδ₁_pos, fun δ hδ ↦ ⟨1, ?_⟩⟩
      rintro _ ⟨y_δ, hy_δ, rfl⟩; exact (h1 δ hδ.1 hδ.2 y_δ hy_δ).le
    · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨δ₀, hδ₀_pos, hbound⟩ := hconv (ε / 2) (half_pos hε)
      refine ⟨δ₀, hδ₀_pos, fun {δ} hδ_mem hδ_dist ↦ ?_⟩
      have hδ_pos : 0 < δ := hδ_mem
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_dist
      have hbdd : BddAbove (S δ) :=
        ⟨ε / 2, by rintro _ ⟨y_δ, hy_δ, rfl⟩; exact (hbound δ hδ_pos hδ_dist.le y_δ hy_δ).le⟩
      have hnonneg : 0 ≤ sSup (S δ) :=
        (norm_nonneg _).trans (le_csSup hbdd (hmem_center hδ_pos.le))
      have hle : sSup (S δ) ≤ ε / 2 := by
        refine csSup_le ⟨_, hmem_center hδ_pos.le⟩ ?_
        rintro _ ⟨y_δ, hy_δ, rfl⟩; exact (hbound δ hδ_pos hδ_dist.le y_δ hy_δ).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

end GeneralNormed

section MoorePenrose

variable {Θ_space P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Minimum-norm least-squares solution $x_0 = K^\dagger y \in \ell^2(P)$ via the bounded
Moore–Penrose pseudoinverse of $K : \ell^2(P) \to Y$. -/
noncomputable def moorePenroseSol (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) : EuclideanSpace ℝ P :=
  K.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y

theorem moorePenroseSol_def (K : EuclideanSpace ℝ P →L[ℝ] Y) :
    moorePenroseSol K = fun y ↦ K.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y := by
  rfl

@[simp, grind =]
theorem moorePenroseSol_apply (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) :
    moorePenroseSol K y = K.moorePenrose (Submodule.isClosed_of_finiteDimensional _) y := by rfl

theorem moorePenroseSol_zero (K : EuclideanSpace ℝ P →L[ℝ] Y) : moorePenroseSol K 0 = 0 := by
  rw [moorePenroseSol_apply, map_zero]

/-- Under `ExistenceHypothesis K y`, $x_0 = K^\dagger y$ satisfies $K x_0 = y$. -/
theorem apply_moorePenroseSol_of_existence {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y}
    (hex : ExistenceHypothesis K y) : K (moorePenroseSol K y) = y := by
  rw [existenceHypothesis_iff] at hex; obtain ⟨x_gt, rfl⟩ := hex
  rw [moorePenroseSol_apply]
  exact K.apply_moorePenrose_of_mem_range (Submodule.isClosed_of_finiteDimensional _) ⟨x_gt, rfl⟩

/-- The Moore–Penrose solution $K^\dagger y$ lies in $(\ker K)^\perp$. -/
theorem moorePenroseSol_mem_ker_orthogonal (K : EuclideanSpace ℝ P →L[ℝ] Y) (y : Y) :
    moorePenroseSol K y ∈ (LinearMap.ker (K : EuclideanSpace ℝ P →ₗ[ℝ] Y))ᗮ := by
  rw [moorePenroseSol_apply]
  exact K.moorePenrose_apply_mem_ker_orthogonal (Submodule.isClosed_of_finiteDimensional _) y

/-- Any classical convergent regularization operator evaluated at $x_0 = K^\dagger y$ under
`ExistenceHypothesis K y` satisfies $K x_0 = y$ and `PsiConvergence` towards $K^\dagger y$. -/
theorem ex_regularization_methods {K : EuclideanSpace ℝ P →L[ℝ] Y} {y : Y}
    {Ψ : Θ_space → Y → EuclideanSpace ℝ P} {Θ_rule : ℝ → Y → Θ_space}
    (hex : ExistenceHypothesis K y)
    (hreg : IsRegularizationOperator Ψ Θ_rule K (moorePenroseSol K y)) :
    K (moorePenroseSol K y) = y ∧ PsiConvergence Ψ Θ_rule y (moorePenroseSol K y) := by
  have hK : K (moorePenroseSol K y) = y := apply_moorePenroseSol_of_existence hex
  refine ⟨hK, ?_⟩
  have hconv := (isRegularizationOperator_iff_psiConvergence Ψ Θ_rule K (moorePenroseSol K y)).mp
    hreg
  rwa [hK] at hconv

end MoorePenrose

end RegularizationOperators

/-! ### 4. Standard Tikhonov Regularization with Morozov's Discrepancy Principle -/

section TikhonovDiscrepancy

variable {P Y : Type*} [Fintype P] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

/-- Standard operator Tikhonov reconstructor $\Psi_\Theta(y) = (K^* K + \Theta I)^{-1} K^* y$ for
$\Theta > 0$, totalized by $0$ for $\Theta \le 0$. -/
noncomputable def tikhonovReconstructor (K : EuclideanSpace ℝ P →L[ℝ] Y) (Θ : ℝ)
    (y : Y) : EuclideanSpace ℝ P :=
  if h : 0 < Θ then K.tikhonovOp h y else 0

theorem tikhonovReconstructor_def (K : EuclideanSpace ℝ P →L[ℝ] Y) (Θ : ℝ) (y : Y) :
    tikhonovReconstructor K Θ y = if h : 0 < Θ then K.tikhonovOp h y else 0 := by rfl

@[simp, grind =]
theorem tikhonovReconstructor_of_pos (K : EuclideanSpace ℝ P →L[ℝ] Y) {Θ : ℝ} (hΘ : 0 < Θ)
    (y : Y) : tikhonovReconstructor K Θ y = K.tikhonovOp hΘ y := by
  rw [tikhonovReconstructor_def]; split_ifs; rfl

@[simp, grind =]
theorem tikhonovReconstructor_of_nonpos (K : EuclideanSpace ℝ P →L[ℝ] Y) {Θ : ℝ} (hΘ : Θ ≤ 0)
    (y : Y) : tikhonovReconstructor K Θ y = 0 := by
  rw [tikhonovReconstructor_def]; split_ifs with h
  · exact absurd hΘ (not_le.mpr h)
  · rfl

@[simp, grind =]
theorem tikhonovReconstructor_zero_data (K : EuclideanSpace ℝ P →L[ℝ] Y) (Θ : ℝ) :
    tikhonovReconstructor K Θ 0 = 0 := by
  by_cases hΘ : 0 < Θ
  · simp [tikhonovReconstructor_of_pos K hΘ]
  · simp [tikhonovReconstructor_of_nonpos K (not_lt.mp hΘ)]

/-- Continuity of the Tikhonov reconstructor $y \mapsto \Psi_\Theta(y)$ on $Y$. -/
theorem continuous_tikhonovReconstructor (K : EuclideanSpace ℝ P →L[ℝ] Y) (Θ : ℝ) :
    Continuous (tikhonovReconstructor K Θ) := by
  by_cases hΘ : 0 < Θ
  · have hfn : tikhonovReconstructor K Θ = K.tikhonovOp hΘ := by
      ext y p; rw [tikhonovReconstructor_of_pos K hΘ]
    rw [hfn]; exact (K.tikhonovOp hΘ).continuous
  · have hfn : tikhonovReconstructor K Θ = fun _ ↦ 0 := by
      ext y p; rw [tikhonovReconstructor_of_nonpos K (not_lt.mp hΘ)]
    rw [hfn]; exact continuous_const

/-- Morozov discrepancy parameter choice rule $\Theta(\delta, y^\delta) =
\mathrm{discrepancyParam}_K(\tau \delta, y^\delta)$. -/
noncomputable def morozovRule (K : EuclideanSpace ℝ P →L[ℝ] Y) (τ δ : ℝ) (y_δ : Y) : ℝ :=
  K.discrepancyParam (τ * δ) y_δ

theorem morozovRule_def (K : EuclideanSpace ℝ P →L[ℝ] Y) (τ : ℝ) :
    morozovRule K τ = fun δ y_δ ↦ K.discrepancyParam (τ * δ) y_δ := by rfl

@[simp, grind =]
theorem morozovRule_apply (K : EuclideanSpace ℝ P →L[ℝ] Y) (τ δ : ℝ) (y_δ : Y) :
    morozovRule K τ δ y_δ = K.discrepancyParam (τ * δ) y_δ := by rfl

/-- Parameter-perturbation bound (Term $\mathbf{I}$) for `tikhonovReconstructor`. -/
theorem norm_tikhonovReconstructor_sub_same_data_le (K : EuclideanSpace ℝ P →L[ℝ] Y) {Θ_k Θ : ℝ}
    (hΘ_k : 0 < Θ_k) (hΘ : 0 < Θ) (y_k : Y) :
    ‖tikhonovReconstructor K Θ_k y_k - tikhonovReconstructor K Θ y_k‖ ≤
      |Θ - Θ_k| / (2 * Θ_k * Real.sqrt Θ) * ‖y_k‖ := by
  rw [tikhonovReconstructor_of_pos K hΘ_k, tikhonovReconstructor_of_pos K hΘ]
  exact K.norm_tikhonovOp_sub_tikhonovOp_same_data_le hΘ_k hΘ y_k

/-- Data-perturbation bound (Term $\mathbf{II}$) for `tikhonovReconstructor`. -/
theorem norm_tikhonovReconstructor_sub_same_param_le (K : EuclideanSpace ℝ P →L[ℝ] Y) {Θ : ℝ}
    (hΘ : 0 < Θ) (y_k y_δ : Y) :
    ‖tikhonovReconstructor K Θ y_k - tikhonovReconstructor K Θ y_δ‖ ≤
      (2 * Real.sqrt Θ)⁻¹ * ‖y_δ - y_k‖ := by
  rw [tikhonovReconstructor_of_pos K hΘ, tikhonovReconstructor_of_pos K hΘ, ← map_sub,
    norm_sub_rev y_δ y_k]
  exact K.norm_tikhonovOp_apply_le hΘ (y_k - y_δ)

/-- Two-term resolvent perturbation bound for `tikhonovReconstructor`. -/
theorem norm_tikhonovReconstructor_sub_le (K : EuclideanSpace ℝ P →L[ℝ] Y) {Θ_k Θ : ℝ}
    (hΘ_k : 0 < Θ_k) (hΘ : 0 < Θ) (y_k y_δ : Y) :
    ‖tikhonovReconstructor K Θ_k y_k - tikhonovReconstructor K Θ y_δ‖ ≤
      |Θ - Θ_k| / (2 * Θ_k * Real.sqrt Θ) * ‖y_k‖ + (2 * Real.sqrt Θ)⁻¹ * ‖y_δ - y_k‖ := by
  calc ‖tikhonovReconstructor K Θ_k y_k - tikhonovReconstructor K Θ y_δ‖
      = ‖(tikhonovReconstructor K Θ_k y_k - tikhonovReconstructor K Θ y_k) +
          (tikhonovReconstructor K Θ y_k - tikhonovReconstructor K Θ y_δ)‖ := by abel_nf
    _ ≤ ‖tikhonovReconstructor K Θ_k y_k - tikhonovReconstructor K Θ y_k‖ +
          ‖tikhonovReconstructor K Θ y_k - tikhonovReconstructor K Θ y_δ‖ := norm_add_le _ _
    _ ≤ |Θ - Θ_k| / (2 * Θ_k * Real.sqrt Θ) * ‖y_k‖ + (2 * Real.sqrt Θ)⁻¹ * ‖y_δ - y_k‖ :=
        add_le_add (norm_tikhonovReconstructor_sub_same_data_le K hΘ_k hΘ y_k)
          (norm_tikhonovReconstructor_sub_same_param_le K hΘ y_k y_δ)

/-- Standard Tikhonov regularization with Morozov's discrepancy principle satisfies
$\Theta(\delta, y^\delta) > 0$ and `PsiStability` whenever
$\|P_{(\mathrm{range}\,K)^\perp} y^\delta\| < \tau \delta < \|y^\delta\|$. -/
theorem example_Tikhonov_stability (K : EuclideanSpace ℝ P →L[ℝ] Y) {τ δ : ℝ} {y_δ : Y}
    (hlo : ‖(LinearMap.range (K : EuclideanSpace ℝ P →ₗ[ℝ] Y))ᗮ.starProjection y_δ‖ < τ * δ)
    (hhi : τ * δ < ‖y_δ‖) :
    0 < morozovRule K τ δ y_δ ∧
      PsiStability (tikhonovReconstructor K) (morozovRule K τ) δ y_δ := by
  have hΘ : 0 < morozovRule K τ δ y_δ := by
    rw [morozovRule_apply]; exact K.discrepancyParam_pos hlo hhi
  refine ⟨hΘ, ?_⟩
  rw [psiStability_iff]; intro δ_seq y_seq hδ_seq hy_seq
  have hr_seq : Tendsto (fun k ↦ τ * δ_seq k) atTop (𝓝 (τ * δ)) := hδ_seq.const_mul τ
  have hΘ_lim : Tendsto (fun k ↦ morozovRule K τ (δ_seq k) (y_seq k)) atTop
      (𝓝 (morozovRule K τ δ y_δ)) := by
    simpa only [morozovRule_apply] using K.tendsto_discrepancyParam hr_seq hy_seq hlo hhi
  refine ⟨hΘ_lim, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set Θ := morozovRule K τ δ y_δ
  set Θ_seq := fun k ↦ morozovRule K τ (δ_seq k) (y_seq k)
  have hev_pos : ∀ᶠ k in atTop, 0 < Θ_seq k := hΘ_lim.eventually (Ioi_mem_nhds hΘ)
  have hden_ne : 2 * Θ * Real.sqrt Θ ≠ 0 := by positivity
  have hterm1 : Tendsto
      (fun k ↦ |Θ - Θ_seq k| / (2 * Θ_seq k * Real.sqrt Θ) * ‖y_seq k‖) atTop (𝓝 0) := by
    have habs : Tendsto (fun k ↦ |Θ - Θ_seq k|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using ((tendsto_const_nhds (x := Θ)).sub hΘ_lim).abs
    have hden : Tendsto (fun k ↦ 2 * Θ_seq k * Real.sqrt Θ) atTop (𝓝 (2 * Θ * Real.sqrt Θ)) :=
      (hΘ_lim.const_mul 2).mul_const (Real.sqrt Θ)
    simpa only [Pi.div_apply, zero_div, zero_mul] using (habs.div hden hden_ne).mul hy_seq.norm
  have hterm2 : Tendsto (fun k ↦ (2 * Real.sqrt Θ)⁻¹ * ‖y_δ - y_seq k‖) atTop (𝓝 0) := by
    have hyn : Tendsto (fun k ↦ ‖y_δ - y_seq k‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := y_δ)).sub hy_seq).norm
    simpa only [mul_zero] using hyn.const_mul (2 * Real.sqrt Θ)⁻¹
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hterm1.add hterm2)
  filter_upwards [hev_pos] with k hk
  simp only [reconstructorAt_apply]
  exact norm_tikhonovReconstructor_sub_le K hk hΘ (y_seq k) y_δ

/-- Under `ExistenceHypothesis K y`, $\tau > 1$, $\delta > 0$, $\|y^\delta - y\| \le \delta$, and
$\tau \delta < \|y^\delta\|$, Morozov-discrepancy Tikhonov regularization satisfies
$\Theta(\delta, y^\delta) > 0$ and `PsiStability`. -/
theorem example_Tikhonov_stability_of_existence (K : EuclideanSpace ℝ P →L[ℝ] Y)
    {τ δ : ℝ} {y y_δ : Y} (hex : ExistenceHypothesis K y) (hτ : 1 < τ) (hδ : 0 < δ)
    (hnoise : ‖y_δ - y‖ ≤ δ) (hhi : τ * δ < ‖y_δ‖) :
    0 < morozovRule K τ δ y_δ ∧
      PsiStability (tikhonovReconstructor K) (morozovRule K τ) δ y_δ := by
  have hy_mem : y ∈ LinearMap.range (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) := by
    rw [existenceHypothesis_iff] at hex; obtain ⟨x_gt, rfl⟩ := hex; exact ⟨x_gt, rfl⟩
  set R_orth := (LinearMap.range (K : EuclideanSpace ℝ P →ₗ[ℝ] Y))ᗮ
  have hproj_y : R_orth.starProjection y = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hy_mem
  have hlo : ‖R_orth.starProjection y_δ‖ < τ * δ := by
    calc ‖R_orth.starProjection y_δ‖
        = ‖R_orth.starProjection (y_δ - y)‖ := by rw [map_sub, hproj_y, sub_zero]
      _ ≤ ‖y_δ - y‖ := R_orth.norm_starProjection_apply_le _
      _ ≤ δ := hnoise
      _ < τ * δ := by nlinarith
  exact example_Tikhonov_stability K hlo hhi

/-- Quantitative error bound for `tikhonovReconstructor` under Morozov's discrepancy principle
when $(\tau + 1)\delta < \|y\|$ and $\|y^\delta - y\| \le \delta$. -/
theorem norm_tikhonovReconstructor_morozovRule_sub_moorePenroseSol_le
    (K : EuclideanSpace ℝ P →L[ℝ] Y) {τ δ : ℝ} {y y_δ : Y}
    (hex : ExistenceHypothesis K y) (hτ : 1 < τ) (hδ : 0 < δ) (hsmall : (τ + 1) * δ < ‖y‖)
    (hnoise : ‖y_δ - y‖ ≤ δ) :
    0 < morozovRule K τ δ y_δ ∧
      ‖reconstructorAt (tikhonovReconstructor K) (morozovRule K τ) δ y_δ -
          moorePenroseSol K y‖ ≤
        ‖K.moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖ * (τ + 1) * δ := by
  have hy_mem : y ∈ LinearMap.range (K : EuclideanSpace ℝ P →ₗ[ℝ] Y) := by
    rw [existenceHypothesis_iff] at hex; obtain ⟨x_gt, rfl⟩ := hex; exact ⟨x_gt, rfl⟩
  have htri : ‖y‖ ≤ ‖y_δ - y‖ + ‖y_δ‖ := by
    calc ‖y‖ = ‖(y - y_δ) + y_δ‖ := by abel_nf
      _ ≤ ‖y - y_δ‖ + ‖y_δ‖ := norm_add_le _ _
      _ = ‖y_δ - y‖ + ‖y_δ‖ := by rw [norm_sub_rev]
  have hhi : τ * δ < ‖y_δ‖ := by linarith
  obtain ⟨hpos, hbound⟩ := K.norm_tikhonovOp_discrepancyParam_sub_moorePenrose_le
    (Submodule.isClosed_of_finiteDimensional _) hτ hy_mem hδ hnoise hhi
  refine ⟨by simpa only [morozovRule_apply] using hpos, ?_⟩
  simpa only [reconstructorAt_apply, morozovRule_apply, tikhonovReconstructor_of_pos K hpos,
    moorePenroseSol_apply] using hbound

/-- Under `ExistenceHypothesis K y` and $\tau > 1$, standard Tikhonov regularization with
Morozov's discrepancy principle satisfies `PsiConvergence` towards $K^\dagger y$. -/
theorem example_Tikhonov_convergence (K : EuclideanSpace ℝ P →L[ℝ] Y) {τ : ℝ} {y : Y}
    (hτ : 1 < τ) (hex : ExistenceHypothesis K y) :
    PsiConvergence (tikhonovReconstructor K) (morozovRule K τ) y (moorePenroseSol K y) := by
  by_cases hy : y = 0
  · subst hy; rw [psiConvergence_iff]; intro ε hε
    refine ⟨1, one_pos, fun δ hδ_pos _ y_δ hy_δ ↦ ?_⟩
    rw [sub_zero] at hy_δ
    have hnot_hi : ¬ (τ * δ < ‖y_δ‖) := not_lt.mpr (by nlinarith)
    have hnot_mem : ¬ (‖(LinearMap.range (K : EuclideanSpace ℝ P →ₗ[ℝ] Y))ᗮ.starProjection y_δ‖ <
        τ * δ ∧ τ * δ < ‖y_δ‖) := fun h ↦ hnot_hi h.2
    have hparam_zero : K.discrepancyParam (τ * δ) y_δ = 0 :=
      K.discrepancyParam_eq_zero_of_not_mem hnot_mem
    simp only [reconstructorAt_apply, morozovRule_apply, hparam_zero,
      tikhonovReconstructor_of_nonpos K le_rfl, moorePenroseSol_zero, sub_self, norm_zero, hε]
  · rw [psiConvergence_iff]; intro ε hε
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hτ1_pos : 0 < τ + 1 := by linarith
    set M := ‖K.moorePenrose (Submodule.isClosed_of_finiteDimensional _)‖
    have hC_pos : 0 < (M + 1) * (τ + 1) := by positivity
    refine ⟨min (‖y‖ / (2 * (τ + 1))) (ε / ((M + 1) * (τ + 1))),
      lt_min (div_pos hy_pos (by positivity)) (div_pos hε hC_pos), ?_⟩
    intro δ hδ_pos hδ_le y_δ hy_δ
    have hδ_small : (τ + 1) * δ < ‖y‖ := by
      have h1 : δ ≤ ‖y‖ / (2 * (τ + 1)) := hδ_le.trans (min_le_left _ _)
      have h2 : (τ + 1) * δ ≤ (τ + 1) * (‖y‖ / (2 * (τ + 1))) :=
        mul_le_mul_of_nonneg_left h1 hτ1_pos.le
      have h3 : (τ + 1) * (‖y‖ / (2 * (τ + 1))) = ‖y‖ / 2 := by field_simp [hτ1_pos.ne']
      linarith
    obtain ⟨_, hbound⟩ := norm_tikhonovReconstructor_morozovRule_sub_moorePenroseSol_le K hex hτ
      hδ_pos hδ_small hy_δ
    have hδ_eps : δ ≤ ε / ((M + 1) * (τ + 1)) := hδ_le.trans (min_le_right _ _)
    calc ‖reconstructorAt (tikhonovReconstructor K) (morozovRule K τ) δ y_δ -
            moorePenroseSol K y‖
        ≤ M * (τ + 1) * δ := hbound
      _ < (M + 1) * (τ + 1) * δ := by nlinarith
      _ ≤ (M + 1) * (τ + 1) * (ε / ((M + 1) * (τ + 1))) := by gcongr
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Under `ExistenceHypothesis K y` and $\tau > 1$, standard Tikhonov regularization with
Morozov's discrepancy principle is a convergent Engl–Hanke–Neubauer regularization operator at
$x_0 = K^\dagger y$. -/
theorem example_Tikhonov_isRegularizationOperator (K : EuclideanSpace ℝ P →L[ℝ] Y) {τ : ℝ} {y : Y}
    (hτ : 1 < τ) (hex : ExistenceHypothesis K y) :
    IsRegularizationOperator (tikhonovReconstructor K) (morozovRule K τ) K
      (moorePenroseSol K y) := by
  rw [isRegularizationOperator_iff_psiConvergence, apply_moorePenroseSol_of_existence hex]
  exact example_Tikhonov_convergence K hτ hex

end TikhonovDiscrepancy

end Papers.arxiv_2312_16936
