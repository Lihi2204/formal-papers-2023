module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden, Luis Bravo, Anindya Ghoshal,
Robert M. Kirby, and George Em Karniadakis, "Deep neural operators can serve as accurate surrogates
for shape optimization: A case study for airfoils", arXiv:2302.00807 (v1),
https://arxiv.org/abs/2302.00807v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2302_00807.Defs
public import Papers.arxiv_2302_00807.Geometry
public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.C1Approximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# DeepONet Architecture, Airfoil Surrogates, Universal Approximation, and Generalization Metrics

Formalization of the DeepONet neural operator architecture, `NURBS-DeepONet` and
`Parameter-DeepONet` instantiations, global $C^\infty$ spatial and parametric smoothness,
universal operator approximation on $\Omega_T = [-1, 6] \times [-1, 1]$, and relative $L^2$
generalization error metrics from Khemraj Shukla, Vivek Oommen, Ahmad Peyvan, Michael Penwarden,
Luis Bravo, Anindya Ghoshal, Robert M. Kirby, and George Em Karniadakis, *Deep neural operators
can serve as accurate surrogates for shape optimization: A case study for airfoils*
(`arXiv:2302.00807v1`, Section 2.2.1–2.2.2 and Section 3.1).

## Source correspondence
* `introduction.tex` (lines 6–15, ) and `methodology.tex`
  (lines 102–110, Eq. (6)): `FourFieldDeepONet.evalPressure`, `FourFieldDeepONet.evalXVel`,
  `FourFieldDeepONet.evalYVel`, `FourFieldDeepONet.evalDensity`, `FourFieldDeepONet.paramCount`.
* `methodology.tex` (lines 110–126, ): `makeTwoHiddenANN`,
  `nurbsBranchANN`, `paramBranchANN`, `airfoilTrunkANN`, `nurbsDeepONet`, `paramDeepONet`,
  parameter counts (`18250`, `15450`, `33700`, `30900`, `134800`, `123600`), `adamLearningRate_pos`.
* `methodology.tex` (lines 144–149, Eq. `\ref{eq:ad}`): `contDiff_deeponet_spatial_tanh`,
  `contDiff_deeponet_param_tanh`, `contDiff_deeponet_uncurry_tanh`, `contDiff_fourField_tanh`.
* `methodology.tex` (lines 48–56, 104–110, , ):
  `exists_trainingSubdomain_tanh_deeponet_approx`, `exists_fourField_vector_deeponet_approx`,
  `exists_fourField_tanh_deeponet_approx`, `exists_direct_fourField_tanh_deeponet_approx`,
  `designBoxVec`, `isCompact_designBoxVec`, `exists_parameterDeepONet_approx`,
  `exists_nurbsDeepONet_approx`, `exists_nurbsDeepONet_approx_ge50`.
* `results.tex` (lines 3–20, ): `meanEnsembleRelativeL2Error`,
  `meanEnsembleRelativeL2Error_lt_of_pointwise`, `FourFieldDeepONet.ensembleRelativeL2Errors`,
  `FourFieldDeepONet.flattenedRelativeL2Errors`, `table_deeponet_results_summary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00807

/-! ### 1. Four-Field DeepONet Surrogate Evaluation and Parameter Count -/

namespace FourFieldDeepONet

variable {branchInDim latentDim : ℕ} (M : FourFieldDeepONet branchInDim latentDim)

/-- Predicted pressure field $\mathcal{G}^p(\xi)(x)$ evaluated with `Real.tanh`. -/
@[expose] noncomputable def evalPressure (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M.pressure.evalScalar Real.tanh ξ x
lemma evalPressure_def (ξ : Fin branchInDim → ℝ) :
    M.evalPressure ξ = fun x ↦ M.pressure.evalScalar Real.tanh ξ x := rfl
@[simp, grind =] lemma evalPressure_apply (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : M.evalPressure ξ x = M.pressure.evalScalar Real.tanh ξ x := rfl
/-- Predicted $x$-velocity field $\mathcal{G}^u(\xi)(x)$ evaluated with `Real.tanh`. -/
@[expose] noncomputable def evalXVel (ξ : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M.xVel.evalScalar Real.tanh ξ x
lemma evalXVel_def (ξ : Fin branchInDim → ℝ) :
    M.evalXVel ξ = fun x ↦ M.xVel.evalScalar Real.tanh ξ x := rfl
@[simp, grind =] lemma evalXVel_apply (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : M.evalXVel ξ x = M.xVel.evalScalar Real.tanh ξ x := rfl
/-- Predicted $y$-velocity field $\mathcal{G}^v(\xi)(x)$ evaluated with `Real.tanh`. -/
@[expose] noncomputable def evalYVel (ξ : Fin branchInDim → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M.yVel.evalScalar Real.tanh ξ x
lemma evalYVel_def (ξ : Fin branchInDim → ℝ) :
    M.evalYVel ξ = fun x ↦ M.yVel.evalScalar Real.tanh ξ x := rfl
@[simp, grind =] lemma evalYVel_apply (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : M.evalYVel ξ x = M.yVel.evalScalar Real.tanh ξ x := rfl
/-- Predicted density field $\mathcal{G}^\rho(\xi)(x)$ evaluated with `Real.tanh`. -/
@[expose] noncomputable def evalDensity (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  M.density.evalScalar Real.tanh ξ x
lemma evalDensity_def (ξ : Fin branchInDim → ℝ) :
    M.evalDensity ξ = fun x ↦ M.density.evalScalar Real.tanh ξ x := rfl
@[simp, grind =] lemma evalDensity_apply (ξ : Fin branchInDim → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : M.evalDensity ξ x = M.density.evalScalar Real.tanh ξ x := rfl
/-- Total trainable parameter count across all four field `DeepONet` surrogates. -/
@[expose] def paramCount : ℕ :=
  M.pressure.paramCount + M.xVel.paramCount + M.yVel.paramCount + M.density.paramCount
lemma paramCount_def : M.paramCount =
    M.pressure.paramCount + M.xVel.paramCount + M.yVel.paramCount + M.density.paramCount := rfl
@[simp, grind =] lemma paramCount_eq : M.paramCount =
    M.pressure.paramCount + M.xVel.paramCount + M.yVel.paramCount + M.density.paramCount := rfl

end FourFieldDeepONet

/-! ### 2. NURBS-DeepONet & Parameter-DeepONet Architectures, Parameter Counts, and Witnesses -/

section ArchitecturesAndWitnesses

open NeuralNetwork (AffineLayer ANN ANNChain)

/-- Two-hidden-layer feedforward `NeuralNetwork.ANN` with layer widths `[dIn, h₁, h₂, dOut]`. -/
def makeTwoHiddenANN (dIn h₁ h₂ dOut : ℕ)
    (L₁ : AffineLayer dIn h₁) (L₂ : AffineLayer h₁ h₂) (L₃ : AffineLayer h₂ dOut) : ANN :=
  ⟨dIn, dOut, ANNChain.cons L₁ (ANNChain.cons L₂ (ANNChain.single L₃))⟩
/-- Positive-dimension characterization for `[dIn, h₁, h₂, dOut]`. -/
theorem hasPosDims_makeTwoHiddenANN_iff (dIn h₁ h₂ dOut : ℕ) (L₁ : AffineLayer dIn h₁)
    (L₂ : AffineLayer h₁ h₂) (L₃ : AffineLayer h₂ dOut) :
    (makeTwoHiddenANN dIn h₁ h₂ dOut L₁ L₂ L₃).HasPosDims ↔
      0 < dIn ∧ 0 < h₁ ∧ 0 < h₂ ∧ 0 < dOut := by simp [makeTwoHiddenANN]
/-- Branch network `[30, 100, 100, 50]` for `NURBS-DeepONet`. -/
def nurbsBranchANN (L₁ : AffineLayer 30 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : ANN := makeTwoHiddenANN 30 100 100 50 L₁ L₂ L₃
/-- Branch network `[2, 100, 100, 50]` for `Parameter-DeepONet`. -/
def paramBranchANN (L₁ : AffineLayer 2 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : ANN := makeTwoHiddenANN 2 100 100 50 L₁ L₂ L₃
/-- Trunk network `[2, 100, 100, 50]` shared by `NURBS-DeepONet` and `Parameter-DeepONet`. -/
def airfoilTrunkANN (L₁ : AffineLayer 2 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : ANN := makeTwoHiddenANN 2 100 100 50 L₁ L₂ L₃
/-- `NURBS-DeepONet` instantiation (`DeepOperator.DeepONet 30 2 1 50`, `Table table:hyperp`). -/
def nurbsDeepONet (b₁ : AffineLayer 30 100) (b₂ : AffineLayer 100 100) (b₃ : AffineLayer 100 50)
    (t₁ : AffineLayer 2 100) (t₂ : AffineLayer 100 100) (t₃ : AffineLayer 100 50) :
    DeepOperator.DeepONet 30 2 1 50 where
  branch := nurbsBranchANN b₁ b₂ b₃; trunk := airfoilTrunkANN t₁ t₂ t₃
  branch_inDim := rfl; trunk_inDim := rfl; branch_outDim := rfl; trunk_outDim := rfl
/-- `Parameter-DeepONet` instantiation (`DeepOperator.DeepONet 2 2 1 50`, `Table table:hyperp`). -/
def paramDeepONet (b₁ : AffineLayer 2 100) (b₂ : AffineLayer 100 100) (b₃ : AffineLayer 100 50)
    (t₁ : AffineLayer 2 100) (t₂ : AffineLayer 100 100) (t₃ : AffineLayer 100 50) :
    DeepOperator.DeepONet 2 2 1 50 where
  branch := paramBranchANN b₁ b₂ b₃; trunk := airfoilTrunkANN t₁ t₂ t₃
  branch_inDim := rfl; trunk_inDim := rfl; branch_outDim := rfl; trunk_outDim := rfl

@[simp] theorem paramCount_nurbsBranch (L₁ : AffineLayer 30 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : (nurbsBranchANN L₁ L₂ L₃).paramCount = 18250 := by
  have h := DeepOperator.paramCount_eq_of_hiddenDim_replicate
    (Φ := nurbsBranchANN L₁ L₂ L₃) (width := 100) (h := 1) rfl
  change _ = 100 * (30 + 1) + 1 * (100 * (100 + 1)) + 50 * (100 + 1) at h; omega
@[simp] theorem paramCount_paramBranch (L₁ : AffineLayer 2 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : (paramBranchANN L₁ L₂ L₃).paramCount = 15450 := by
  have h := DeepOperator.paramCount_eq_of_hiddenDim_replicate
    (Φ := paramBranchANN L₁ L₂ L₃) (width := 100) (h := 1) rfl
  change _ = 100 * (2 + 1) + 1 * (100 * (100 + 1)) + 50 * (100 + 1) at h; omega
@[simp] theorem paramCount_trunk (L₁ : AffineLayer 2 100) (L₂ : AffineLayer 100 100)
    (L₃ : AffineLayer 100 50) : (airfoilTrunkANN L₁ L₂ L₃).paramCount = 15450 := by
  have h := DeepOperator.paramCount_eq_of_hiddenDim_replicate
    (Φ := airfoilTrunkANN L₁ L₂ L₃) (width := 100) (h := 1) rfl
  change _ = 100 * (2 + 1) + 1 * (100 * (100 + 1)) + 50 * (100 + 1) at h; omega
/-- Trainable parameter count `33700` of a single `nurbsDeepONet` model. -/
theorem paramCount_nurbsDeepONet (b₁ : AffineLayer 30 100) (b₂ : AffineLayer 100 100)
    (b₃ : AffineLayer 100 50) (t₁ : AffineLayer 2 100) (t₂ : AffineLayer 100 100)
    (t₃ : AffineLayer 100 50) : (nurbsDeepONet b₁ b₂ b₃ t₁ t₂ t₃).paramCount = 33700 := by
  have h := (nurbsDeepONet b₁ b₂ b₃ t₁ t₂ t₃).paramCount_of_hiddenDim_replicate
    (w_b := 100) (h_b := 1) (w_t := 100) (h_t := 1) rfl rfl; norm_num at h; exact h
/-- Trainable parameter count `30900` of a single `paramDeepONet` model. -/
theorem paramCount_paramDeepONet (b₁ : AffineLayer 2 100) (b₂ : AffineLayer 100 100)
    (b₃ : AffineLayer 100 50) (t₁ : AffineLayer 2 100) (t₂ : AffineLayer 100 100)
    (t₃ : AffineLayer 100 50) : (paramDeepONet b₁ b₂ b₃ t₁ t₂ t₃).paramCount = 30900 := by
  have h := (paramDeepONet b₁ b₂ b₃ t₁ t₂ t₃).paramCount_of_hiddenDim_replicate
    (w_b := 100) (h_b := 1) (w_t := 100) (h_t := 1) rfl rfl; norm_num at h; exact h
/-- Total trainable parameter count `4 * 33700 = 134800` across a four-field `NURBS-DeepONet`. -/
theorem totalParamCount_fourField_nurbs (M : FourFieldDeepONet 30 50)
    (hp : M.pressure.paramCount = 33700) (hu : M.xVel.paramCount = 33700)
    (hv : M.yVel.paramCount = 33700) (hρ : M.density.paramCount = 33700) :
    M.paramCount = 134800 := by rw [FourFieldDeepONet.paramCount_eq, hp, hu, hv, hρ]
/-- Total trainable parameter count `4 * 30900 = 123600` across four-field `Parameter-DeepONet`. -/
theorem totalParamCount_fourField_param (M : FourFieldDeepONet 2 50)
    (hp : M.pressure.paramCount = 30900) (hu : M.xVel.paramCount = 30900)
    (hv : M.yVel.paramCount = 30900) (hρ : M.density.paramCount = 30900) :
    M.paramCount = 123600 := by rw [FourFieldDeepONet.paramCount_eq, hp, hu, hv, hρ]
private lemma adamLearningRate_eq : adamLearningRate = 1e-4 := rfl
/-- Strict positivity of the Adam learning rate `1.00E-04` (`Table table:hyperp`). -/
theorem adamLearningRate_pos : 0 < adamLearningRate := by rw [adamLearningRate_eq]; norm_num

/-! #### Concrete Non-Degenerate Weight/Bias Witnesses -/

/-- Diagonal-scaled affine layer with weight `scale` on `(i : ℕ) = (j : ℕ)` and zero bias. -/
def sampleDiagLayer (m n : ℕ) (scale : ℝ) : AffineLayer m n where
  weight := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then scale else 0; bias := fun _ ↦ 0
private lemma sampleDiagLayer_eval {m n : ℕ} (scale : ℝ) (x : Fin m → ℝ) (i : Fin n) :
    (sampleDiagLayer m n scale).eval x i =
      if hi : (i : ℕ) < m then scale * x ⟨i.1, hi⟩ else 0 := by
  rw [AffineLayer.eval_apply, sampleDiagLayer, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, add_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin m)]
    · simp
    · intro j _ hj; simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hi (h ▸ j.2)]
/-- Two-hidden-layer `[dBranch, 100, 100, 50]` / `[2, 100, 100, 50]` diagonal-scaled
`DeepOperator.DeepONet` witness parameterized by branch input dimension `dBranch` and scale. -/
def scaledTwoHiddenDeepONet (dBranch : ℕ) (scale : ℝ) : DeepOperator.DeepONet dBranch 2 1 50 where
  branch := makeTwoHiddenANN dBranch 100 100 50
    (sampleDiagLayer dBranch 100 1) (sampleDiagLayer 100 100 1) (sampleDiagLayer 100 50 scale)
  trunk := airfoilTrunkANN
    (sampleDiagLayer 2 100 1) (sampleDiagLayer 100 100 1) (sampleDiagLayer 100 50 1)
  branch_inDim := rfl; trunk_inDim := rfl; branch_outDim := rfl; trunk_outDim := rfl
/-- Concrete non-degenerate `NURBS-DeepONet` witness (`DeepONet 30 2 1 50`). -/
def sampleNurbsDeepONet : DeepOperator.DeepONet 30 2 1 50 := scaledTwoHiddenDeepONet 30 1
/-- Concrete non-degenerate `Parameter-DeepONet` witness (`DeepONet 2 2 1 50`). -/
def sampleParamDeepONet : DeepOperator.DeepONet 2 2 1 50 := scaledTwoHiddenDeepONet 2 1
/-- Concrete non-degenerate four-field `NURBS-DeepONet` witness (`FourFieldDeepONet 30 50`). -/
def sampleFourFieldNurbsDeepONet : FourFieldDeepONet 30 50 :=
  ⟨scaledTwoHiddenDeepONet 30 1, scaledTwoHiddenDeepONet 30 2,
   scaledTwoHiddenDeepONet 30 3, scaledTwoHiddenDeepONet 30 4⟩
/-- Concrete non-degenerate four-field `Parameter-DeepONet` witness (`FourFieldDeepONet 2 50`). -/
def sampleFourFieldParamDeepONet : FourFieldDeepONet 2 50 :=
  ⟨scaledTwoHiddenDeepONet 2 1, scaledTwoHiddenDeepONet 2 2,
   scaledTwoHiddenDeepONet 2 3, scaledTwoHiddenDeepONet 2 4⟩
theorem sampleNurbsDeepONet_paramCount : sampleNurbsDeepONet.paramCount = 33700 :=
  paramCount_nurbsDeepONet _ _ _ _ _ _
theorem sampleParamDeepONet_paramCount : sampleParamDeepONet.paramCount = 30900 :=
  paramCount_paramDeepONet _ _ _ _ _ _
theorem sampleFourFieldNurbsDeepONet_paramCount :
    sampleFourFieldNurbsDeepONet.paramCount = 134800 := totalParamCount_fourField_nurbs _
  (paramCount_nurbsDeepONet _ _ _ _ _ _) (paramCount_nurbsDeepONet _ _ _ _ _ _)
  (paramCount_nurbsDeepONet _ _ _ _ _ _) (paramCount_nurbsDeepONet _ _ _ _ _ _)
theorem sampleFourFieldParamDeepONet_paramCount :
    sampleFourFieldParamDeepONet.paramCount = 123600 := totalParamCount_fourField_param _
  (paramCount_paramDeepONet _ _ _ _ _ _) (paramCount_paramDeepONet _ _ _ _ _ _)
  (paramCount_paramDeepONet _ _ _ _ _ _) (paramCount_paramDeepONet _ _ _ _ _ _)
private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (by linarith [Real.exp_strictMono (by linarith : -x < x)]) (Real.cosh_pos x)
private lemma twoHiddenDiag_realize_ones {dIn : ℕ} (scale : ℝ) (i : Fin 50) :
    (makeTwoHiddenANN dIn 100 100 50 (sampleDiagLayer dIn 100 1)
      (sampleDiagLayer 100 100 1) (sampleDiagLayer 100 50 scale)).realize
        Real.tanh (fun _ ↦ 1) i =
      if (i : ℕ) < dIn then scale * Real.tanh (Real.tanh 1) else 0 := by
  have hi100 : (i : ℕ) < 100 := Nat.lt_trans i.2 (by decide)
  dsimp only [makeTwoHiddenANN]
  rw [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_cons, ANNChain.realize_single,
    sampleDiagLayer_eval scale _ i, dite_eq_left_of_eq_true (eq_true hi100),
    NeuralNetwork.multidimAct_apply, sampleDiagLayer_eval 1 _ ⟨i.1, hi100⟩,
    dite_eq_left_of_eq_true (eq_true hi100), NeuralNetwork.multidimAct_apply,
    sampleDiagLayer_eval 1 _ ⟨i.1, hi100⟩]
  split_ifs with hid <;> simp
private lemma scaledTwoHiddenDeepONet_evalScalar_ones {dBranch : ℕ} (hd2 : 2 ≤ dBranch)
    (scale : ℝ) : (scaledTwoHiddenDeepONet dBranch scale).evalScalar Real.tanh
      (fun _ ↦ 1) (WithLp.toLp 2 (fun _ ↦ 1)) = 2 * scale * (Real.tanh (Real.tanh 1)) ^ 2 := by
  rw [DeepOperator.DeepONet.evalScalar_def]
  have hterm : ∀ k : Fin (1 * 50),
      (scaledTwoHiddenDeepONet dBranch scale).branchEval Real.tanh (fun _ ↦ 1) k *
        (scaledTwoHiddenDeepONet dBranch scale).trunkEval Real.tanh
          (WithLp.toLp 2 (fun _ ↦ 1)) k =
      (if (k : ℕ) < dBranch then scale * Real.tanh (Real.tanh 1) else 0) *
        (if (k : ℕ) < 2 then 1 * Real.tanh (Real.tanh 1) else 0) := fun k ↦ by
    have hbr : (scaledTwoHiddenDeepONet dBranch scale).branchEval Real.tanh (fun _ ↦ 1) k =
        if (k : ℕ) < dBranch then scale * Real.tanh (Real.tanh 1) else 0 := by
      rw [DeepOperator.DeepONet.branchEval_def, NeuralNetwork.ANN.realizeAt_apply]
      change (makeTwoHiddenANN dBranch 100 100 50 (sampleDiagLayer dBranch 100 1)
        (sampleDiagLayer 100 100 1) (sampleDiagLayer 100 50 scale)).realize
          Real.tanh (fun _ ↦ 1) k = _; exact twoHiddenDiag_realize_ones scale k
    have htr : (scaledTwoHiddenDeepONet dBranch scale).trunkEval Real.tanh
        (WithLp.toLp 2 (fun _ ↦ 1)) k =
        if (k : ℕ) < 2 then 1 * Real.tanh (Real.tanh 1) else 0 := by
      rw [DeepOperator.DeepONet.trunkEval_def, NeuralNetwork.ANN.realizeAt_apply]
      change (makeTwoHiddenANN 2 100 100 50 (sampleDiagLayer 2 100 1)
        (sampleDiagLayer 100 100 1) (sampleDiagLayer 100 50 1)).realize
          Real.tanh (fun _ ↦ 1) k = _; exact twoHiddenDiag_realize_ones 1 k
    rw [hbr, htr]
  simp_rw [hterm]
  have hfilt : Finset.univ.filter (fun k : Fin (1 * 50) ↦ (k : ℕ) < 2) =
      ({0, 1} : Finset (Fin (1 * 50))) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin (1 * 50) ↦ (k : ℕ) < 2)
    (fun k _ hne ↦ not_not.mp fun hnot ↦ hne (by simp only [hnot, ite_false, mul_zero])),
    hfilt, Finset.sum_pair (by decide)]
  obtain ⟨h0, h1⟩ : (0 : ℕ) < dBranch ∧ (1 : ℕ) < dBranch := by omega
  simp [h0, h1]; ring
private lemma scaledFourField_distinct {dBranch : ℕ} (hd2 : 2 ≤ dBranch) :
    let M : FourFieldDeepONet dBranch 50 :=
      ⟨scaledTwoHiddenDeepONet dBranch 1, scaledTwoHiddenDeepONet dBranch 2,
       scaledTwoHiddenDeepONet dBranch 3, scaledTwoHiddenDeepONet dBranch 4⟩
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let ξ₁ : Fin dBranch → ℝ := fun _ ↦ 1
    0 < M.evalPressure ξ₁ x₁ ∧ M.evalPressure ξ₁ x₁ < M.evalXVel ξ₁ x₁ ∧
      M.evalXVel ξ₁ x₁ < M.evalYVel ξ₁ x₁ ∧ M.evalYVel ξ₁ x₁ < M.evalDensity ξ₁ x₁ := by
  intro M x₁ ξ₁
  simp only [M, FourFieldDeepONet.evalPressure_apply, FourFieldDeepONet.evalXVel_apply,
    FourFieldDeepONet.evalYVel_apply, FourFieldDeepONet.evalDensity_apply, x₁, ξ₁,
    scaledTwoHiddenDeepONet_evalScalar_ones hd2]
  have ht2 : 0 < (Real.tanh (Real.tanh 1)) ^ 2 :=
    sq_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos zero_lt_one))
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Strictly positive unit-input `Real.tanh` output of `sampleNurbsDeepONet`. -/
theorem sampleNurbsDeepONet_eval_pos :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let ξ₁ : Fin 30 → ℝ := fun _ ↦ 1
    let D := sampleNurbsDeepONet
    0 < D.evalScalar Real.tanh ξ₁ x₁ := by
  intro x₁ ξ₁ D
  rw [show D = sampleNurbsDeepONet from rfl, sampleNurbsDeepONet,
    scaledTwoHiddenDeepONet_evalScalar_ones (by decide)]
  exact mul_pos (by norm_num) (sq_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos zero_lt_one)))
/-- Strictly positive unit-input `Real.tanh` output of `sampleParamDeepONet`. -/
theorem sampleParamDeepONet_eval_pos :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
    let ξ₁ : Fin 2 → ℝ := fun _ ↦ 1
    let D := sampleParamDeepONet
    0 < D.evalScalar Real.tanh ξ₁ x₁ := by
  intro x₁ ξ₁ D
  rw [show D = sampleParamDeepONet from rfl, sampleParamDeepONet,
    scaledTwoHiddenDeepONet_evalScalar_ones (by decide)]
  exact mul_pos (by norm_num) (sq_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos zero_lt_one)))
/-- Non-degeneracy witness for `sampleFourFieldNurbsDeepONet`: `0 < p < u < v < ρ`. -/
theorem sampleFourFieldNurbsDeepONet_distinct :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1); let ξ₁ : Fin 30 → ℝ := fun _ ↦ 1
    let M := sampleFourFieldNurbsDeepONet
    0 < M.evalPressure ξ₁ x₁ ∧ M.evalPressure ξ₁ x₁ < M.evalXVel ξ₁ x₁ ∧
      M.evalXVel ξ₁ x₁ < M.evalYVel ξ₁ x₁ ∧ M.evalYVel ξ₁ x₁ < M.evalDensity ξ₁ x₁ :=
  scaledFourField_distinct (by decide : 2 ≤ 30)
/-- Non-degeneracy witness for `sampleFourFieldParamDeepONet`: `0 < p < u < v < ρ`. -/
theorem sampleFourFieldParamDeepONet_distinct :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1); let ξ₁ : Fin 2 → ℝ := fun _ ↦ 1
    let M := sampleFourFieldParamDeepONet
    0 < M.evalPressure ξ₁ x₁ ∧ M.evalPressure ξ₁ x₁ < M.evalXVel ξ₁ x₁ ∧
      M.evalXVel ξ₁ x₁ < M.evalYVel ξ₁ x₁ ∧ M.evalYVel ξ₁ x₁ < M.evalDensity ξ₁ x₁ :=
  scaledFourField_distinct (by decide : 2 ≤ 2)

end ArchitecturesAndWitnesses

/-! ### 3. Global $C^\infty$ Spatial and Parametric Smoothness -/

section Smoothness

/-- Spatial $C^\infty$ smoothness of `x ↦ D.evalScalar Real.tanh ξ x`. -/
theorem contDiff_deeponet_spatial_tanh {branchInDim trunkInDim latentDim : ℕ}
    (D : DeepOperator.DeepONet branchInDim trunkInDim 1 latentDim) (ξ : Fin branchInDim → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ D.evalScalar Real.tanh ξ x) :=
  D.contDiff_evalScalar_tanh ξ
/-- Parametric $C^\infty$ smoothness of `ξ ↦ D.evalScalar Real.tanh ξ x`. -/
theorem contDiff_deeponet_param_tanh {branchInDim trunkInDim latentDim : ℕ}
    (D : DeepOperator.DeepONet branchInDim trunkInDim 1 latentDim)
    (x : EuclideanSpace ℝ (Fin trunkInDim)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun ξ ↦ D.evalScalar Real.tanh ξ x) := by
  rw [show (fun ξ ↦ D.evalScalar Real.tanh ξ x) = fun ξ ↦
      ∑ k : Fin (1 * latentDim), D.branchEval Real.tanh ξ k * D.trunkEval Real.tanh x k from
    funext fun ξ ↦ D.evalScalar_def Real.tanh ξ x]
  exact ContDiff.sum fun k _ ↦ ((contDiff_apply ℝ (fun _ : Fin (1 * latentDim) ↦ ℝ) k).comp
    (D.contDiff_branchEval NeuralNetwork.contDiff_tanh)).mul contDiff_const
/-- Joint $C^\infty$ smoothness of `(ξ, x) ↦ D.evalScalar Real.tanh ξ x`. -/
theorem contDiff_deeponet_uncurry_tanh {branchInDim trunkInDim latentDim : ℕ}
    (D : DeepOperator.DeepONet branchInDim trunkInDim 1 latentDim) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : (Fin branchInDim → ℝ) ×
      EuclideanSpace ℝ (Fin trunkInDim) ↦ D.evalScalar Real.tanh p.1 p.2) := by
  rw [show (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin trunkInDim) ↦
      D.evalScalar Real.tanh p.1 p.2) = fun p ↦ (D.eval Real.tanh p.1 p.2).ofLp 0 from
    funext fun p ↦ D.evalScalar_eq_eval_zero Real.tanh p.1 p.2]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((PiLp.contDiff_ofLp (p := 2)).comp (D.contDiff_eval_uncurry NeuralNetwork.contDiff_tanh))
/-- Global spatial and joint $C^\infty$ smoothness of all four fields `(p, u, v, ρ)` of a
`FourFieldDeepONet`. -/
theorem contDiff_fourField_tanh {branchInDim latentDim : ℕ}
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : Fin branchInDim → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ M.evalPressure ξ x) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ M.evalXVel ξ x) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ M.evalYVel ξ x) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ M.evalDensity ξ x) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin 2) ↦ M.evalPressure p.1 p.2) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin 2) ↦ M.evalXVel p.1 p.2) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin 2) ↦ M.evalYVel p.1 p.2) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin branchInDim → ℝ) × EuclideanSpace ℝ (Fin 2) ↦ M.evalDensity p.1 p.2) :=
  ⟨contDiff_deeponet_spatial_tanh M.pressure ξ, contDiff_deeponet_spatial_tanh M.xVel ξ,
   contDiff_deeponet_spatial_tanh M.yVel ξ, contDiff_deeponet_spatial_tanh M.density ξ,
   contDiff_deeponet_uncurry_tanh M.pressure, contDiff_deeponet_uncurry_tanh M.xVel,
   contDiff_deeponet_uncurry_tanh M.yVel, contDiff_deeponet_uncurry_tanh M.density⟩

end Smoothness

/-! ### 4. Universal Operator Approximation on `trainingSubdomain` -/

section UniversalApproximation

/-- **Scalar DeepONet Universal Approximation on `trainingSubdomain`** (`methodology.tex:104`). -/
theorem exists_trainingSubdomain_tanh_deeponet_approx
    {d_x : ℕ} {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {U : Set C(X, ℝ)} (hU : IsCompact U) (G : C(U, C(trainingSubdomain, ℝ))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x)) (D : DeepOperator.DeepONet m 2 1 p),
        (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (u : U) (y : trainingSubdomain),
          |G u y - D.evalScalar Real.tanh (DeepOperator.scalarSensorEncode sensors
            (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
              (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))) y.1| < ε :=
  DeepOperator.exists_deepONet_scalar_approx_compact hX hX_ne isCompact_trainingSubdomain hU G
    (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh hε
/-- **Four-Field Vector-Valued DeepONet Universal Approximation on `trainingSubdomain`**. -/
theorem exists_fourField_vector_deeponet_approx
    {d_x d_u : ℕ} {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    (G : C(U, C(trainingSubdomain, EuclideanSpace ℝ (Fin 4)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
        (D : DeepOperator.DeepONet (m * d_u) 2 4 p),
        (∀ j, sensors j ∈ X) ∧ D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (u : U) (y : trainingSubdomain),
          ‖G u y - D.eval Real.tanh (DeepOperator.sensorEncode sensors
            (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
              (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))) y.1‖ < ε :=
  DeepOperator.exists_deepONet_approx_compact hX hX_ne isCompact_trainingSubdomain hU G
    (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh hε
section
open NeuralNetwork (AffineLayer ANN ANNChain)
private def affineSliceOut {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ → Fin ℓ₀) (L : AffineLayer m ℓ₀) :
    AffineLayer m ℓ where
  weight := Matrix.of fun i j ↦ L.weight (κ i) j; bias := fun i ↦ L.bias (κ i)
private def chainSliceOut {ℓ₀ ℓ : ℕ} (κ : Fin ℓ → Fin ℓ₀) :
    {m : ℕ} → ANNChain m ℓ₀ → ANNChain m ℓ
  | _, .single L => .single (affineSliceOut κ L)
  | _, .cons h t => .cons h (chainSliceOut κ t)
private lemma length_chainSliceOut {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ → Fin ℓ₀) (c : ANNChain m ℓ₀) :
    (chainSliceOut κ c).length = c.length := by
  induction c with | single _ => rfl | cons _ _ ih => simp [chainSliceOut, ih]
private lemma realize_chainSliceOut {m ℓ₀ ℓ : ℕ} (κ : Fin ℓ → Fin ℓ₀) (c : ANNChain m ℓ₀)
    (a : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin ℓ) :
    (chainSliceOut κ c).realize a x i = c.realize a x (κ i) := by
  induction c with | single _ => rfl | cons _ _ ih => simp [chainSliceOut, ih]
private lemma realizeAt_chainSliceOut {m n n' : ℕ} (Φ : ANN) (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) (κ : Fin n' → Fin n) (a : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin n') :
    (ANN.mk m n' (chainSliceOut κ (Φ.chain.cast hin hout))).realizeAt a rfl rfl x i =
      Φ.realizeAt a hin hout x (κ i) := by
  simp only [ANN.realizeAt_apply, ANN.realize_mk, realize_chainSliceOut,
    ANNChain.realize_cast, NeuralNetwork.castVec_rfl, Fin.cast_refl, id_eq]; rfl
end
private def sliceCoordDeepONet {dBranch p : ℕ} (D : DeepOperator.DeepONet dBranch 2 4 p)
    (r : Fin 4) : DeepOperator.DeepONet dBranch 2 1 p :=
  let κ : Fin (1 * p) → Fin (4 * p) := fun q ↦ finProdFinEquiv (r, (finProdFinEquiv.symm q).2)
  { branch := ⟨dBranch, 1 * p,
      chainSliceOut κ (D.branch.chain.cast D.branch_inDim D.branch_outDim)⟩,
    trunk := ⟨2, 1 * p, chainSliceOut κ (D.trunk.chain.cast D.trunk_inDim D.trunk_outDim)⟩,
    branch_inDim := rfl, trunk_inDim := rfl, branch_outDim := rfl, trunk_outDim := rfl }
private lemma sliceCoordDeepONet_lengths {dBranch p : ℕ} (D : DeepOperator.DeepONet dBranch 2 4 p)
    (r : Fin 4) : (sliceCoordDeepONet D r).branch.length = D.branch.length ∧
      (sliceCoordDeepONet D r).trunk.length = D.trunk.length :=
  ⟨(length_chainSliceOut _ _).trans (NeuralNetwork.ANNChain.length_cast _ _ _),
   (length_chainSliceOut _ _).trans (NeuralNetwork.ANNChain.length_cast _ _ _)⟩
private lemma sliceCoordDeepONet_evalScalar {dBranch p : ℕ}
    (D : DeepOperator.DeepONet dBranch 2 4 p) (r : Fin 4)
    (g_enc : Fin dBranch → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (sliceCoordDeepONet D r).evalScalar Real.tanh g_enc x = D.eval Real.tanh g_enc x r := by
  rw [DeepOperator.DeepONet.evalScalar_def, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_one, DeepOperator.DeepONet.eval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (sliceCoordDeepONet D r).branchEval Real.tanh g_enc (finProdFinEquiv ((0 : Fin 1), j)) =
      D.branchEval Real.tanh g_enc (finProdFinEquiv (r, j)) := by
    rw [DeepOperator.DeepONet.branchEval_def, DeepOperator.DeepONet.branchEval_def]
    simpa [sliceCoordDeepONet] using realizeAt_chainSliceOut D.branch D.branch_inDim D.branch_outDim
      (fun q ↦ finProdFinEquiv (r, (finProdFinEquiv.symm q).2)) Real.tanh g_enc
      (finProdFinEquiv ((0 : Fin 1), j))
  have ht : (sliceCoordDeepONet D r).trunkEval Real.tanh x (finProdFinEquiv ((0 : Fin 1), j)) =
      D.trunkEval Real.tanh x (finProdFinEquiv (r, j)) := by
    rw [DeepOperator.DeepONet.trunkEval_def, DeepOperator.DeepONet.trunkEval_def]
    simpa [sliceCoordDeepONet] using realizeAt_chainSliceOut D.trunk D.trunk_inDim D.trunk_outDim
      (fun q ↦ finProdFinEquiv (r, (finProdFinEquiv.symm q).2)) Real.tanh x.ofLp
      (finProdFinEquiv ((0 : Fin 1), j))
  rw [hb, ht]
private def packFourFields {U : Type*} [TopologicalSpace U]
    (Gp Gu Gv Gρ : C(U, C(trainingSubdomain, ℝ))) :
    C(U, C(trainingSubdomain, EuclideanSpace ℝ (Fin 4))) :=
  have : CompactSpace trainingSubdomain := isCompact_iff_compactSpace.mp isCompact_trainingSubdomain
  let pack4 : (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4) := fun q ↦ !₂[q.1.1, q.1.2, q.2.1, q.2.2]
  have hpack4 : Continuous pack4 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin 4 ↦ by fin_cases i <;> fun_prop)
  ⟨fun u ↦ ⟨fun y ↦ pack4 ((Gp u y, Gu u y), (Gv u y, Gρ u y)),
    hpack4.comp (((Gp u).2.prodMk (Gu u).2).prodMk ((Gv u).2.prodMk (Gρ u).2))⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ (hpack4.comp
      (((ContinuousMap.continuous_uncurry_of_continuous Gp).prodMk
        (ContinuousMap.continuous_uncurry_of_continuous Gu)).prodMk
       ((ContinuousMap.continuous_uncurry_of_continuous Gv).prodMk
        (ContinuousMap.continuous_uncurry_of_continuous Gρ))))⟩
private lemma fourField_of_vector {d_b p : ℕ} {U : Type*} [TopologicalSpace U]
    (toEnc : U → Fin d_b → ℝ) (Gp Gu Gv Gρ : C(U, C(trainingSubdomain, ℝ)))
    (D : DeepOperator.DeepONet d_b 2 4 p) (hbr : D.branch.length = 2) (htr : D.trunk.length = 2)
    {ε : ℝ} (hD : ∀ (u : U) (y : trainingSubdomain),
      ‖packFourFields Gp Gu Gv Gρ u y - D.eval Real.tanh (toEnc u) y.1‖ < ε) :
    ∃ M : FourFieldDeepONet d_b p, M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧
      M.xVel.branch.length = 2 ∧ M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧
      M.yVel.trunk.length = 2 ∧ M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
      ∀ (u : U) (y : trainingSubdomain),
        |Gp u y - M.evalPressure (toEnc u) y.1| < ε ∧ |Gu u y - M.evalXVel (toEnc u) y.1| < ε ∧
        |Gv u y - M.evalYVel (toEnc u) y.1| < ε ∧ |Gρ u y - M.evalDensity (toEnc u) y.1| < ε := by
  have hlen : ∀ r : Fin 4,
      (sliceCoordDeepONet D r).branch.length = 2 ∧ (sliceCoordDeepONet D r).trunk.length = 2 :=
    fun r ↦ ⟨(sliceCoordDeepONet_lengths D r).1.trans hbr,
      (sliceCoordDeepONet_lengths D r).2.trans htr⟩
  refine ⟨⟨sliceCoordDeepONet D 0, sliceCoordDeepONet D 1, sliceCoordDeepONet D 2,
    sliceCoordDeepONet D 3⟩, (hlen 0).1, (hlen 0).2, (hlen 1).1, (hlen 1).2, (hlen 2).1,
    (hlen 2).2, (hlen 3).1, (hlen 3).2, fun u y ↦ ?_⟩
  have hc : ∀ r : Fin 4, |packFourFields Gp Gu Gv Gρ u y r -
      (sliceCoordDeepONet D r).evalScalar Real.tanh (toEnc u) y.1| < ε := fun r ↦ by
    rw [sliceCoordDeepONet_evalScalar]; exact (PiLp.norm_apply_le _ r).trans_lt (hD u y)
  exact ⟨hc 0, hc 1, hc 2, hc 3⟩
/-- **Simultaneous Four-Field `FourFieldDeepONet` Universal Approximation on `trainingSubdomain`**:
given continuous operators $G^p, G^u, G^v, G^\rho : C(U, C(\Omega_T, \mathbb{R}))$ on compact `U`
and tolerance `ε > 0`, there exist `mStar, pStar` (`50 ≤ pStar`) such that for all `m ≥ mStar`
and `p ≥ pStar`, there exist shared sensors in `X` and a single-hidden-layer
`FourFieldDeepONet m p` (`branch.length = 2`, `trunk.length = 2` for all four subnetworks)
uniformly approximating all four fields within `ε` on `U × trainingSubdomain`. -/
theorem exists_fourField_tanh_deeponet_approx
    {d_x : ℕ} {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {U : Set C(X, ℝ)} (hU : IsCompact U) (Gp Gu Gv Gρ : C(U, C(trainingSubdomain, ℝ))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 50 ≤ pStar ∧ ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x)) (M : FourFieldDeepONet m p),
        (∀ j, sensors j ∈ X) ∧ 50 ≤ p ∧
        M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧
        M.xVel.branch.length = 2 ∧ M.xVel.trunk.length = 2 ∧
        M.yVel.branch.length = 2 ∧ M.yVel.trunk.length = 2 ∧
        M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
        ∀ (u : U) (y : trainingSubdomain),
          let g_enc := DeepOperator.scalarSensorEncode sensors
            (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
              (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))
          |Gp u y - M.evalPressure g_enc y.1| < ε ∧ |Gu u y - M.evalXVel g_enc y.1| < ε ∧
          |Gv u y - M.evalYVel g_enc y.1| < ε ∧ |Gρ u y - M.evalDensity g_enc y.1| < ε := by
  have : CompactSpace trainingSubdomain := isCompact_iff_compactSpace.mp isCompact_trainingSubdomain
  let toVec : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
  let ofVec : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ v.ofLp 0
  have htoVec : Continuous toVec :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hofVec : Continuous ofVec := (continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)
  let liftU : C(X, ℝ) → C(X, EuclideanSpace ℝ (Fin 1)) := fun u ↦ ⟨toVec ∘ u, htoVec.comp u.2⟩
  let dropU : C(X, EuclideanSpace ℝ (Fin 1)) → C(X, ℝ) := fun u ↦ ⟨ofVec ∘ u, hofVec.comp u.2⟩
  have hdrop_lift : ∀ u : C(X, ℝ), dropU (liftU u) = u :=
    fun u ↦ by ext x; simp [dropU, liftU, ofVec, toVec]
  let U_vec : Set C(X, EuclideanSpace ℝ (Fin 1)) := liftU '' U
  have hmem_U : ∀ u : U_vec, dropU u.1 ∈ U := by rintro ⟨_, ⟨u, hu, rfl⟩⟩; rwa [hdrop_lift]
  let toU : C(U_vec, U) := ⟨fun u ↦ ⟨dropU u.1, hmem_U u⟩,
    ((ContinuousMap.continuous_postcomp ⟨ofVec, hofVec⟩).comp continuous_subtype_val).subtype_mk _⟩
  let G_vec := packFourFields (Gp.comp toU) (Gu.comp toU) (Gv.comp toU) (Gρ.comp toU)
  obtain ⟨mStar, p₀, happrox⟩ := exists_fourField_vector_deeponet_approx hX hX_ne
    (hU.image (ContinuousMap.continuous_postcomp ⟨toVec, htoVec⟩)) G_vec hε
  refine ⟨mStar, max 50 p₀, le_max_left 50 p₀, fun m p hm hp ↦ ?_⟩
  obtain ⟨sensors, D, hsens, hbr, htr, hD⟩ := happrox m p hm ((le_max_right 50 p₀).trans hp)
  let D' : DeepOperator.DeepONet m 2 4 p :=
    ⟨D.branch, D.trunk, D.branch_inDim.trans (Nat.mul_one m), D.trunk_inDim, D.branch_outDim,
      D.trunk_outDim⟩
  let toEnc : U → Fin m → ℝ := fun u ↦ DeepOperator.scalarSensorEncode sensors
    (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0))
  have hD' : ∀ (u : U) (y : trainingSubdomain),
      ‖packFourFields Gp Gu Gv Gρ u y - D'.eval Real.tanh (toEnc u) y.1‖ < ε := by
    intro u y; let u_vec : U_vec := ⟨liftU u.1, ⟨u.1, u.2, rfl⟩⟩
    have htoU : toU u_vec = u := Subtype.ext (hdrop_lift u.1)
    let extVec : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin 1) := fun x ↦
      @dite _ (x ∈ X) (Classical.propDecidable _) (fun hx ↦ u_vec.1 ⟨x, hx⟩) (fun _ ↦ 0)
    have hcast_enc : NeuralNetwork.castVec (Nat.mul_one m).symm
        (DeepOperator.sensorEncode sensors extVec) = toEnc u := by
      have hcv := DeepOperator.castVec_sensorEncode_one sensors extVec
      have hfx : (fun x ↦ extVec x 0) = fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
          (fun hx ↦ u.1 ⟨x, hx⟩) (fun _ ↦ 0) := by
        ext x; by_cases hx : x ∈ X <;> simp [hx, extVec, u_vec, liftU, toVec]
      rwa [hfx] at hcv
    have hD'_eq : D'.eval Real.tanh (toEnc u) y.1 =
        D.eval Real.tanh (DeepOperator.sensorEncode sensors extVec) y.1 := by
      ext r; simp only [D', DeepOperator.DeepONet.eval_apply, DeepOperator.DeepONet.branchEval_def,
        DeepOperator.DeepONet.trunkEval_def, NeuralNetwork.ANN.realizeAt_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ext k
      simpa [NeuralNetwork.castVec_apply] using
        (congrFun hcast_enc (k.cast (D.branch_inDim.trans (Nat.mul_one m)))).symm
    simpa [G_vec, packFourFields, htoU, hD'_eq] using hD u_vec y
  obtain ⟨M, hM⟩ := fourField_of_vector toEnc Gp Gu Gv Gρ D' hbr htr hD'
  exact ⟨sensors, M, hsens, (le_max_left 50 p₀).trans hp, hM⟩
private def directTensorSubalgebra {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y] :
    Subalgebra ℝ C(U × Y, ℝ) where
  carrier := {f | ∃ (n : ℕ) (a : Fin n → C(U, ℝ)) (b : Fin n → C(Y, ℝ)),
    f = ∑ k : Fin n, (a k).comp ContinuousMap.fst * (b k).comp ContinuousMap.snd}
  mul_mem' := by
    rintro _ _ ⟨n₁, a₁, b₁, rfl⟩ ⟨n₂, a₂, b₂, rfl⟩
    refine ⟨n₁ * n₂, fun p ↦ a₁ (finProdFinEquiv.symm p).1 * a₂ (finProdFinEquiv.symm p).2,
      fun p ↦ b₁ (finProdFinEquiv.symm p).1 * b₂ (finProdFinEquiv.symm p).2, ?_⟩
    ext ⟨u, y⟩
    simp only [ContinuousMap.coe_mul, ContinuousMap.coe_sum, Finset.sum_apply, Pi.mul_apply,
      ContinuousMap.comp_apply, ContinuousMap.fst_apply, ContinuousMap.snd_apply, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [Equiv.symm_apply_apply]; ring
  add_mem' := by rintro _ _ ⟨n₁, a₁, b₁, rfl⟩ ⟨n₂, a₂, b₂, rfl⟩; exact ⟨n₁ + n₂,
    Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, by ext ⟨u, y⟩; simp [Fin.sum_univ_add]⟩
  algebraMap_mem' c := ⟨1, fun _ ↦ ContinuousMap.const U c, fun _ ↦ 1, by ext ⟨u, y⟩; simp⟩
private lemma directTensorSubalgebra_separatesPoints {d_b d_y : ℕ}
    {K_b : Set (EuclideanSpace ℝ (Fin d_b))} {Y : Set (EuclideanSpace ℝ (Fin d_y))} :
    (directTensorSubalgebra (U := K_b) (Y := Y)).SeparatesPoints := by
  rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ hne
  by_cases hu : u₁ = u₂
  · obtain ⟨j, hj⟩ : ∃ j : Fin d_y, y₁.1 j ≠ y₂.1 j := by
      by_contra! hall; exact hne (Prod.ext hu (Subtype.ext (PiLp.ext hall)))
    let b : C(Y, ℝ) := ⟨fun y : Y ↦ y.1 j,
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩
    exact ⟨_, ⟨b.comp ContinuousMap.snd, ⟨1, fun _ ↦ 1, fun _ ↦ b, by simp⟩, rfl⟩,
      by simpa [b] using hj⟩
  · obtain ⟨r, hr⟩ : ∃ r : Fin d_b, u₁.1 r ≠ u₂.1 r := by
      by_contra! hall; exact hu (Subtype.ext (PiLp.ext hall))
    let a : C(K_b, ℝ) := ⟨fun u : K_b ↦ u.1 r,
      (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩
    exact ⟨_, ⟨a.comp ContinuousMap.fst, ⟨1, fun _ ↦ a, fun _ ↦ 1, by simp⟩, rfl⟩,
      by simpa [a] using hr⟩
private lemma continuousOn_piecewise_fin {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (b : Fin n → C(S, ℝ)) (k : ℕ) : ContinuousOn (fun x ↦
      @dite _ (x ∈ S) (Classical.propDecidable _)
        (fun hx ↦ if hk : k < n then b ⟨k, hk⟩ ⟨x, hx⟩ else 0) (fun _ ↦ 0)) S := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  by_cases hk : k < n
  · exact (b ⟨k, hk⟩).2.congr fun x ↦ by
      simp only [Set.domRestrict_apply]
      rw [dite_eq_left_of_eq_true (eq_true x.2), dite_eq_left_of_eq_true (eq_true hk)]; rfl
  · exact continuous_const.congr fun x ↦ by
      simp only [Set.domRestrict_apply]
      rw [dite_eq_left_of_eq_true (eq_true x.2), dite_eq_right_of_eq_false (eq_false hk)]
private lemma direct_fourField_approx_vector {d_b : ℕ}
    {K_b : Set (EuclideanSpace ℝ (Fin d_b))} (hKb : IsCompact K_b)
    (G : C(K_b, C(trainingSubdomain, EuclideanSpace ℝ (Fin 4)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∃ D : DeepOperator.DeepONet d_b 2 4 p₀, D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ (u : K_b) (y : trainingSubdomain), ‖G u y - D.eval Real.tanh u.1.ofLp y.1‖ < ε := by
  classical
  rcases K_b.eq_empty_or_nonempty with hKb_emp | hKb_ne
  · refine ⟨1, DeepOperator.DeepONet.ofSingleHiddenLayer (latentPerCoord := 1)
      (0 : Matrix (Fin 1) _ ℝ) 0 0 (0 : Matrix (Fin 1) _ ℝ) 0 0,
      by simp, by simp, fun u _ ↦ False.elim (by simpa [hKb_emp] using u.2)⟩
  have : CompactSpace K_b := isCompact_iff_compactSpace.mp hKb
  have : CompactSpace trainingSubdomain := isCompact_iff_compactSpace.mp isCompact_trainingSubdomain
  have : Nonempty K_b := hKb_ne.coe_sort
  have : Nonempty trainingSubdomain := nonempty_trainingSubdomain.coe_sort
  have hG_unc := ContinuousMap.continuous_uncurry_of_continuous G
  let δ : ℝ := ε / 8; have hδ : 0 < δ := by positivity
  have hcoord : ∀ i : Fin 4, ∃ (n : ℕ) (a : Fin n → C(K_b, ℝ)) (b : Fin n → C(trainingSubdomain,
    ℝ)), ∀ (u : K_b) (y : trainingSubdomain), |(G u y) i - ∑ k : Fin n, a k u * b k y| < δ := by
    intro i
    let Gi : C(K_b × trainingSubdomain, ℝ) :=
      ⟨fun q ↦ (G q.1 q.2) i, (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hG_unc)⟩
    obtain ⟨⟨_, ⟨n, a, b, rfl⟩⟩, hf_dist⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        (directTensorSubalgebra (U := K_b) (Y := trainingSubdomain))
        directTensorSubalgebra_separatesPoints Gi δ hδ
    refine ⟨n, a, b, fun u y ↦ ?_⟩
    have hpt := (ContinuousMap.norm_coe_le_norm ((∑ k : Fin n, (a k).comp ContinuousMap.fst *
      (b k).comp ContinuousMap.snd) - Gi) (u, y)).trans_lt hf_dist
    simpa [Gi, ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm] using hpt
  choose n_i a_i b_i happrox_i using hcoord
  let p₀ : ℕ := max 1 (Finset.univ.sup n_i)
  let g_br : Fin 4 → Fin p₀ → EuclideanSpace ℝ (Fin d_b) → ℝ := fun i k u ↦
    if hu : u ∈ K_b then if hk : (k : ℕ) < n_i i then a_i i ⟨k.1, hk⟩ ⟨u, hu⟩ else 0 else 0
  let f_tr : Fin 4 → Fin p₀ → EuclideanSpace ℝ (Fin 2) → ℝ := fun i k y ↦
    if hy : y ∈ trainingSubdomain then
      if hk : (k : ℕ) < n_i i then b_i i ⟨k.1, hk⟩ ⟨y, hy⟩ else 0 else 0
  obtain ⟨D, hDb, hDt, hD⟩ := DeepOperator.exists_singleHiddenLayer_deepONet_approx_separable
    hKb isCompact_trainingSubdomain (fun i k ↦ continuousOn_piecewise_fin (a_i i) k.1)
    (fun i k ↦ continuousOn_piecewise_fin (b_i i) k.1)
    (NeuralNetwork.contDiff_tanh (k := 0)).continuous
    NeuralNetwork.not_isPolynomialFun_tanh (ε := ε / 2) (by positivity)
  refine ⟨p₀, D, hDb, hDt, fun u y ↦ ?_⟩
  let mid : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (fun i : Fin 4 ↦ ∑ k : Fin p₀, g_br i k u.1 * f_tr i k y.1)
  have hmid : ‖G u y - mid‖ < ε / 2 := by
    have hcoord_lt : ∀ i : Fin 4, |(G u y - mid) i| < δ := fun i ↦ by
      have hle : n_i i ≤ p₀ := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
      have hsum : ∑ k : Fin p₀, g_br i k u.1 * f_tr i k y.1 =
          ∑ k : Fin (n_i i), a_i i k u * b_i i k y := by
        have hterm : ∀ k : Fin p₀, g_br i k u.1 * f_tr i k y.1 = if hk : (k : ℕ) < n_i i then
            a_i i ⟨k.1, hk⟩ u * b_i i ⟨k.1, hk⟩ y else 0 := fun k ↦ by
          by_cases hk : (k : ℕ) < n_i i <;> simp only [g_br, f_tr, u.2, y.2, ↓reduceDIte, hk,
            mul_zero]
        simp_rw [hterm]
        rw [← Finset.sum_filter_of_ne (p := fun k : Fin p₀ ↦ (k : ℕ) < n_i i) (fun k _ hne ↦
          not_not.mp fun hnot ↦ hne (dite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)))]
        refine Finset.sum_bij (fun (k : Fin p₀) hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (n_i i) → ℕ) h))
          (fun j _ ↦ ⟨j.castLE hle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          (fun k hk ↦ dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.mp hk).2))
      simpa [PiLp.sub_apply, mid, hsum] using happrox_i i u y
    have hsq : ‖G u y - mid‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have hsq_lt : ∀ i : Fin 4, (G u y - mid).ofLp i ^ 2 < δ ^ 2 :=
        fun i ↦ by rcases abs_lt.mp (hcoord_lt i) with ⟨h1, h2⟩; exact sq_lt_sq' h1 h2
      have h4 : 4 * δ ^ 2 < (ε / 2) ^ 2 := by dsimp [δ]; nlinarith
      linarith [hsq_lt 0, hsq_lt 1, hsq_lt 2, hsq_lt 3]
    nlinarith [norm_nonneg (G u y - mid)]
  calc ‖G u y - D.eval Real.tanh u.1.ofLp y.1‖
      = ‖(G u y - mid) - (D.eval Real.tanh u.1.ofLp y.1 - mid)‖ := by abel_nf
    _ ≤ ‖G u y - mid‖ + ‖D.eval Real.tanh u.1.ofLp y.1 - mid‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hmid (hD u.1 u.2 y.1 y.2)
    _ = ε := by ring
private lemma direct_fourField_approx_ge (pMin : ℕ) {d_b : ℕ}
    {K_b : Set (EuclideanSpace ℝ (Fin d_b))} (hKb : IsCompact K_b)
    (Gp Gu Gv Gρ : C(K_b, C(trainingSubdomain, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ pStar : ℕ, pMin ≤ pStar ∧ ∀ p : ℕ, pStar ≤ p →
      ∃ M : FourFieldDeepONet d_b p, M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧
        M.xVel.branch.length = 2 ∧ M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧
        M.yVel.trunk.length = 2 ∧ M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
        ∀ (u : K_b) (y : trainingSubdomain),
          |Gp u y - M.evalPressure u.1.ofLp y.1| < ε ∧ |Gu u y - M.evalXVel u.1.ofLp y.1| < ε ∧
          |Gv u y - M.evalYVel u.1.ofLp y.1| < ε ∧ |Gρ u y - M.evalDensity u.1.ofLp y.1| < ε := by
  obtain ⟨p₀, D, hbr, htr, hD⟩ := direct_fourField_approx_vector hKb (packFourFields Gp Gu Gv Gρ) hε
  refine ⟨max pMin p₀, le_max_left pMin p₀, fun p hp ↦ ?_⟩
  exact fourField_of_vector (fun u : K_b ↦ u.1.ofLp) Gp Gu Gv Gρ
    (D.padLatent ((le_max_right pMin p₀).trans hp)) (by simp [hbr]) (by simp [htr])
    (by simpa using hD)
/-- **Direct Finite-Dimensional Four-Field DeepONet Universal Approximation**:
given a compact branch parameter set `K_b ⊆ ℝ^{d_b}`, four continuous operators
`Gp, Gu, Gv, Gρ : C(K_b, C(trainingSubdomain, ℝ))`, and `ε > 0`, there exist `p₀ : ℕ` and a
single-hidden-layer `FourFieldDeepONet d_b p₀` uniformly approximating `(Gp, Gu, Gv, Gρ)` within
`ε` on `K_b × trainingSubdomain` (`methodology.tex:104-110`, `table:hyperp`). -/
theorem exists_direct_fourField_tanh_deeponet_approx
    {d_b : ℕ} {K_b : Set (EuclideanSpace ℝ (Fin d_b))} (hKb : IsCompact K_b)
    (Gp Gu Gv Gρ : C(K_b, C(trainingSubdomain, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : ℕ) (M : FourFieldDeepONet d_b p₀),
      M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧ M.xVel.branch.length = 2 ∧
      M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧ M.yVel.trunk.length = 2 ∧
      M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
      ∀ (u : K_b) (y : trainingSubdomain),
        |Gp u y - M.evalPressure u.1.ofLp y.1| < ε ∧ |Gu u y - M.evalXVel u.1.ofLp y.1| < ε ∧
        |Gv u y - M.evalYVel u.1.ofLp y.1| < ε ∧ |Gρ u y - M.evalDensity u.1.ofLp y.1| < ε := by
  obtain ⟨p₀, _, h⟩ := direct_fourField_approx_ge 0 hKb Gp Gu Gv Gρ hε; exact ⟨p₀, h p₀ le_rfl⟩
/-- Euclidean 2D image `{!₂[q.1, q.2] | q ∈ designParamBox}` of the feasible airfoil design box
`[0.2, 0.5] × [0, 0.09]` used as the branch input domain of `Parameter-DeepONet`. -/
@[expose] def designBoxVec : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ q ∈ designParamBox, !₂[q.1, q.2] = v}
theorem designBoxVec_def : designBoxVec = {!₂[q.1, q.2] | q ∈ designParamBox} := rfl
@[simp, grind =] theorem mem_designBoxVec_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ designBoxVec ↔ (v 0, v 1) ∈ designParamBox := by
  constructor
  · rintro ⟨⟨q1, q2⟩, hq, rfl⟩; simpa using hq
  · intro hv; refine ⟨(v 0, v 1), hv, ?_⟩; ext i; fin_cases i <;> rfl
/-- Compactness of `designBoxVec`. -/
theorem isCompact_designBoxVec : IsCompact designBoxVec := by
  have hemb : Continuous (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i : Fin 2 ↦ by fin_cases i <;> fun_prop)
  exact (show (fun q : ℝ × ℝ ↦ !₂[q.1, q.2]) '' designParamBox = designBoxVec from rfl) ▸
    isCompact_designParamBox.image hemb
/-- **`Parameter-DeepONet` (`branchInDim = 2`) Direct Universal Approximation on
`designBoxVec × trainingSubdomain`** (`methodology.tex:106-110`, `table:hyperp`). -/
theorem exists_parameterDeepONet_approx
    (Gp Gu Gv Gρ : C(designBoxVec, C(trainingSubdomain, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : ℕ) (M : FourFieldDeepONet 2 p₀),
      M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧ M.xVel.branch.length = 2 ∧
      M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧ M.yVel.trunk.length = 2 ∧
      M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
      ∀ (u : designBoxVec) (y : trainingSubdomain),
        |Gp u y - M.evalPressure u.1.ofLp y.1| < ε ∧ |Gu u y - M.evalXVel u.1.ofLp y.1| < ε ∧
        |Gv u y - M.evalYVel u.1.ofLp y.1| < ε ∧ |Gρ u y - M.evalDensity u.1.ofLp y.1| < ε :=
  exists_direct_fourField_tanh_deeponet_approx isCompact_designBoxVec Gp Gu Gv Gρ hε
/-- **`NURBS-DeepONet` (`branchInDim = 30`) Direct Universal Approximation on
`K_nurbs × trainingSubdomain`** (`methodology.tex:106-110`, `table:hyperp`). -/
theorem exists_nurbsDeepONet_approx
    {K_nurbs : Set (EuclideanSpace ℝ (Fin 30))} (hK : IsCompact K_nurbs)
    (Gp Gu Gv Gρ : C(K_nurbs, C(trainingSubdomain, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p₀ : ℕ) (M : FourFieldDeepONet 30 p₀),
      M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧ M.xVel.branch.length = 2 ∧
      M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧ M.yVel.trunk.length = 2 ∧
      M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
      ∀ (u : K_nurbs) (y : trainingSubdomain),
        |Gp u y - M.evalPressure u.1.ofLp y.1| < ε ∧ |Gu u y - M.evalXVel u.1.ofLp y.1| < ε ∧
        |Gv u y - M.evalYVel u.1.ofLp y.1| < ε ∧ |Gρ u y - M.evalDensity u.1.ofLp y.1| < ε :=
  exists_direct_fourField_tanh_deeponet_approx hK Gp Gu Gv Gρ hε
/-- **`NURBS-DeepONet` (`branchInDim = 30`) Universal Approximation with `p ≥ 50`** matching
`N_φ = 50` from `Table table:hyperp`. -/
theorem exists_nurbsDeepONet_approx_ge50
    {K_nurbs : Set (EuclideanSpace ℝ (Fin 30))} (hK : IsCompact K_nurbs)
    (Gp Gu Gv Gρ : C(K_nurbs, C(trainingSubdomain, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ pStar : ℕ, 50 ≤ pStar ∧ ∀ p : ℕ, pStar ≤ p →
      ∃ M : FourFieldDeepONet 30 p, M.pressure.branch.length = 2 ∧ M.pressure.trunk.length = 2 ∧
        M.xVel.branch.length = 2 ∧ M.xVel.trunk.length = 2 ∧ M.yVel.branch.length = 2 ∧
        M.yVel.trunk.length = 2 ∧ M.density.branch.length = 2 ∧ M.density.trunk.length = 2 ∧
        ∀ (u : K_nurbs) (y : trainingSubdomain),
          |Gp u y - M.evalPressure u.1.ofLp y.1| < ε ∧ |Gu u y - M.evalXVel u.1.ofLp y.1| < ε ∧
          |Gv u y - M.evalYVel u.1.ofLp y.1| < ε ∧ |Gρ u y - M.evalDensity u.1.ofLp y.1| < ε :=
  direct_fourField_approx_ge 50 hK Gp Gu Gv Gρ hε
end UniversalApproximation

/-! ### 5. Relative L² Generalization Error Metrics and Table `table: DeepONet results` -/

section GeneralizationMetrics

/-- Mean relative discrete $\ell^2$ error across a nonempty finite ensemble `κ` of airfoils,
computed directly from the canonical `EuclideanSpace ℝ ι` norm ratio `‖uRef k - uPred k‖₂ /
‖uRef k‖₂`. -/
noncomputable def meanEnsembleRelativeL2Error {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hκ : 0 < Fintype.card κ) (uRef uPred : κ → ι → ℝ) : ℝ :=
  (∑ k : κ,
      ‖(WithLp.toLp 2 (uRef k - uPred k) : EuclideanSpace ℝ ι)‖ /
        ‖(WithLp.toLp 2 (uRef k) : EuclideanSpace ℝ ι)‖) /
    ((⟨Fintype.card κ, hκ⟩ : ℕ+) : ℝ)
/-- Pointwise-to-relative-$L^2$ error bridge (`results.tex:3-20`): uniform pointwise error
`|uPred k i - uRef k i| ≤ η` on a nonempty finite spatial grid `ι` together with uniform reference
$\ell^2$ lower bound `0 < c ≤ ‖uRef k‖₂` bounds the ensemble-averaged relative $L^2$ error below
`ε` whenever `√|ι| * η / c < ε`. -/
theorem meanEnsembleRelativeL2Error_lt_of_pointwise {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] (hκ : 0 < Fintype.card κ) (uRef uPred : κ → ι → ℝ) {η c ε : ℝ}
    (hc : 0 < c) (hpt : ∀ k i, |uPred k i - uRef k i| ≤ η)
    (href : ∀ k, c ≤ ‖(WithLp.toLp 2 (uRef k) : EuclideanSpace ℝ ι)‖)
    (hbound : Real.sqrt (Fintype.card ι : ℝ) * η / c < ε) :
    meanEnsembleRelativeL2Error hκ uRef uPred < ε := by
  have hη : 0 ≤ η := by
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp hκ; obtain ⟨i⟩ := ‹Nonempty ι›
    exact (abs_nonneg _).trans (hpt k i)
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hκ
  have hmem : ∀ k : κ,
      ‖(WithLp.toLp 2 (uRef k - uPred k) : EuclideanSpace ℝ ι)‖ /
        ‖(WithLp.toLp 2 (uRef k) : EuclideanSpace ℝ ι)‖ ≤
          Real.sqrt (Fintype.card ι : ℝ) * η / c := fun k ↦ by
    have hnorm_le : ‖(WithLp.toLp 2 (uRef k - uPred k) : EuclideanSpace ℝ ι)‖ ≤
        Real.sqrt (Fintype.card ι : ℝ) * η := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : ι, ‖(uRef k - uPred k) i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * η ^ 2 := by
        calc ∑ i : ι, ‖(uRef k - uPred k) i‖ ^ 2
            ≤ ∑ _i : ι, η ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpt k i) 2
          _ = (Fintype.card ι : ℝ) * η ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (Real.sqrt_le_sqrt hsum).trans_eq <| by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hη]
    exact (div_le_div_of_nonneg_right hnorm_le (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) hη) hc (href k))
  rw [meanEnsembleRelativeL2Error,
    show ((⟨Fintype.card κ, hκ⟩ : ℕ+) : ℝ) = (Fintype.card κ : ℝ) from rfl, div_lt_iff₀ hcard_pos]
  calc ∑ k : κ,
        ‖(WithLp.toLp 2 (uRef k - uPred k) : EuclideanSpace ℝ ι)‖ /
          ‖(WithLp.toLp 2 (uRef k) : EuclideanSpace ℝ ι)‖
      ≤ ∑ _k : κ, Real.sqrt (Fintype.card ι : ℝ) * η / c := Finset.sum_le_sum fun k _ ↦ hmem k
    _ = (Fintype.card κ : ℝ) * (Real.sqrt (Fintype.card ι : ℝ) * η / c) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ < ε * (Fintype.card κ : ℝ) := by
      rw [mul_comm ε]; exact mul_lt_mul_of_pos_left hbound hcard_pos
/-- Ensemble-averaged relative $L^2$ errors of a `FourFieldDeepONet` surrogate across `κ`. -/
noncomputable def FourFieldDeepONet.ensembleRelativeL2Errors {branchInDim latentDim : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (hκ : 0 < Fintype.card κ)
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : κ → Fin branchInDim → ℝ)
    (grid : ι → EuclideanSpace ℝ (Fin 2)) (pRef uRef vRef ρRef : κ → ι → ℝ) :
    FieldRelativeL2Summary where
  pressure := meanEnsembleRelativeL2Error hκ pRef fun k i ↦ M.evalPressure (ξ k) (grid i)
  xVel := meanEnsembleRelativeL2Error hκ uRef fun k i ↦ M.evalXVel (ξ k) (grid i)
  yVel := meanEnsembleRelativeL2Error hκ vRef fun k i ↦ M.evalYVel (ξ k) (grid i)
  density := meanEnsembleRelativeL2Error hκ ρRef fun k i ↦ M.evalDensity (ξ k) (grid i)
/-- Joint (flattened) relative $L^2$ errors of a `FourFieldDeepONet` across `κ × ι`, computed
directly via the canonical `EuclideanSpace ℝ (κ × ι)` norm ratio. -/
noncomputable def FourFieldDeepONet.flattenedRelativeL2Errors {branchInDim latentDim : ℕ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : FourFieldDeepONet branchInDim latentDim) (ξ : κ → Fin branchInDim → ℝ)
    (grid : ι → EuclideanSpace ℝ (Fin 2)) (pRef uRef vRef ρRef : κ → ι → ℝ) :
    FieldRelativeL2Summary where
  pressure :=
    ‖(WithLp.toLp 2 (Function.uncurry pRef -
        Function.uncurry fun k i ↦ M.evalPressure (ξ k) (grid i)) : EuclideanSpace ℝ (κ × ι))‖ /
      ‖(WithLp.toLp 2 (Function.uncurry pRef) : EuclideanSpace ℝ (κ × ι))‖
  xVel :=
    ‖(WithLp.toLp 2 (Function.uncurry uRef -
        Function.uncurry fun k i ↦ M.evalXVel (ξ k) (grid i)) : EuclideanSpace ℝ (κ × ι))‖ /
      ‖(WithLp.toLp 2 (Function.uncurry uRef) : EuclideanSpace ℝ (κ × ι))‖
  yVel :=
    ‖(WithLp.toLp 2 (Function.uncurry vRef -
        Function.uncurry fun k i ↦ M.evalYVel (ξ k) (grid i)) : EuclideanSpace ℝ (κ × ι))‖ /
      ‖(WithLp.toLp 2 (Function.uncurry vRef) : EuclideanSpace ℝ (κ × ι))‖
  density :=
    ‖(WithLp.toLp 2 (Function.uncurry ρRef -
        Function.uncurry fun k i ↦ M.evalDensity (ξ k) (grid i)) : EuclideanSpace ℝ (κ × ι))‖ /
      ‖(WithLp.toLp 2 (Function.uncurry ρRef) : EuclideanSpace ℝ (κ × ι))‖
private lemma nurbsTrainEq : nurbsTrainRelL2Errors = ⟨4.68e-3, 4.97e-3, 3.73e-3, 4.57e-3⟩ := rfl
private lemma nurbsTestEq : nurbsTestRelL2Errors = ⟨6.05e-3, 6.21e-3, 4.60e-3, 5.89e-3⟩ := rfl
private lemma paramTrainEq : paramTrainRelL2Errors = ⟨5.23e-3, 4.12e-3, 3.31e-3, 4.00e-3⟩ := rfl
private lemma paramTestEq : paramTestRelL2Errors = ⟨6.85e-3, 5.38e-3, 4.25e-3, 5.18e-3⟩ := rfl
theorem nurbsTrainRelL2Errors_lt : let e := nurbsTrainRelL2Errors
    0 ≤ e.pressure ∧ e.pressure < 5.5e-3 ∧ 0 ≤ e.xVel ∧ e.xVel < 5.5e-3 ∧
      0 ≤ e.yVel ∧ e.yVel < 5.5e-3 ∧ 0 ≤ e.density ∧ e.density < 5.5e-3 := by
  dsimp only; rw [nurbsTrainEq]; norm_num
theorem paramTrainRelL2Errors_lt : let e := paramTrainRelL2Errors
    0 ≤ e.pressure ∧ e.pressure < 5.5e-3 ∧ 0 ≤ e.xVel ∧ e.xVel < 5.5e-3 ∧
      0 ≤ e.yVel ∧ e.yVel < 5.5e-3 ∧ 0 ≤ e.density ∧ e.density < 5.5e-3 := by
  dsimp only; rw [paramTrainEq]; norm_num
theorem nurbsTestRelL2Errors_lt : let e := nurbsTestRelL2Errors
    0 ≤ e.pressure ∧ e.pressure < 7e-3 ∧ 0 ≤ e.xVel ∧ e.xVel < 7e-3 ∧
      0 ≤ e.yVel ∧ e.yVel < 7e-3 ∧ 0 ≤ e.density ∧ e.density < 7e-3 := by
  dsimp only; rw [nurbsTestEq]; norm_num
theorem paramTestRelL2Errors_lt : let e := paramTestRelL2Errors
    0 ≤ e.pressure ∧ e.pressure < 7e-3 ∧ 0 ≤ e.xVel ∧ e.xVel < 7e-3 ∧
      0 ≤ e.yVel ∧ e.yVel < 7e-3 ∧ 0 ≤ e.density ∧ e.density < 7e-3 := by
  dsimp only; rw [paramTestEq]; norm_num
theorem nurbs_better_on_pressure :
    nurbsTrainRelL2Errors.pressure < paramTrainRelL2Errors.pressure ∧
      nurbsTestRelL2Errors.pressure < paramTestRelL2Errors.pressure := by
  rw [nurbsTrainEq, paramTrainEq, nurbsTestEq, paramTestEq]; norm_num
theorem param_better_on_velocity_and_density :
    let trN := nurbsTrainRelL2Errors; let teN := nurbsTestRelL2Errors
    let trP := paramTrainRelL2Errors; let teP := paramTestRelL2Errors
    trP.xVel < trN.xVel ∧ teP.xVel < teN.xVel ∧ trP.yVel < trN.yVel ∧
      teP.yVel < teN.yVel ∧ trP.density < trN.density ∧ teP.density < teN.density := by
  dsimp only; rw [nurbsTrainEq, paramTrainEq, nurbsTestEq, paramTestEq]; norm_num
/-- Combined verification of Table `table: DeepONet results`. -/
theorem table_deeponet_results_summary :
    let trN := nurbsTrainRelL2Errors; let teN := nurbsTestRelL2Errors
    let trP := paramTrainRelL2Errors; let teP := paramTestRelL2Errors
    (trN.pressure < 5.5e-3 ∧ trN.xVel < 5.5e-3 ∧ trN.yVel < 5.5e-3 ∧ trN.density < 5.5e-3 ∧
      trP.pressure < 5.5e-3 ∧ trP.xVel < 5.5e-3 ∧ trP.yVel < 5.5e-3 ∧ trP.density < 5.5e-3) ∧
    (teN.pressure < 7e-3 ∧ teN.xVel < 7e-3 ∧ teN.yVel < 7e-3 ∧ teN.density < 7e-3 ∧
      teP.pressure < 7e-3 ∧ teP.xVel < 7e-3 ∧ teP.yVel < 7e-3 ∧ teP.density < 7e-3) ∧
    (trN.pressure < teN.pressure ∧ trN.xVel < teN.xVel ∧ trN.yVel < teN.yVel ∧
      trN.density < teN.density ∧ trP.pressure < teP.pressure ∧ trP.xVel < teP.xVel ∧
      trP.yVel < teP.yVel ∧ trP.density < teP.density) ∧
    (trN.pressure < trP.pressure ∧ teN.pressure < teP.pressure) ∧
    (trP.xVel < trN.xVel ∧ teP.xVel < teN.xVel ∧ trP.yVel < trN.yVel ∧
      teP.yVel < teN.yVel ∧ trP.density < trN.density ∧ teP.density < teN.density) := by
  dsimp only; rw [nurbsTrainEq, paramTrainEq, nurbsTestEq, paramTestEq]; norm_num
end GeneralizationMetrics
end Papers.arxiv_2302_00807
end
