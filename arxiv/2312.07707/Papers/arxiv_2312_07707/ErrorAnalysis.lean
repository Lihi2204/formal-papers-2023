module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2312_07707.PowerSystemDAE
public import Papers.arxiv_2312_07707.SpectralLyapunov

/-!
# Identification Error Analysis of Differential Neural Networks for NDAE Power Systems

This module formalizes the Figure 1 coupled FNN/DNN specialization bridges (built on
`NeuralNetwork.ANN`), identification error dynamics, sector-boundedness and Lyapunov matrix
inequality theorems (`Assumption1`, `Assumption2`, `Assumption3`, including Hurwitz eigenvalue
stability `Matrix.IsHurwitzStable` of $A$ and constructive sector bounds), Remark 1 comparison,
transient and invariant-sublevel Eq. (7) bounds, and Proposition 1 (for both `DifferentialNN` and
`CoupledDNNArchitecture`) from Sections 3.2 and 3.4 of Wenjie Mei, Muhammad Nadeem, MirSaleh
Bahavarnia, and Ahmad F. Taha, *Learning for System Identification of NDAE-modeled Power Systems*
(`arXiv:2312.07707v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07707.CoupledDNNArchitecture.ofANN`,
  `Papers.arxiv_2312_07707.CoupledDNNArchitecture.toAugmentedDNN_vectorField_eq`,
  `Papers.arxiv_2312_07707.CoupledDNNArchitecture.isSolutionOn_toAugmentedDNN_iff`, and
  `Papers.arxiv_2312_07707.CoupledDNNArchitecture.toZeroSpeedDNN_vectorField_eq`:
  instantiation of Figure 1's coupled neural network from `NeuralNetwork.ANN` and exact embedding
  into `DifferentialNN`.
* `Papers.arxiv_2312_07707.hasDerivAt_idError_tildePhi`,
  `Papers.arxiv_2312_07707.hasDerivAt_idError_phi`, and
  `Papers.arxiv_2312_07707.phi_eq_phi0_add_phi1`: unreduced and index-1 reduced error dynamics
  $\dot{e} = A e + \phi$ with $\phi = \phi_0 + \phi_1$.
* `Papers.arxiv_2312_07707.Assumption1.quadForm_phi_le_sup`,
  `Papers.arxiv_2312_07707.bounded_f_on_c1_of_continuous`,
  `Papers.arxiv_2312_07707.remark1_c1_condition_strictly_milder`,
  `Papers.arxiv_2312_07707.quadForm_phi_le`,
  `Papers.arxiv_2312_07707.quadForm_phi_le_of_lipschitz`,
  `Papers.arxiv_2312_07707.quadForm_phi_le_of_assumption2`, and
  `Papers.arxiv_2312_07707.Assumption3.isHurwitzStable`: sector bounds, Remark 1
  compactness/non-global-boundedness comparison, and Hurwitz stability of $A$ from `Assumption3`.
* `Papers.arxiv_2312_07707.final_ineq_transient_bound`,
  `Papers.arxiv_2312_07707.final_ineq_uniform_bound_of_init_le`,
  `Papers.arxiv_2312_07707.proposition_1_identification_error_bound`, and
  `Papers.arxiv_2312_07707.CoupledDNNArchitecture.proposition_1_identification_error_bound`:
  transient bound, invariant sublevel uniform bound, and Proposition 1 asymptotic bound
  $\limsup_{t \to +\infty} \|e(t)\| \le
  \sqrt{c^0 / (\lambda_{\min}(P)\,\lambda_{\min}(P^{-1/2} W P^{-1/2}))}$.

## Source correspondence

* Section 3.2, Figure 1 (`\label{Fig:NN_architecture}`, lines 232–241):
  `CoupledDNNArchitecture.ofANN`, `CoupledDNNArchitecture.ofANN_rhoHat_apply`,
  `CoupledDNNArchitecture.toAugmentedDNN`,
  `CoupledDNNArchitecture.toAugmentedDNN_vectorField_eq`,
  `CoupledDNNArchitecture.isSolutionOn_toAugmentedDNN_iff`,
  `CoupledDNNArchitecture.toZeroSpeedDNN`,
  `CoupledDNNArchitecture.toZeroSpeedDNN_vectorField_eq`,
  `CoupledDNNArchitecture.proposition_1_identification_error_bound`.
* Section 3.4, Eqs. (4)–(6) (`\label{eq:DNN}`, lines 282–304):
  `tildePhi_eq_tildeF_sub_vectorField_sub_toEuclideanLin`,
  `tildeF_sub_dnnVectorField_eq_add_tildePhi`, `tildePhi_eq_phi`, `hasDerivAt_idError_tildePhi`,
  `hasDerivAt_idError_phi`, `phi1_zero_left`, `phi_eq_phi0_add_phi1`.
* Section 3.4, Assumptions 1–3 (`\label{assum_1}`,
  lines 305–338): `Assumption1.c0_sup_pos`, `Assumption1.c1_sup_pos`,
  `Assumption1.quadForm_phi_le_sup`, `Assumption2.toAssumption2OnInterval`, `norm_phi0_le`,
  `norm_phi1_le_mul_norm`, `quadForm_phi_le`, `quadForm_phi_le_of_lipschitz`,
  `quadForm_phi_le_of_assumption2`, `Assumption3.posDef_neg_lyapunov`,
  `Assumption3.isHurwitz_charpoly`, `Assumption3.isHurwitzStable`.
* Section 3.4, Proposition 1, Eq. (7), and Remark 1 (`\label{thm:main}`,
  lines 340–386): `hasDerivAt_lyapunovV_idError`, `lyapunovV_deriv_le_of_assumptions`,
  `quadForm_idError_exp_decay_of_assumptions`, `final_ineq_transient_bound`,
  `final_ineq_uniform_bound_of_init_le`, `proposition_1_identification_error_bound`,
  `isBoundedUnder_norm_idError`, `bounded_f_on_c1_of_global_bound`,
  `bounded_f_on_c1_of_continuous`, `remark1_c1_condition_strictly_milder`.

## Formalization Notes

* Equation (7) (`\label{eq:final_ineq}`, `l4dc2024-sample.tex`, lines 377–381): the second
  inequality $\le c^0 / \lambda_{\min}(\tilde{W})$ requires
  $V(0) \le c^0 / \lambda_{\min}(\tilde{W})$ (`final_ineq_uniform_bound_of_init_le`), and
  $0 < e^{-\alpha t}(e^{\alpha t} - 1)$ fails equality at $t = 0$. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_07707

open Filter Matrix PaperLib Set Topology
open scoped BigOperators RealInnerProductSpace MatrixOrder

/-! ### Section 3.2: Figure 1 Instantiation and Specialization Bridges to `DifferentialNN` -/

namespace CoupledDNNArchitecture

/-- Instantiates Figure 1's coupled neural network architecture from two feedforward neural
networks `lowerFNN` and `upperFNN` of type `NeuralNetwork.ANN` with scalar activation `act`. -/
def ofANN {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    CoupledDNNArchitecture n_d n_a m n_B n_C where
  matAnn := matAnn
  matBnn := matBnn
  matCnn := matCnn
  h := h
  w0 := w0
  ellHat x_nn := WithLp.toLp 2 (lowerFNN.realizeAt act hlow_in hlow_out x_nn.ofLp)
  rhoUpper x_nn x_a :=
    WithLp.toLp 2 (upperFNN.realizeAt act hup_in hup_out (Fin.append x_nn.ofLp x_a.ofLp))
  gamma := gamma

@[simp] theorem ofANN_matAnn {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).matAnn = matAnn := by rfl

@[simp] theorem ofANN_matBnn {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).matBnn = matBnn := by rfl

@[simp] theorem ofANN_matCnn {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).matCnn = matCnn := by rfl

@[simp] theorem ofANN_h {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).h = h := by rfl

@[simp] theorem ofANN_w0 {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).w0 = w0 := by rfl

@[simp] theorem ofANN_gamma {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).gamma = gamma := by rfl

@[simp] theorem ofANN_ellHat_apply {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C))
    (x_nn : EuclideanSpace ℝ (Fin n_d)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).ellHat x_nn =
      WithLp.toLp 2 (lowerFNN.realizeAt act hlow_in hlow_out x_nn.ofLp) := by rfl

@[simp] theorem ofANN_rhoUpper_apply {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C))
    (x_nn : EuclideanSpace ℝ (Fin n_d)) (x_a : EuclideanSpace ℝ (Fin n_a)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
      gamma).rhoUpper x_nn x_a =
      WithLp.toLp 2 (upperFNN.realizeAt act hup_in hup_out
        (Fin.append x_nn.ofLp x_a.ofLp)) := by rfl

/-- Explicit formula for `rhoHat` on a `CoupledDNNArchitecture.ofANN` network built from two
`NeuralNetwork.ANN` blocks. -/
theorem ofANN_rhoHat_apply {n_d n_a m n_B n_C : ℕ}
    (matAnn : Matrix (Fin n_d) (Fin n_d) ℝ) (matBnn : Matrix (Fin n_d) (Fin n_B) ℝ)
    (matCnn : Matrix (Fin n_d) (Fin n_C) ℝ) (h : EuclideanSpace ℝ (Fin n_d)) (w0 : ℝ)
    (lowerFNN upperFNN : NeuralNetwork.ANN) (act : ℝ → ℝ)
    (hlow_in : lowerFNN.inDim = n_d) (hlow_out : lowerFNN.outDim = n_a)
    (hup_in : upperFNN.inDim = n_d + n_a) (hup_out : upperFNN.outDim = n_B)
    (gamma : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n_C))
    (x_nn : EuclideanSpace ℝ (Fin n_d)) :
    (ofANN matAnn matBnn matCnn h w0 lowerFNN upperFNN act hlow_in hlow_out hup_in hup_out
        gamma).rhoHat x_nn =
      WithLp.toLp 2 (upperFNN.realizeAt act hup_in hup_out
        (Fin.append x_nn.ofLp (lowerFNN.realizeAt act hlow_in hlow_out x_nn.ofLp))) := by
  rw [rhoHat_apply]; rfl

variable {n_d n_a m n_B n_C : ℕ} (arch : CoupledDNNArchitecture n_d n_a m n_B n_C)

/-- Embeds any `CoupledDNNArchitecture` into a general `DifferentialNN` by augmenting $C_{nn}$
with column $h$ and $\gamma(u)$ with the constant synchronous-speed channel $\omega_0$. -/
def toAugmentedDNN : DifferentialNN n_d m n_B (n_C + 1) where
  matAnn := arch.matAnn
  matBnn := arch.matBnn
  matCnn :=
    Matrix.of fun (i : Fin n_d) (j : Fin (n_C + 1)) ↦ Fin.lastCases (arch.h i) (arch.matCnn i) j
  rho := arch.rhoHat
  gamma u := WithLp.toLp 2 (Fin.snoc (arch.gamma u).ofLp arch.w0)

@[simp] theorem toAugmentedDNN_matAnn : arch.toAugmentedDNN.matAnn = arch.matAnn := by rfl

@[simp] theorem toAugmentedDNN_matBnn : arch.toAugmentedDNN.matBnn = arch.matBnn := by rfl

@[simp] theorem toAugmentedDNN_rho : arch.toAugmentedDNN.rho = arch.rhoHat := by rfl

@[simp] theorem toAugmentedDNN_gamma (u : EuclideanSpace ℝ (Fin m)) :
    arch.toAugmentedDNN.gamma u = WithLp.toLp 2 (Fin.snoc (arch.gamma u).ofLp arch.w0) := by rfl

@[simp] theorem toAugmentedDNN_matCnn_apply (i : Fin n_d) (j : Fin (n_C + 1)) :
    arch.toAugmentedDNN.matCnn i j = Fin.lastCases (arch.h i) (arch.matCnn i) j := by rfl

/-- The augmented `DifferentialNN` associated with a Figure 1 architecture has the exact same
vector field as `CoupledDNNArchitecture.vectorField` for all states $x_{nn}$ and inputs $u$. -/
theorem toAugmentedDNN_vectorField_eq (x_nn : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) :
    arch.toAugmentedDNN.vectorField x_nn u = arch.vectorField x_nn u := by
  have hC : Matrix.toEuclideanLin arch.toAugmentedDNN.matCnn (arch.toAugmentedDNN.gamma u) =
      Matrix.toEuclideanLin arch.matCnn (arch.gamma u) + arch.w0 • arch.h := by
    ext i
    simp only [toAugmentedDNN, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct,
      Matrix.of_apply, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  rw [DifferentialNN.vectorField_apply, CoupledDNNArchitecture.vectorField_apply, hC]
  dsimp only [toAugmentedDNN]
  abel

/-- A trajectory solves `arch.toAugmentedDNN` on $S$ if and only if it solves Figure 1's
`CoupledDNNArchitecture` on $S$. -/
theorem isSolutionOn_toAugmentedDNN_iff {S : Set ℝ} {x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    arch.toAugmentedDNN.IsSolutionOn S x_nn u ↔ arch.IsSolutionOn S x_nn u := by
  simp only [DifferentialNN.isSolutionOn_iff, CoupledDNNArchitecture.isSolutionOn_iff,
    arch.toAugmentedDNN_vectorField_eq]

/-- Embeds a `CoupledDNNArchitecture` directly into a `DifferentialNN` with identical dimensions
(exact when $\omega_0 = 0$). -/
def toZeroSpeedDNN : DifferentialNN n_d m n_B n_C where
  matAnn := arch.matAnn
  matBnn := arch.matBnn
  matCnn := arch.matCnn
  rho := arch.rhoHat
  gamma := arch.gamma

/-- When $\omega_0 = 0$, `toZeroSpeedDNN.vectorField` coincides with `arch.vectorField`. -/
theorem toZeroSpeedDNN_vectorField_eq (hw : arch.w0 = 0)
    (x_nn : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    arch.toZeroSpeedDNN.vectorField x_nn u = arch.vectorField x_nn u := by
  simp [DifferentialNN.vectorField_apply, CoupledDNNArchitecture.vectorField_apply,
    toZeroSpeedDNN, hw]

end CoupledDNNArchitecture

/-! ### Section 3.4: Identification Error Dynamics -/

/-- Expression of $\tilde{\phi}$ in terms of $\tilde{f}$ and the DNN vector field:
$\tilde{\phi} = \tilde{f}(x_d, x_a, u) - \mathrm{vectorField}(x_{nn}, u) - A e$. -/
theorem tildePhi_eq_tildeF_sub_vectorField_sub_toEuclideanLin {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d x_nn : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (u : EuclideanSpace ℝ (Fin m)) :
    tildePhi sys dnn A e x_d x_nn x_a u =
      sys.tildeF x_d x_a u - dnn.vectorField x_nn u - Matrix.toEuclideanLin A e := by
  simp only [tildePhi_def, PowerSystemNDAE.tildeF_apply, DifferentialNN.vectorField_apply]; abel

/-- Algebraic decomposition of the vector-field difference:
$\tilde{f}(x_d, x_a, u) - \mathrm{vectorField}(x_{nn}, u) = A e + \tilde{\phi}$. -/
theorem tildeF_sub_dnnVectorField_eq_add_tildePhi {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d x_nn : EuclideanSpace ℝ (Fin n_d))
    (x_a : EuclideanSpace ℝ (Fin n_a)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.tildeF x_d x_a u - dnn.vectorField x_nn u =
      Matrix.toEuclideanLin A e + tildePhi sys dnn A e x_d x_nn x_a u := by
  rw [tildePhi_eq_tildeF_sub_vectorField_sub_toEuclideanLin]; abel

/-- When $x_a = \ell(x_d)$ and $e = x_d - x_{nn}$, $\tilde{\phi}$ equals $\phi$. -/
theorem tildePhi_eq_phi {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ)
    {e x_d x_nn : EuclideanSpace ℝ (Fin n_d)} {x_a : EuclideanSpace ℝ (Fin n_a)}
    (u : EuclideanSpace ℝ (Fin m)) (hxa : x_a = ℓ x_d) (he : e = idError x_d x_nn) :
    tildePhi sys dnn A e x_d x_nn x_a u = phi sys dnn ℓ A e x_d u := by
  subst hxa he
  have hAnn : Matrix.toEuclideanLin dnn.matAnn (x_d - x_nn) =
      Matrix.toEuclideanLin dnn.matAnn x_d - Matrix.toEuclideanLin dnn.matAnn x_nn :=
    map_sub _ _ _
  have hA : Matrix.toEuclideanLin (A - dnn.matAnn) (x_d - x_nn) =
      Matrix.toEuclideanLin A (x_d - x_nn) - Matrix.toEuclideanLin dnn.matAnn (x_d - x_nn) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [tildePhi_def, phi_def, idError_def, sub_sub_cancel, hA, hAnn]
  abel

/-- **Unreduced Error Dynamics**: along solutions of the NDAE and the DNN on $S$,
$\dot{e}(t) = A e(t) + \tilde{\phi}(e(t), x_d(t), x_a(t), u(t), t)$ for all $t \in S$. -/
theorem hasDerivAt_idError_tildePhi {n_d n_a m n_f n_g n_B n_C : ℕ}
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) {S : Set ℝ}
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hndae : sys.IsNDAESolutionOn S x_d x_a u) (hdnn : dnn.IsSolutionOn S x_nn u)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ idError (x_d s) (x_nn s))
      (Matrix.toEuclideanLin A (idError (x_d t) (x_nn t)) +
        tildePhi sys dnn A (idError (x_d t) (x_nn t)) (x_d t) (x_nn t) (x_a t) (u t)) t := by
  rw [PowerSystemNDAE.isNDAESolutionOn_iff] at hndae
  rw [DifferentialNN.isSolutionOn_iff] at hdnn
  have hsub := ((hndae t ht).1).sub (hdnn t ht)
  have hfun : (fun s ↦ idError (x_d s) (x_nn s)) = (fun s ↦ x_d s - x_nn s) := by
    ext s; rw [idError_def]
  rw [hfun]
  rwa [tildeF_sub_dnnVectorField_eq_add_tildePhi sys dnn A (idError (x_d t) (x_nn t))] at hsub

/-- **Reduced Index-1 Error Dynamics**: along solutions of the NDAE with $x_a(t) = \ell(x_d(t))$
and the DNN on $S$, $\dot{e}(t) = A e(t) + \phi(e(t), x_d(t), u(t), t)$ for all $t \in S$. -/
theorem hasDerivAt_idError_phi {n_d n_a m n_f n_g n_B n_C : ℕ}
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) {S : Set ℝ}
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hndae : sys.IsNDAESolutionOn S x_d x_a u) (hdnn : dnn.IsSolutionOn S x_nn u)
    (hxa : ∀ t ∈ S, x_a t = ℓ (x_d t)) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ idError (x_d s) (x_nn s))
      (Matrix.toEuclideanLin A (idError (x_d t) (x_nn t)) +
        phi sys dnn ℓ A (idError (x_d t) (x_nn t)) (x_d t) (u t)) t := by
  have h := hasDerivAt_idError_tildePhi A hndae hdnn ht
  rwa [tildePhi_eq_phi sys dnn ℓ A (u t) (hxa t ht) rfl] at h

@[simp] theorem phi1_zero_left {n_d m n_B n_C : ℕ} (dnn : DifferentialNN n_d m n_B n_C)
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (x_d : EuclideanSpace ℝ (Fin n_d)) :
    phi1 dnn A 0 x_d = 0 := by simp [phi1_def]

/-- Decomposition $\phi(e, x_d, u, t) = \phi_0(x_d, u) + \phi_1(e, x_d)$. -/
theorem phi_eq_phi0_add_phi1 {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) (e x_d : EuclideanSpace ℝ (Fin n_d))
    (u : EuclideanSpace ℝ (Fin m)) :
    phi sys dnn ℓ A e x_d u = phi0 sys dnn ℓ x_d u + phi1 dnn A e x_d := by
  have hAd : Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d =
      Matrix.toEuclideanLin sys.matAd x_d - Matrix.toEuclideanLin dnn.matAnn x_d := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [phi_def, phi0_def, phi1_def, hAd]
  abel

/-! ### Section 3.4: Assumption 1, Assumption 2, Remark 1, and Sector-Bound Bridges -/

namespace Assumption1

variable {n_d n_a m n_f n_g n_B n_C : ℕ}
  {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
  {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
  {A L K : Matrix (Fin n_d) (Fin n_d) ℝ}
  {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
  {c0_sup c1_sup : ℝ}

/-- Every evaluation $c_0(x_d, u, t)$ on $C^1$ signals for $t \ge 0$ satisfies
$c_0(x_d, u, t) \le c^0$. -/
theorem c0_le_sup (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hxd : IsC1OnNonneg x_d) (hu : IsC1OnNonneg u) (ht : 0 ≤ t) : c_0 x_d u t ≤ c0_sup :=
  hA1.isLUB_c0.1 ⟨x_d, u, t, hxd, hu, ht, rfl⟩

/-- Every evaluation $c_1(x_d, u, t)$ on $C^1$ signals for $t \ge 0$ satisfies
$c_1(x_d, u, t) \le c^1$. -/
theorem c1_le_sup (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {u : ℝ → EuclideanSpace ℝ (Fin m)} {t : ℝ}
    (hxd : IsC1OnNonneg x_d) (hu : IsC1OnNonneg u) (ht : 0 ≤ t) : c_1 x_d u t ≤ c1_sup :=
  hA1.isLUB_c1.1 ⟨x_d, u, t, hxd, hu, ht, rfl⟩

/-- Under `Assumption1`, the supremum bound $c^0$ is strictly positive. -/
theorem c0_sup_pos (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup) : 0 < c0_sup :=
  (hA1.c0_pos _ _ 0 (isC1OnNonneg_zero n_d) (isC1OnNonneg_zero m) le_rfl).trans_le
    (hA1.c0_le_sup (isC1OnNonneg_zero n_d) (isC1OnNonneg_zero m) le_rfl)

/-- Under `Assumption1`, the supremum bound $c^1$ is strictly positive. -/
theorem c1_sup_pos (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup) : 0 < c1_sup :=
  (hA1.c1_pos _ _ 0 (isC1OnNonneg_zero n_d) (isC1OnNonneg_zero m) le_rfl).trans_le
    (hA1.c1_le_sup (isC1OnNonneg_zero n_d) (isC1OnNonneg_zero m) le_rfl)

/-- Under `Assumption1`, $c^0 \ge 0$. -/
theorem c0_sup_nonneg (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup) : 0 ≤ c0_sup :=
  hA1.c0_sup_pos.le

/-- Under `Assumption1`, $c^1 \ge 0$. -/
theorem c1_sup_nonneg (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup) : 0 ≤ c1_sup :=
  hA1.c1_sup_pos.le

/-- Uniform quadratic sector inequality $\phi^\top L \phi \le c^0 + c^1\, e^\top K e$. -/
theorem quadForm_phi_le_sup (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {t : ℝ} (e : EuclideanSpace ℝ (Fin n_d))
    (hxd : IsC1OnNonneg x_d) (hu : IsC1OnNonneg u) (ht : 0 ≤ t) :
    Matrix.quadForm L (phi sys dnn ℓ A e (x_d t) (u t)) ≤
      c0_sup + c1_sup * Matrix.quadForm K e := by
  have hsec := hA1.sector_ineq x_d u t e hxd hu ht
  have hc0 := hA1.c0_le_sup hxd hu ht
  have hc1 := hA1.c1_le_sup hxd hu ht
  have hKe : 0 ≤ Matrix.quadForm K e := Matrix.quadForm_nonneg hA1.posDef_K.posSemidef e
  nlinarith

end Assumption1

/-- `Assumption2` implies `Assumption2OnInterval` on every $[r_1, r_2] \subseteq [0, +\infty)$
with $0 \le r_1 < r_2$, via the bounded $C^1$ gluing extension
`exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval`. -/
theorem Assumption2.toAssumption2OnInterval {n_d n_a m n_f n_g n_B n_C : ℕ}
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hA2 : Assumption2 sys dnn ℓ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    Assumption2OnInterval sys dnn ℓ r₁ r₂ where
  lt_interval := hlt
  lipschitz_rho := hA2.lipschitz_rho
  bounded_gamma u hu := by
    obtain ⟨uExt, huExt, hB, hEq⟩ := exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval hr₁ hu
    rcases hA2.bounded_gamma uExt huExt hB with ⟨M_g, hMg0, hMg⟩
    exact ⟨M_g, hMg0, fun t ht ↦ by rw [← hEq t ht]; exact hMg t (hr₁.trans ht.1)⟩
  bounded_f_on_interval s hs := by
    obtain ⟨sExt, hsExt, hB, hEq⟩ := exists_bounded_isC1OnNonneg_extension_of_isC1OnInterval hr₁ hs
    rcases hA2.bounded_f_on_c1 sExt hsExt hB with ⟨M_f, hMf0, hMf⟩
    exact ⟨M_f, hMf0, fun t ht ↦ by rw [← hEq t ht]; exact hMf t (hr₁.trans ht.1)⟩

/-- **Remark 1 (Sufficiency of Global Boundedness)**:
If $\|f(x_d, \ell(x_d))\| \le M$ for all $x_d \in \mathbb{R}^{n_d}$, then `bounded_f_on_c1`
holds. -/
theorem bounded_f_on_c1_of_global_bound {n_d n_a m n_f n_g : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (hglobal : ∃ M : ℝ, 0 ≤ M ∧ ∀ x_d : EuclideanSpace ℝ (Fin n_d), ‖sys.f x_d (ℓ x_d)‖ ≤ M) :
    ∀ s : ℝ → EuclideanSpace ℝ (Fin n_d), IsC1OnNonneg s →
      (∃ B_s : ℝ, ∀ t ≥ 0, ‖s t‖ ≤ B_s) →
        ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ t ≥ 0, ‖sys.f (s t) (ℓ (s t))‖ ≤ M_f := by
  rcases hglobal with ⟨M, hM0, hM⟩
  exact fun s _ _ ↦ ⟨M, hM0, fun t _ ↦ hM (s t)⟩

/-- **Remark 1 (Sufficiency of Continuity of $x_d \mapsto f(x_d, \ell(x_d))$)**:
Every continuous composite nonlinearity $x_d \mapsto f(x_d, \ell(x_d))$ satisfies `bounded_f_on_c1`
by compactness of closed balls in $\mathbb{R}^{n_d}$. -/
theorem bounded_f_on_c1_of_continuous {n_d n_a m n_f n_g : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (hf : Continuous (fun x_d ↦ sys.f x_d (ℓ x_d))) :
    ∀ s : ℝ → EuclideanSpace ℝ (Fin n_d), IsC1OnNonneg s →
      (∃ B_s : ℝ, ∀ t ≥ 0, ‖s t‖ ≤ B_s) →
        ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ t ≥ 0, ‖sys.f (s t) (ℓ (s t))‖ ≤ M_f := by
  intro s _ ⟨B_s, hBs⟩
  let R : ℝ := max B_s 0
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n_d)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image hf.norm.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ht ↦ ?_⟩
  have hmem : s t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n_d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hBs t ht).trans (le_max_left B_s 0)
  exact (hM (Set.mem_image_of_mem _ hmem)).trans (le_max_left M 0)

/-- Any system with Lipschitz $\rho$ and continuous $\gamma$ and $x_d \mapsto f(x_d, \ell(x_d))$
automatically satisfies `Assumption2OnInterval` on every compact interval $[r_1, r_2]$
($r_1 < r_2$), without requiring global boundedness of $\gamma$ or $f$. -/
theorem assumption2OnInterval_of_continuous {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    {r₁ r₂ : ℝ} (hlt : r₁ < r₂)
    (hrho : ∃ K_rho : NNReal, LipschitzWith K_rho dnn.rho)
    (hgamma : Continuous dnn.gamma)
    (hf : Continuous (fun x_d ↦ sys.f x_d (ℓ x_d))) :
    Assumption2OnInterval sys dnn ℓ r₁ r₂ where
  lt_interval := hlt
  lipschitz_rho := hrho
  bounded_gamma u hu := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hgamma.comp_continuousOn (isC1OnInterval_iff.mp hu).2.continuousOn).norm)
    exact ⟨max M 0, le_max_right M 0, fun t ht ↦
      (hM (Set.mem_image_of_mem _ ht)).trans (le_max_left M 0)⟩
  bounded_f_on_interval s hs := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hf.comp_continuousOn (isC1OnInterval_iff.mp hs).2.continuousOn).norm)
    exact ⟨max M 0, le_max_right M 0, fun t ht ↦
      (hM (Set.mem_image_of_mem _ ht)).trans (le_max_left M 0)⟩

/-- **Remark 1 (Strict Mildness of the $C^1_{n_d}(\mathbb{R}_{\ge 0})$ Condition)**:
For $n_d \ge 1$, every continuous map satisfies `bounded_f_on_c1`, and in particular the linear map
$f(x_d, x_a) = x_d$ is bounded along every bounded trajectory $s \in C^1_{n_d}(\mathbb{R}_{\ge 0})$
yet is not globally bounded on $\mathbb{R}^{n_d}$. -/
theorem remark1_c1_condition_strictly_milder (n_d : ℕ) [NeZero n_d] :
    (∀ s : ℝ → EuclideanSpace ℝ (Fin n_d), IsC1OnNonneg s →
      (∃ B_s : ℝ, ∀ t ≥ 0, ‖s t‖ ≤ B_s) →
        ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ t ≥ 0, ‖s t‖ ≤ M_f) ∧
      ¬ (∃ M : ℝ, ∀ x_d : EuclideanSpace ℝ (Fin n_d), ‖x_d‖ ≤ M) := by
  let sys0 : PowerSystemNDAE n_d 1 1 n_d 1 :=
    { matAd := 0, matCd := 0, matB := 0, matAa := 0, matCa := 0, w0 := 0, h := 0,
      f := fun x_d _ ↦ x_d, g := fun _ _ ↦ 0 }
  refine ⟨bounded_f_on_c1_of_continuous sys0 (fun _ ↦ 0) continuous_id, ?_⟩
  rintro ⟨M, hM⟩
  let e₀ : EuclideanSpace ℝ (Fin n_d) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 : e₀ 0 = 0 := by rw [h]; rfl
    simp [e₀] at h0
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  let x_d : EuclideanSpace ℝ (Fin n_d) := ((|M| + 1) / ‖e₀‖) • e₀
  have hnorm : ‖x_d‖ = |M| + 1 := by
    have hc_pos : 0 < (|M| + 1) / ‖e₀‖ :=
      div_pos (add_pos_of_nonneg_of_pos (abs_nonneg M) zero_lt_one) he₀_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, div_mul_cancel₀ _ he₀_pos.ne']
  linarith [hM x_d, le_abs_self M]

/-- Exact pointwise norm upper bound on $\phi_0(x_d, u)$ when $\rho$ is $K_\rho$-Lipschitz. -/
theorem norm_phi0_le {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    {K_rho : NNReal} (hrho : LipschitzWith K_rho dnn.rho) :
    ‖phi0 sys dnn ℓ x_d u‖ ≤
      ‖(Matrix.toEuclideanLin (sys.matAd - dnn.matAnn)).toContinuousLinearMap‖ * ‖x_d‖ +
        ‖(Matrix.toEuclideanLin sys.matCd).toContinuousLinearMap‖ * ‖sys.f x_d (ℓ x_d)‖ +
        ‖(Matrix.toEuclideanLin sys.matB).toContinuousLinearMap‖ * ‖u‖ +
        ‖sys.w0 • sys.h‖ +
        ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ *
          ((K_rho : ℝ) * ‖x_d‖ + ‖dnn.rho 0‖) +
        ‖(Matrix.toEuclideanLin dnn.matCnn).toContinuousLinearMap‖ * ‖dnn.gamma u‖ := by
  have h1 := norm_toEuclideanLin_le (sys.matAd - dnn.matAnn) x_d
  have h2 := norm_toEuclideanLin_le sys.matCd (sys.f x_d (ℓ x_d))
  have h3 := norm_toEuclideanLin_le sys.matB u
  have hrho_x : ‖dnn.rho x_d‖ ≤ (K_rho : ℝ) * ‖x_d‖ + ‖dnn.rho 0‖ := by
    have hdist := hrho.norm_sub_le x_d 0
    rw [sub_zero] at hdist
    linarith [norm_le_insert' (dnn.rho x_d) (dnn.rho 0)]
  have h4 := (norm_toEuclideanLin_le dnn.matBnn (dnn.rho x_d)).trans
    (mul_le_mul_of_nonneg_left hrho_x (norm_nonneg _))
  have h5 := norm_toEuclideanLin_le dnn.matCnn (dnn.gamma u)
  rw [phi0_def]
  have htri1 := norm_sub_le
    (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
      Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
      Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h -
      Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d))
    (Matrix.toEuclideanLin dnn.matCnn (dnn.gamma u))
  have htri2 := norm_sub_le
    (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
      Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
      Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h)
    (Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d))
  have htri3 := norm_add_le
    (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
      Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)) +
      Matrix.toEuclideanLin sys.matB u)
    (sys.w0 • sys.h)
  have htri4 := norm_add_le
    (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d +
      Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)))
    (Matrix.toEuclideanLin sys.matB u)
  have htri5 := norm_add_le (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn) x_d)
    (Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d)))
  linarith

/-- Pointwise linear-in-$\|e\|$ norm upper bound on $\phi_1(e, x_d)$ when $\rho$ is
$K_\rho$-Lipschitz:
$\|\phi_1(e, x_d)\| \le (\|A - A_{nn}\| + \|B_{nn}\| K_\rho) \|e\|$. -/
theorem norm_phi1_le_mul_norm {n_d m n_B n_C : ℕ}
    (dnn : DifferentialNN n_d m n_B n_C) (A : Matrix (Fin n_d) (Fin n_d) ℝ)
    {K_rho : NNReal} (hrho : LipschitzWith K_rho dnn.rho) (e x_d : EuclideanSpace ℝ (Fin n_d)) :
    ‖phi1 dnn A e x_d‖ ≤
      (‖(Matrix.toEuclideanLin (A - dnn.matAnn)).toContinuousLinearMap‖ +
        ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ * (K_rho : ℝ)) * ‖e‖ := by
  rw [phi1_def, ← map_sub]
  have htri := norm_add_le (-Matrix.toEuclideanLin (A - dnn.matAnn) e)
    (Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d - dnn.rho (x_d - e)))
  rw [norm_neg] at htri
  have h1 := norm_toEuclideanLin_le (A - dnn.matAnn) e
  have h2 : ‖Matrix.toEuclideanLin dnn.matBnn (dnn.rho x_d - dnn.rho (x_d - e))‖ ≤
      ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ * ((K_rho : ℝ) * ‖e‖) := by
    refine (norm_toEuclideanLin_le dnn.matBnn _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hlip := hrho.norm_sub_le x_d (x_d - e)
    rwa [sub_sub_cancel] at hlip
  linarith

/-- Exact quadratic-form splitting bound on $\phi = \phi_0 + \phi_1$:
$\phi^\top L \phi \le 2 \|L\| \|\phi_0\|^2 + 2 \|L\| \|\phi_1\|^2$. -/
theorem quadForm_phi_le {n_d n_a m n_f n_g n_B n_C : ℕ}
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A L : Matrix (Fin n_d) (Fin n_d) ℝ)
    (e x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.quadForm L (phi sys dnn ℓ A e x_d u) ≤
      2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 +
        2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖phi1 dnn A e x_d‖ ^ 2 := by
  let normL := ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖
  have hquad := quadForm_le_opNorm_mul_norm_sq L (phi sys dnn ℓ A e x_d u)
  have htri : ‖phi sys dnn ℓ A e x_d u‖ ≤ ‖phi0 sys dnn ℓ x_d u‖ + ‖phi1 dnn A e x_d‖ := by
    rw [phi_eq_phi0_add_phi1]; exact norm_add_le _ _
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (‖phi0 sys dnn ℓ x_d u‖ + ‖phi1 dnn A e x_d‖) ^ 2 ≤
      2 * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 + 2 * ‖phi1 dnn A e x_d‖ ^ 2 := by
    linarith [sq_nonneg (‖phi0 sys dnn ℓ x_d u‖ - ‖phi1 dnn A e x_d‖)]
  have htot : normL * ‖phi sys dnn ℓ A e x_d u‖ ^ 2 ≤
      normL * (2 * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 + 2 * ‖phi1 dnn A e x_d‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hsq1.trans hsq2) (norm_nonneg _)
  linarith

/-- **Constructive Sector Bound under Lipschitz $\rho$**:
for any $L$, $K \succ 0$, and $K_\rho$-Lipschitz $\rho$,
$\phi^\top L \phi \le 2 \|L\| \|\phi_0\|^2 +
\frac{2 \|L\| (\|A - A_{nn}\| + \|B_{nn}\| K_\rho)^2}{\lambda_{\min}(K)}\, e^\top K e$. -/
theorem quadForm_phi_le_of_lipschitz {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    (sys : PowerSystemNDAE n_d n_a m n_f n_g) (dnn : DifferentialNN n_d m n_B n_C)
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A L : Matrix (Fin n_d) (Fin n_d) ℝ) {K : Matrix (Fin n_d) (Fin n_d) ℝ} (hK : K.PosDef)
    {K_rho : NNReal} (hrho : LipschitzWith K_rho dnn.rho)
    (e x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    Matrix.quadForm L (phi sys dnn ℓ A e x_d u) ≤
      2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 +
        (2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ *
          (‖(Matrix.toEuclideanLin (A - dnn.matAnn)).toContinuousLinearMap‖ +
            ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ * (K_rho : ℝ)) ^ 2 /
          hK.isHermitian.minEigenvalue) * Matrix.quadForm K e := by
  let M1 := ‖(Matrix.toEuclideanLin (A - dnn.matAnn)).toContinuousLinearMap‖ +
    ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ * (K_rho : ℝ)
  have hbase := quadForm_phi_le sys dnn ℓ A L e x_d u
  have hphi1 := norm_phi1_le_mul_norm dnn A hrho e x_d
  have hsq1 : ‖phi1 dnn A e x_d‖ ^ 2 ≤ M1 ^ 2 * ‖e‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hphi1 2
    linarith [show (M1 * ‖e‖) ^ 2 = M1 ^ 2 * ‖e‖ ^ 2 by ring]
  have hray := norm_sq_le_quadForm_div_minEigenvalue hK e
  have hsq2 : ‖phi1 dnn A e x_d‖ ^ 2 ≤
      M1 ^ 2 * (Matrix.quadForm K e / hK.isHermitian.minEigenvalue) :=
    hsq1.trans (mul_le_mul_of_nonneg_left hray (sq_nonneg M1))
  have hmul := mul_le_mul_of_nonneg_left hsq2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (norm_nonneg (Matrix.toEuclideanLin L).toContinuousLinearMap))
  calc Matrix.quadForm L (phi sys dnn ℓ A e x_d u)
    _ ≤ 2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 +
          2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ *
            (M1 ^ 2 * (Matrix.quadForm K e / hK.isHermitian.minEigenvalue)) := by linarith
    _ = 2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * ‖phi0 sys dnn ℓ x_d u‖ ^ 2 +
          (2 * ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖ * M1 ^ 2 /
            hK.isHermitian.minEigenvalue) * Matrix.quadForm K e := by ring

/-- **Bridge from `Assumption2` to the Quadratic Sector Bound along Bounded Trajectories**:
Given `Assumption2`, for any bounded trajectories $x_d \in C^1_{n_d}(\mathbb{R}_{\ge 0})$ and
$u \in C^1_m(\mathbb{R}_{\ge 0})$, there exist finite constants $c_0, c_1 > 0$ depending on the
bounds of $x_d, u$ such that $\phi(e, x_d(t), u(t))^\top L \phi(e, x_d(t), u(t)) \le
c_0 + c_1 e^\top K e$ for all $t \ge 0$ and $e \in \mathbb{R}^{n_d}$. -/
theorem quadForm_phi_le_of_assumption2 {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    (hA2 : Assumption2 sys dnn ℓ) (A L : Matrix (Fin n_d) (Fin n_d) ℝ)
    {K : Matrix (Fin n_d) (Fin n_d) ℝ} (hK : K.PosDef)
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    {B_x B_u : ℝ} (hBx : ∀ t ≥ 0, ‖x_d t‖ ≤ B_x) (hBu : ∀ t ≥ 0, ‖u t‖ ≤ B_u) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ t ≥ 0, ∀ e : EuclideanSpace ℝ (Fin n_d),
        Matrix.quadForm L (phi sys dnn ℓ A e (x_d t) (u t)) ≤ c₀ + c₁ * Matrix.quadForm K e := by
  rcases hA2.lipschitz_rho with ⟨K_rho, hrho⟩
  rcases hA2.bounded_gamma u hu_c1 ⟨B_u, hBu⟩ with ⟨M_gamma, _, hgamma⟩
  rcases hA2.bounded_f_on_c1 x_d hxd_c1 ⟨B_x, hBx⟩ with ⟨M_f, _, hf⟩
  let normL : ℝ := ‖(Matrix.toEuclideanLin L).toContinuousLinearMap‖
  let M0 : ℝ :=
    ‖(Matrix.toEuclideanLin (sys.matAd - dnn.matAnn)).toContinuousLinearMap‖ * B_x +
      ‖(Matrix.toEuclideanLin sys.matCd).toContinuousLinearMap‖ * M_f +
      ‖(Matrix.toEuclideanLin sys.matB).toContinuousLinearMap‖ * B_u +
      ‖sys.w0 • sys.h‖ +
      ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ *
        ((K_rho : ℝ) * B_x + ‖dnn.rho 0‖) +
      ‖(Matrix.toEuclideanLin dnn.matCnn).toContinuousLinearMap‖ * M_gamma
  let M1 : ℝ :=
    ‖(Matrix.toEuclideanLin (A - dnn.matAnn)).toContinuousLinearMap‖ +
      ‖(Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap‖ * (K_rho : ℝ)
  let c₀ : ℝ := 2 * normL * M0 ^ 2 + 1
  let c₁ : ℝ := 2 * normL * M1 ^ 2 / hK.isHermitian.minEigenvalue + 1
  have hnormL : 0 ≤ normL := norm_nonneg _
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlamK : 0 < hK.isHermitian.minEigenvalue := hK.minEigenvalue_pos
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₀, c₁, hc₀_pos, hc₁_pos, fun t ht e ↦ ?_⟩
  have hphi0_raw := norm_phi0_le sys dnn ℓ (x_d t) (u t) hrho
  have hphi0 : ‖phi0 sys dnn ℓ (x_d t) (u t)‖ ≤ M0 := by
    have h1 := mul_le_mul_of_nonneg_left (hBx t ht)
      (norm_nonneg (Matrix.toEuclideanLin (sys.matAd - dnn.matAnn)).toContinuousLinearMap)
    have h2 := mul_le_mul_of_nonneg_left (hf t ht)
      (norm_nonneg (Matrix.toEuclideanLin sys.matCd).toContinuousLinearMap)
    have h3 := mul_le_mul_of_nonneg_left (hBu t ht)
      (norm_nonneg (Matrix.toEuclideanLin sys.matB).toContinuousLinearMap)
    have h4a : (K_rho : ℝ) * ‖x_d t‖ + ‖dnn.rho 0‖ ≤ (K_rho : ℝ) * B_x + ‖dnn.rho 0‖ := by
      linarith [mul_le_mul_of_nonneg_left (hBx t ht) K_rho.coe_nonneg]
    have h4 := mul_le_mul_of_nonneg_left h4a
      (norm_nonneg (Matrix.toEuclideanLin dnn.matBnn).toContinuousLinearMap)
    have h5 := mul_le_mul_of_nonneg_left (hgamma t ht)
      (norm_nonneg (Matrix.toEuclideanLin dnn.matCnn).toContinuousLinearMap)
    dsimp only [M0]; linarith
  have hsec := quadForm_phi_le_of_lipschitz sys dnn ℓ A L hK hrho e (x_d t) (u t)
  have hphi0_sq : ‖phi0 sys dnn ℓ (x_d t) (u t)‖ ^ 2 ≤ M0 ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hphi0 2
  have hKe : 0 ≤ Matrix.quadForm K e := Matrix.quadForm_nonneg hK.posSemidef e
  have hterm1 : 2 * normL * ‖phi0 sys dnn ℓ (x_d t) (u t)‖ ^ 2 ≤ 2 * normL * M0 ^ 2 :=
    mul_le_mul_of_nonneg_left hphi0_sq (by linarith)
  have h1 : 2 * normL * ‖phi0 sys dnn ℓ (x_d t) (u t)‖ ^ 2 ≤ c₀ := by
    dsimp only [c₀]; linarith
  have h2 : (2 * normL * M1 ^ 2 / hK.isHermitian.minEigenvalue) * Matrix.quadForm K e ≤
      c₁ * Matrix.quadForm K e :=
    mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) hKe
  change Matrix.quadForm L (phi sys dnn ℓ A e (x_d t) (u t)) ≤
      2 * normL * ‖phi0 sys dnn ℓ (x_d t) (u t)‖ ^ 2 +
        (2 * normL * M1 ^ 2 / hK.isHermitian.minEigenvalue) * Matrix.quadForm K e at hsec
  linarith

/-! ### Section 3.4: Assumption 3 (with Hurwitz Stability), Proposition 1, and Eq. (7) -/

namespace Assumption3

variable {n_d : ℕ} {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ} {c1_sup : ℝ}

/-- Symmetry $P^\top = P$ of the Lyapunov matrix $P$ in `Assumption3`. -/
theorem transpose_P (hA3 : Assumption3 A L K P W c1_sup) : Pᵀ = P := hA3.posDef_P.isHermitian

/-- Symmetry $W^\top = W$ of the decay matrix $W$ in `Assumption3`. -/
theorem transpose_W (hA3 : Assumption3 A L K P W c1_sup) : Wᵀ = W := hA3.posDef_W.isHermitian

/-- Under `Assumption3`, $L \succ 0$, $K \succ 0$, and $c^1 \ge 0$, the negative Lyapunov matrix
$-(A^\top P + P A)$ is strictly positive definite ($A^\top P + P A \prec 0$). -/
theorem posDef_neg_lyapunov (hA3 : Assumption3 A L K P W c1_sup)
    (hL : L.PosDef) (hK : K.PosDef) (hc1 : 0 ≤ c1_sup) : (-(Aᵀ * P + P * A)).PosDef := by
  have hPLP : (P * L⁻¹ * P).PosSemidef := by
    have h := hL.inv.posSemidef.conjTranspose_mul_mul_same P
    rwa [conjTranspose_eq_transpose_of_trivial, hA3.transpose_P] at h
  have htail : (P * L⁻¹ * P + c1_sup • K + W).PosDef :=
    Matrix.PosDef.posSemidef_add (hPLP.add (hK.posSemidef.smul hc1)) hA3.posDef_W
  have hsum := Matrix.PosDef.posSemidef_add hA3.lmi_neg_posSemidef htail
  have heq : -(Aᵀ * P + P * A + P * L⁻¹ * P + c1_sup • K + W) +
      (P * L⁻¹ * P + c1_sup • K + W) = -(Aᵀ * P + P * A) := by abel
  rwa [heq] at hsum

private theorem re_eig_neg_of_posDef_neg_lyapunov (hA3 : Assumption3 A L K P W c1_sup)
    (hL : L.PosDef) (hK : K.PosDef) (hc1 : 0 ≤ c1_sup)
    (μ : ℂ) (v : Fin n_d → ℂ) (hv_ne : v ≠ 0)
    (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) : μ.re < 0 := by
  change (A.map Complex.ofReal) *ᵥ v = μ • v at heig
  let u : EuclideanSpace ℝ (Fin n_d) := WithLp.toLp 2 (fun i ↦ (v i).re)
  let w : EuclideanSpace ℝ (Fin n_d) := WithLp.toLp 2 (fun i ↦ (v i).im)
  have hu_mul : A *ᵥ u.ofLp = μ.re • u.ofLp - μ.im • w.ofLp := by
    ext i
    have hi := congr_arg Complex.re (congrFun heig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.sub_apply, u, w] at hi ⊢
    exact hi
  have hw_mul : A *ᵥ w.ofLp = μ.im • u.ofLp + μ.re • w.ofLp := by
    ext i
    have hi := congr_arg Complex.im (congrFun heig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.add_apply, u, w] at hi ⊢
    linarith
  have hPu : u.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ u.ofLp)) =
      μ.re * Matrix.quadForm P u - μ.im * (u.ofLp ⬝ᵥ (P *ᵥ w.ofLp)) := by
    rw [hu_mul, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.quadForm_eq_dotProduct]
  have hPw : w.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ w.ofLp)) =
      μ.im * (w.ofLp ⬝ᵥ (P *ᵥ u.ofLp)) + μ.re * Matrix.quadForm P w := by
    rw [hw_mul, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.quadForm_eq_dotProduct]
  have hsym : u.ofLp ⬝ᵥ (P *ᵥ w.ofLp) = w.ofLp ⬝ᵥ (P *ᵥ u.ofLp) :=
    dotProduct_mulVec_symm hA3.posDef_P.isHermitian u.ofLp w.ofLp
  have hqu : Matrix.quadForm (-(Aᵀ * P + P * A)) u = -(2 * (u.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ u.ofLp)))) := by
    have h2 := two_mul_dotProduct_mulVec_add hA3.posDef_P.isHermitian A u 0
    simp only [WithLp.ofLp_zero, mulVec_zero, add_zero, dotProduct_zero, mul_zero] at h2
    rw [Matrix.quadForm_neg, ← h2]
  have hqw : Matrix.quadForm (-(Aᵀ * P + P * A)) w = -(2 * (w.ofLp ⬝ᵥ (P *ᵥ (A *ᵥ w.ofLp)))) := by
    have h2 := two_mul_dotProduct_mulVec_add hA3.posDef_P.isHermitian A w 0
    simp only [WithLp.ofLp_zero, mulVec_zero, add_zero, dotProduct_zero, mul_zero] at h2
    rw [Matrix.quadForm_neg, ← h2]
  have hnegPD := hA3.posDef_neg_lyapunov hL hK hc1
  have huw_ne : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext i
    exact Complex.ext (congrFun (congrArg WithLp.ofLp hboth.1) i)
      (congrFun (congrArg WithLp.ofLp hboth.2) i)
  have hP_pos : 0 < Matrix.quadForm P u + Matrix.quadForm P w := by
    rcases huw_ne with hu | hw
    · linarith [Matrix.quadForm_pos hA3.posDef_P hu,
        Matrix.quadForm_nonneg hA3.posDef_P.posSemidef w]
    · linarith [Matrix.quadForm_nonneg hA3.posDef_P.posSemidef u,
        Matrix.quadForm_pos hA3.posDef_P hw]
  have hneg_pos : 0 < Matrix.quadForm (-(Aᵀ * P + P * A)) u +
      Matrix.quadForm (-(Aᵀ * P + P * A)) w := by
    rcases huw_ne with hu | hw
    · linarith [Matrix.quadForm_pos hnegPD hu, Matrix.quadForm_nonneg hnegPD.posSemidef w]
    · linarith [Matrix.quadForm_nonneg hnegPD.posSemidef u, Matrix.quadForm_pos hnegPD hw]
  have hsum_neg :
      Matrix.quadForm (-(Aᵀ * P + P * A)) u + Matrix.quadForm (-(Aᵀ * P + P * A)) w =
        -(2 * μ.re * (Matrix.quadForm P u + Matrix.quadForm P w)) := by
    rw [hqu, hqw, hPu, hPw, hsym]
    ring
  nlinarith

/-- Under `Assumption3`, $L \succ 0$, $K \succ 0$, and $c^1 \ge 0$, the error matrix $A$ is
Hurwitz-stable (`Matrix.IsHurwitzStable A` from `PaperLib.Analysis.ODE.Observability`). -/
theorem isHurwitzStable (hA3 : Assumption3 A L K P W c1_sup)
    (hL : L.PosDef) (hK : K.PosDef) (hc1 : 0 ≤ c1_sup) : A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv_ne heig
  exact hA3.re_eig_neg_of_posDef_neg_lyapunov hL hK hc1 μ v hv_ne heig

/-- Under `Assumption3`, $L \succ 0$, $K \succ 0$, and $c^1 \ge 0$, every complex root $\mu$ of
the characteristic polynomial of $A$ satisfies $\mathrm{Re}(\mu) < 0$. -/
theorem isHurwitz_charpoly (hA3 : Assumption3 A L K P W c1_sup)
    (hL : L.PosDef) (hK : K.PosDef) (hc1 : 0 ≤ c1_sup) :
    ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  intro μ hμ
  rw [Matrix.eval_charpoly] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  rw [sub_mulVec] at hv_eq
  have hdiag : Matrix.scalar (Fin n_d) μ *ᵥ v = μ • v := by
    ext i; simp [Matrix.scalar_apply, Matrix.diagonal_apply, mulVec, dotProduct]
  rw [hdiag, sub_eq_zero] at hv_eq
  exact hA3.re_eig_neg_of_posDef_neg_lyapunov hL hK hc1 μ v hv_ne hv_eq.symm

end Assumption3

/-- Time derivative of $V(e(t)) = e(t)^\top P e(t)$ along solutions of the NDAE and the DNN:
$\dot{V}(e(t)) = e(t)^\top (A^\top P + P A) e(t) + 2 e(t)^\top P \phi(e(t), x_d(t), u(t), t)$. -/
theorem hasDerivAt_lyapunovV_idError {n_d n_a m n_f n_g n_B n_C : ℕ}
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    (ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (A : Matrix (Fin n_d) (Fin n_d) ℝ) {P : Matrix (Fin n_d) (Fin n_d) ℝ} (hP : P.IsHermitian)
    {S : Set ℝ} {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hndae : sys.IsNDAESolutionOn S x_d x_a u) (hdnn : dnn.IsSolutionOn S x_nn u)
    (hxa : ∀ t ∈ S, x_a t = ℓ (x_d t)) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ lyapunovV P (idError (x_d s) (x_nn s)))
      (Matrix.quadForm (Aᵀ * P + P * A) (idError (x_d t) (x_nn t)) +
        2 * ((idError (x_d t) (x_nn t)).ofLp ⬝ᵥ
          (P *ᵥ (phi sys dnn ℓ A (idError (x_d t) (x_nn t)) (x_d t) (u t)).ofLp))) t := by
  have he := hasDerivAt_idError_phi ℓ A hndae hdnn hxa ht
  have hV := hasDerivAt_quadForm hP he
  have hexp := two_mul_dotProduct_mulVec_add hP A (idError (x_d t) (x_nn t))
    (phi sys dnn ℓ A (idError (x_d t) (x_nn t)) (x_d t) (u t))
  have hfun : (fun s ↦ lyapunovV P (idError (x_d s) (x_nn s))) =
      (fun s ↦ Matrix.quadForm P (idError (x_d s) (x_nn s))) := by
    ext s; rw [lyapunovV_def]
  rw [hfun]
  simpa only [WithLp.ofLp_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, hexp] using hV

/-- Under `Assumption1` and `Assumption3`, the Lyapunov derivative satisfies both
$\dot{V}(e(t)) \le -e(t)^\top W e(t) + c^0$ and
$\dot{V}(e(t)) \le -\lambda_{\min}(P^{-1/2} W P^{-1/2})\, V(e(t)) + c^0$ for all $t \ge 0$. -/
theorem lyapunovV_deriv_le_of_assumptions {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u) {t : ℝ} (ht : 0 ≤ t) :
    let e_t := idError (x_d t) (x_nn t)
    let phi_t := phi sys dnn ℓ A e_t (x_d t) (u t)
    Matrix.quadForm (Aᵀ * P + P * A) e_t + 2 * (e_t.ofLp ⬝ᵥ (P *ᵥ phi_t.ofLp)) ≤
        -Matrix.quadForm W e_t + c0_sup ∧
      Matrix.quadForm (Aᵀ * P + P * A) e_t + 2 * (e_t.ofLp ⬝ᵥ (P *ᵥ phi_t.ofLp)) ≤
        -(isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue *
          lyapunovV P e_t + c0_sup := by
  intro e_t phi_t
  have hsec := hA1.quadForm_phi_le_sup e_t hxd_c1 hu_c1 ht
  have hyoung := matrix_young_inequality hA3.posDef_P.isHermitian hA1.posDef_L e_t phi_t
  have hmat :
      Matrix.quadForm (Aᵀ * P + P * A) e_t + Matrix.quadForm (P * L⁻¹ * P) e_t +
          c1_sup * Matrix.quadForm K e_t =
        Matrix.quadForm (Aᵀ * P + P * A + P * L⁻¹ * P + c1_sup • K) e_t := by
    simp only [Matrix.quadForm_add, Matrix.quadForm_smul]
  have hlmi := quadForm_le_neg_of_neg_posSemidef hA3.lmi_neg_posSemidef e_t
  have hray := neg_quadForm_le_neg_minEigenvalue_tildeW_mul_quadForm
    hA3.posDef_P hA3.posDef_W e_t
  rw [lyapunovV_def]
  exact ⟨by linarith, by linarith⟩

/-- Exponential decay bound on $V(e(t)) = e(t)^\top P e(t)$ along solutions under
`Assumption1` and `Assumption3`. -/
theorem quadForm_idError_exp_decay_of_assumptions {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u) (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u) {t : ℝ} (ht : 0 ≤ t) :
    let α := (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue
    Matrix.quadForm P (idError (x_d t) (x_nn t)) ≤
      Matrix.quadForm P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) +
        (c0_sup / α) * (1 - Real.exp (-α * t)) := by
  intro α
  have hα : 0 < α := minEigenvalue_tildeW_pos hA3.posDef_P hA3.posDef_W
  let V' : ℝ → ℝ := fun s ↦
    Matrix.quadForm (Aᵀ * P + P * A) (idError (x_d s) (x_nn s)) +
      2 * ((idError (x_d s) (x_nn s)).ofLp ⬝ᵥ
        (P *ᵥ (phi sys dnn ℓ A (idError (x_d s) (x_nn s)) (x_d s) (u s)).ofLp))
  have hV : ∀ s ≥ 0, HasDerivAt (fun r ↦ Matrix.quadForm P (idError (x_d r) (x_nn r))) (V' s) s :=
    fun s hs ↦ by
      have hV' := hasDerivAt_lyapunovV_idError ℓ A hA3.posDef_P.isHermitian hndae hdnn hxa hs
      have hfun : (fun r ↦ lyapunovV P (idError (x_d r) (x_nn r))) =
          (fun r ↦ Matrix.quadForm P (idError (x_d r) (x_nn r))) := by
        ext r; rw [lyapunovV_def]
      rwa [hfun] at hV'
  have hineq : ∀ s ≥ 0, V' s ≤ -α * Matrix.quadForm P (idError (x_d s) (x_nn s)) + c0_sup := by
    intro s hs
    have hd := (lyapunovV_deriv_le_of_assumptions (x_nn := x_nn) hA1 hA3 hxd_c1 hu_c1 hs).2
    rwa [lyapunovV_def] at hd
  exact lyapunov_exp_decay_bound hα hV hineq ht

/-- **Transient Exponential Error Decay Inequality**:
Under `Assumption1` and `Assumption3`, for all $t \ge 0$,
$\lambda_{\min}(P) \|e(t)\|^2 \le
V(e(0)) e^{-\lambda_{\min}(\tilde{W}) t} +
\frac{c^0}{\lambda_{\min}(\tilde{W})} e^{-\lambda_{\min}(\tilde{W}) t}
(e^{\lambda_{\min}(\tilde{W}) t} - 1)$. -/
theorem final_ineq_transient_bound {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u) (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u) {t : ℝ} (ht : 0 ≤ t) :
    let α := (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue
    hA3.posDef_P.isHermitian.minEigenvalue * ‖idError (x_d t) (x_nn t)‖ ^ 2 ≤
      lyapunovV P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) +
        (c0_sup / α) * Real.exp (-α * t) * (Real.exp (α * t) - 1) := by
  intro α
  have hdecay := quadForm_idError_exp_decay_of_assumptions hA1 hA3
    hxd_c1 hu_c1 hndae hxa hdnn ht
  have hray := minEigenvalue_mul_norm_sq_le_quadForm hA3.posDef_P.isHermitian
    (idError (x_d t) (x_nn t))
  have hexp_id : (c0_sup / α) * (1 - Real.exp (-α * t)) =
      (c0_sup / α) * Real.exp (-α * t) * (Real.exp (α * t) - 1) := by
    have hmul : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]
      have : -α * t + α * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc (c0_sup / α) * (1 - Real.exp (-α * t))
      _ = (c0_sup / α) * (Real.exp (-α * t) * Real.exp (α * t) - Real.exp (-α * t)) := by rw [hmul]
      _ = (c0_sup / α) * Real.exp (-α * t) * (Real.exp (α * t) - 1) := by ring
  rw [lyapunovV_def, ← hexp_id]
  exact hray.trans hdecay

/-- **Uniform Error Bound for Initial Conditions in the Invariant Sublevel Set**:
If $V(e(0)) \le c^0 / \lambda_{\min}(P^{-1/2} W P^{-1/2})$, then for all $t \ge 0$,
$\lambda_{\min}(P) \|e(t)\|^2 \le c^0 / \lambda_{\min}(P^{-1/2} W P^{-1/2})$. -/
theorem final_ineq_uniform_bound_of_init_le {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u) (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u)
    (hinit : lyapunovV P (idError (x_d 0) (x_nn 0)) ≤
      c0_sup / (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)
    {t : ℝ} (ht : 0 ≤ t) :
    hA3.posDef_P.isHermitian.minEigenvalue * ‖idError (x_d t) (x_nn t)‖ ^ 2 ≤
      c0_sup / (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue := by
  let α := (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue
  have hdecay := quadForm_idError_exp_decay_of_assumptions hA1 hA3
    hxd_c1 hu_c1 hndae hxa hdnn ht
  rw [lyapunovV_def] at hinit
  have hinit_mul : Matrix.quadForm P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) ≤
      (c0_sup / α) * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right hinit (Real.exp_pos _).le
  have hray := minEigenvalue_mul_norm_sq_le_quadForm hA3.posDef_P.isHermitian
    (idError (x_d t) (x_nn t))
  linarith

/-- **Proposition 1 (Asymptotic Identification Error Bound)**:
Under `Assumption1` and `Assumption3`, along solutions of the NDAE and the DNN on $[0, +\infty)$,
the identification error $e(t) = x_d(t) - x_{nn}(t)$ satisfies
$\limsup_{t \to +\infty} \|e(t)\| \le
\sqrt{c^0 / (\lambda_{\min}(P)\,\lambda_{\min}(P^{-1/2} W P^{-1/2}))}$.
In the paper's narrative, `Assumption2` is the regularity condition that justifies `Assumption1`
(see `quadForm_phi_le_of_lipschitz`), so the asymptotic bound itself follows directly from
`Assumption1` and `Assumption3` without requiring an unused `Assumption2` hypothesis. -/
theorem proposition_1_identification_error_bound {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u)
    (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u) :
    Filter.limsup (fun t ↦ ‖idError (x_d t) (x_nn t)‖) Filter.atTop ≤
      Real.sqrt
        (c0_sup /
          (hA3.posDef_P.isHermitian.minEigenvalue *
            (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)) :=
  limsup_norm_le_of_quadForm_exp_decay hA3.posDef_P
    (minEigenvalue_tildeW_pos hA3.posDef_P hA3.posDef_W) hA1.c0_sup_nonneg
    fun _ ht ↦ quadForm_idError_exp_decay_of_assumptions hA1 hA3 hxd_c1 hu_c1 hndae hxa hdnn ht

/-- **Proposition 1 for Figure 1's Coupled FNN/DNN Architecture**:
Directly transfers `proposition_1_identification_error_bound` to solutions of
`CoupledDNNArchitecture` via the exact augmentation embedding `toAugmentedDNN`.
As above, `Assumption2` enters only in establishing `Assumption1`. -/
theorem CoupledDNNArchitecture.proposition_1_identification_error_bound
    {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g}
    (arch : CoupledDNNArchitecture n_d n_a m n_B n_C)
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys arch.toAugmentedDNN ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)}
    {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u)
    (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (harch : arch.IsSolutionOn (Set.Ici 0) x_nn u) :
    Filter.limsup (fun t ↦ ‖idError (x_d t) (x_nn t)‖) Filter.atTop ≤
      Real.sqrt
        (c0_sup /
          (hA3.posDef_P.isHermitian.minEigenvalue *
            (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)) :=
  Papers.arxiv_2312_07707.proposition_1_identification_error_bound hA1 hA3 hxd_c1 hu_c1 hndae hxa
    (arch.isSolutionOn_toAugmentedDNN_iff.mpr harch)

/-- Under the hypotheses of `proposition_1_identification_error_bound`, $t \mapsto \|e(t)\|$ is
eventually bounded above along `Filter.atTop`, confirming that `Filter.limsup` is non-degenerate. -/
theorem isBoundedUnder_norm_idError {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u) (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖idError (x_d t) (x_nn t)‖) :=
  isBoundedUnder_norm_of_quadForm_exp_decay hA3.posDef_P
    (minEigenvalue_tildeW_pos hA3.posDef_P hA3.posDef_W) hA1.c0_sup_nonneg
    fun _ ht ↦ quadForm_idError_exp_decay_of_assumptions hA1 hA3 hxd_c1 hu_c1 hndae hxa hdnn ht

/-- The error norm $t \mapsto \|e(t)\|$ is cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_norm_idError {n_d : ℕ}
    (x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖idError (x_d t) (x_nn t)‖) :=
  isCoboundedUnder_norm (fun t ↦ idError (x_d t) (x_nn t))

end Papers.arxiv_2312_07707
