module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke S. Baker, Sachin Shivakumar, Dieter Armbruster, Rodrigo B. Platte, and Anatoly Zlotnik,
"Linear System Analysis and Optimal Control of Natural Gas Dynamics in Pipeline Networks",
arXiv:2305.06658 (v6), https://arxiv.org/abs/2305.06658. Original paper copyright
(c) 2023-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_06658/README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2305_06658.Defs
public import Papers.arxiv_2305_06658.TransferMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Eigenvalue and Transfer-Matrix Pole Analysis for Pipeline Networks

This module formalizes the spectral analysis of the finite-dimensional adaptive linearized state
matrix and the irrational Laplace-domain pipeline and network transfer matrices from Section 6 of
Baker, Shivakumar, Armbruster, Platte, and Zlotnik, *Linear System Analysis and Optimal Control of
Natural Gas Dynamics in Pipeline Networks* (`arXiv:2305.06658v6`).

## Main declarations

* `GasNetwork.stateEigenvalues`, `GasNetwork.mem_stateEigenvalues_iff`,
  `GasNetwork.card_stateEigenvalues`, `GasNetwork.trace_stateMatrix_eq_neg_sum_nominalBeta`,
  `GasNetwork.trace_stateMatrix_eq`, `GasNetwork.sum_stateEigenvalues_eq`,
  `GasNetwork.eigenvalueCenterOfGravity`, `GasNetwork.coe_eigenvalueCenterOfGravity_eq`,
  `GasNetwork.eigenvalueCenterOfGravity_eq_of_mu`, `GasNetwork.eigenvalueCenterOfGravity_nonpos`,
  `GasNetwork.eigenvalueCenterOfGravity_neg`,
  `GasNetwork.eigenvalueCenterOfGravity_neg_of_forall_ne_zero`: state-matrix eigenvalue multiset,
  trace identity, and center of gravity.
* `GasNetwork.pipeConductanceScale`, `GasNetwork.posDef_pipeConductanceScale`,
  `GasNetwork.simplifiedStateMatrix`,
  `GasNetwork.simplifiedStateMatrix_mulVec_eq_of_flux_balance`: conductance scaling $R$, reduced
  state matrix $-\Lambda^{-1} (R Q)^T R Q$ for $\delta = 0, \overline{\alpha} = 0,
  \overline{\mu} = 1$, and elimination of $\varphi$.
* `GasNetwork.posDef_mul_mul_self_of_posDef`,
  `GasNetwork.im_eq_zero_of_isSymm_of_aeval_charpoly_eq_zero`,
  `GasNetwork.posDef_iff_aeval_charpoly_re_pos_of_isSymm`,
  `GasNetwork.posDef_diagonal_sqrt_mul_mul_self`, `GasNetwork.diagonal_mul_eq_sqrt_conj`,
  `GasNetwork.charpoly_diagonal_mul_eq_sqrt_conj`,
  `GasNetwork.im_eq_zero_and_re_pos_of_diagonal_mul_posDef`: symmetric positive-definite spectral
  characterization and $A^{1/2} (A^{1/2} B A^{1/2}) A^{-1/2}$ similarity preliminaries.
* `GasNetwork.mulVec_signedIncidence_injective`,
  `GasNetwork.posDef_transpose_pipeConductanceScale_signedIncidence`,
  `GasNetwork.simplifiedStateMatrix_eigenvalues_real_and_neg`,
  `GasNetwork.isHurwitzStable_simplifiedStateMatrix`,
  `GasNetwork.not_hasIncomingAtWithdrawals_sinkSource`,
  `GasNetwork.not_isHurwitzStable_simplifiedStateMatrix_sinkSource`: full column rank of $Q$,
  negative real spectrum and Hurwitz stability of `simplifiedStateMatrix`, and sharpness.
* `GasNetwork.avgNominalBeta`, `GasNetwork.avgNominalBeta_eq_neg_eigenvalueCenterOfGravity_mul`,
  `GasNetwork.singlePipe_poleAsymptote_eq_eigenvalueCenterOfGravity`: equality between $-\beta / 2$
  and `eigenvalueCenterOfGravity` when $E = V_w$.
* `GasNetwork.edgePipeParams`, `GasNetwork.edgeJacobianBeta`, `GasNetwork.networkTransferMatrix`,
  `GasNetwork.networkTransferMatrix_eq_hyperbolic`,
  `GasNetwork.network_boundary_vec_eq_networkTransferMatrix_mulVec`,
  `GasNetwork.networkTransferPole`, `GasNetwork.cosh_network_propFactor_eq_zero_iff`,
  `GasNetwork.re_networkTransferPole_neg`, `GasNetwork.edgePoleAsymptote`,
  `GasNetwork.tendsto_re_networkTransferPole`, `GasNetwork.abs_edgePoleAsymptote_sub`,
  `GasNetwork.abs_edgePoleAsymptote_sub_of_uniform`,
  `GasNetwork.abs_edgePoleAsymptote_sub_of_uniform_nonneg`,
  `GasNetwork.abs_edgePoleAsymptote_sub_eq_zero_of_eq_neg`: network transfer matrix and poles.
* `GasNetwork.gunbarrelCascadeNetwork`, `GasNetwork.gunbarrelCascade_steady_flux_iff`,
  `GasNetwork.gunbarrelCascade_steady_matrix_flux_iff`,
  `GasNetwork.isHurwitzStable_simplifiedStateMatrix_gunbarrelCascade`,
  `GasNetwork.gunbarrelCascade_edgePoleAsymptote_strictMono`: 3-pipe series gunbarrel cascade.

## Source correspondence

* Section 6.1 (`sec:eigenvalues`), Proposition 2, `\eqref{eq:center_mass}`:
  `GasNetwork.stateEigenvalues`, `GasNetwork.trace_stateMatrix_eq`,
  `GasNetwork.sum_stateEigenvalues_eq`, `GasNetwork.eigenvalueCenterOfGravity`,
  `GasNetwork.eigenvalueCenterOfGravity_eq_of_mu`, `GasNetwork.eigenvalueCenterOfGravity_neg`.
* Section 6.1, `\eqref{eq:zero_input_response}` and Theorem 1: `GasNetwork.pipeConductanceScale`,
  `GasNetwork.simplifiedStateMatrix`, `GasNetwork.simplifiedStateMatrix_mulVec_eq_of_flux_balance`,
  `GasNetwork.posDef_iff_aeval_charpoly_re_pos_of_isSymm`,
  `GasNetwork.charpoly_diagonal_mul_eq_sqrt_conj`, `GasNetwork.mulVec_signedIncidence_injective`,
  `GasNetwork.simplifiedStateMatrix_eigenvalues_real_and_neg`,
  `GasNetwork.isHurwitzStable_simplifiedStateMatrix`.
* Section 6.2, `\eqref{eq:poles}` and Proposition 3: `GasNetwork.avgNominalBeta`,
  `GasNetwork.singlePipe_poleAsymptote_eq_eigenvalueCenterOfGravity`.
* Section 6.3, `\eqref{eq:network_transfer_matrix}`, `\eqref{eq:poles_network}`, and gunbarrel
  cascade: `GasNetwork.edgeJacobianBeta`, `GasNetwork.networkTransferMatrix`,
  `GasNetwork.networkTransferMatrix_eq_hyperbolic`, `GasNetwork.networkTransferPole`,
  `GasNetwork.cosh_network_propFactor_eq_zero_iff`, `GasNetwork.edgePoleAsymptote`,
  `GasNetwork.abs_edgePoleAsymptote_sub_of_uniform`,
  `GasNetwork.abs_edgePoleAsymptote_sub_eq_zero_of_eq_neg`, `GasNetwork.gunbarrelCascadeNetwork`,
  `GasNetwork.gunbarrelCascade_steady_flux_iff`.

## Formalization notes

* **Mass-matrix invertibility hypothesis in Theorem 1**: In Section 6.1 (`sec:eigenvalues`) of
  `arXiv:2305.06658v6`, Theorem 1 forms $\overline{A} = -\Lambda^{-1} (R Q)^T R Q$ by invoking
  Proposition 1 for the positive definiteness of $\Lambda$ (and omits the edge subscript $k$ on
  $|\overline{\varphi}_k|$ in $R_{kk}$). Because a connected, loopless, supply-outgoing network can
  have a singular mass matrix ($\det \Lambda = 0$ on `GasNetwork.sinkSourceWithdrawalNetwork`; see
  `Defs.lean` and `Discretization.lean`), Theorem 1 additionally requires
  `GasNetwork.HasIncomingAtWithdrawals`.
* **Signed-flux modulus in Section 6.3**: In Section 6.3 of `arXiv:2305.06658v6`, under shared
  diameter $D$, friction $\lambda$, and outlet density $\rho_0 > 0$,
  $|c_{k_1} - c_{k_2}| = \frac{\lambda}{2 D \rho_0} \bigl||\overline{\varphi}_{k_1}| -
  |\overline{\varphi}_{k_2}|\bigr|$ (`GasNetwork.abs_edgePoleAsymptote_sub_of_uniform`), which
  equals $\frac{\lambda}{2 D \rho_0} |\overline{\varphi}_{k_1} - \overline{\varphi}_{k_2}|$ when
  $\overline{\varphi}_{k_1}$ and $\overline{\varphi}_{k_2}$ have the same sign
  (`GasNetwork.abs_edgePoleAsymptote_sub_of_uniform_nonneg`) but vanishes when two pipes carry
  equal-magnitude opposite-sign fluxes (`GasNetwork.abs_edgePoleAsymptote_sub_eq_zero_of_eq_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2305_06658

open scoped Matrix

namespace GasNetwork

/-! ### 1. State-Matrix Eigenvalues, Trace Formula, and Center of Gravity -/

section StateEigenvalues
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Multiset of complex eigenvalues (with algebraic multiplicity) of the linearized network state
matrix $\overline{A}$, defined as the complex roots of its characteristic polynomial. -/
noncomputable def stateEigenvalues (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) : Multiset ℂ :=
  ((G.stateMatrix ρBar φBar μBar).map (algebraMap ℝ ℂ)).charpoly.roots
theorem stateEigenvalues_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    G.stateEigenvalues ρBar φBar μBar =
      ((G.stateMatrix ρBar φBar μBar).map (algebraMap ℝ ℂ)).charpoly.roots := rfl

/-- Membership in `stateEigenvalues` coincides with vanishing of `Polynomial.aeval` on the real
characteristic polynomial of `stateMatrix`. -/
@[simp, grind =] theorem mem_stateEigenvalues_iff (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) {z : ℂ} :
    z ∈ G.stateEigenvalues ρBar φBar μBar ↔
      Polynomial.aeval z (G.stateMatrix ρBar φBar μBar).charpoly = 0 := by
  let Ac := (G.stateMatrix ρBar φBar μBar).map (algebraMap ℝ ℂ)
  rw [G.stateEigenvalues_def, Polynomial.mem_roots Ac.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
    Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- Counting algebraic multiplicity, `stateMatrix` has `Fintype.card Vw + Fintype.card E` complex
eigenvalues. -/
@[simp, grind =] theorem card_stateEigenvalues (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    (G.stateEigenvalues ρBar φBar μBar).card = Fintype.card Vw + Fintype.card E := by
  let Ac := (G.stateMatrix ρBar φBar μBar).map (algebraMap ℝ ℂ)
  rw [G.stateEigenvalues_def, ← (IsAlgClosed.splits Ac.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum]

/-- The trace of `stateMatrix` equals the negative sum of the diagonal entries of `nominalBeta`. -/
theorem trace_stateMatrix_eq_neg_sum_nominalBeta (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    (G.stateMatrix ρBar φBar μBar).trace = -∑ k : E, G.nominalBeta ρBar φBar k k := by
  rw [G.stateMatrix_def]; simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Explicit trace formula $\mathrm{tr}(\overline{A}) = -\sum_{k \in E}
\frac{\lambda_k |\overline{\varphi}_k|}{D_k (Q_\ell \overline{\bm{\rho}})_k}$ for `stateMatrix`. -/
theorem trace_stateMatrix_eq (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    (G.stateMatrix ρBar φBar μBar).trace =
      -∑ k : E, G.friction k * |φBar k| / (G.diameter k * (G.posIncidence *ᵥ ρBar) k) := by
  rw [G.trace_stateMatrix_eq_neg_sum_nominalBeta]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [G.nominalBeta_apply_self, G.posIncidence_mulVec_apply]

/-- Sum of the complex eigenvalues of $\overline{A}$ (with algebraic multiplicity) in terms of
pipe friction factors, nominal mass fluxes, pipe diameters, and outlet withdrawal densities. -/
theorem sum_stateEigenvalues_eq (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    (G.stateEigenvalues ρBar φBar μBar).sum =
      ((-∑ k : E, G.friction k * |φBar k| /
        (G.diameter k * (G.posIncidence *ᵥ ρBar) k) : ℝ) : ℂ) := by
  have htr : ((G.stateMatrix ρBar φBar μBar).map (algebraMap ℝ ℂ)).trace =
      ((G.stateMatrix ρBar φBar μBar).trace : ℂ) := by simp [Matrix.trace, Matrix.diag]
  rw [G.stateEigenvalues_def, ← Matrix.trace_eq_sum_roots_charpoly, htr, G.trace_stateMatrix_eq]

/-- Eigenvalue center of gravity $c = \frac{\mathrm{tr}(\overline{A})}{|E| + |V_w|}$ of the
linearized network state matrix. -/
noncomputable def eigenvalueCenterOfGravity (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) : ℝ :=
  (G.stateMatrix ρBar φBar μBar).trace / (Fintype.card E + Fintype.card Vw : ℝ)
theorem eigenvalueCenterOfGravity_def (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    G.eigenvalueCenterOfGravity ρBar φBar μBar =
      (G.stateMatrix ρBar φBar μBar).trace / (Fintype.card E + Fintype.card Vw : ℝ) := rfl

/-- Over $\mathbb{C}$, `eigenvalueCenterOfGravity` equals the arithmetic mean of all complex
eigenvalues in `stateEigenvalues`. -/
theorem coe_eigenvalueCenterOfGravity_eq (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    (G.eigenvalueCenterOfGravity ρBar φBar μBar : ℂ) =
      (G.stateEigenvalues ρBar φBar μBar).sum / (Fintype.card E + Fintype.card Vw : ℂ) := by
  rw [G.eigenvalueCenterOfGravity_def, G.sum_stateEigenvalues_eq, G.trace_stateMatrix_eq]
  push_cast; rfl

/-- `eigenvalueCenterOfGravity` is independent of the nominal compressor boost profile `μBar`. -/
theorem eigenvalueCenterOfGravity_eq_of_mu (ρBar : Vw → ℝ) (φBar μ₁ μ₂ : E → ℝ) :
    G.eigenvalueCenterOfGravity ρBar φBar μ₁ = G.eigenvalueCenterOfGravity ρBar φBar μ₂ := by
  rw [G.eigenvalueCenterOfGravity_def, G.eigenvalueCenterOfGravity_def, G.trace_stateMatrix_eq,
    G.trace_stateMatrix_eq]

/-- Under nonnegative nominal withdrawal densities, `eigenvalueCenterOfGravity` is nonpositive. -/
theorem eigenvalueCenterOfGravity_nonpos {ρBar : Vw → ℝ} (hρ : ∀ j : Vw, 0 ≤ ρBar j)
    (φBar μBar : E → ℝ) : G.eigenvalueCenterOfGravity ρBar φBar μBar ≤ 0 := by
  rw [G.eigenvalueCenterOfGravity_def, G.trace_stateMatrix_eq]
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ ?_))
    (by positivity)
  rw [G.posIncidence_mulVec_apply]
  exact div_nonneg (mul_nonneg (G.friction_pos k).le (abs_nonneg _))
    (mul_nonneg (G.diameter_pos k).le (hρ (G.dstWithdrawal k)))

/-- Whenever all nominal withdrawal densities are strictly positive and at least one pipe carries a
nonzero nominal mass flux, `eigenvalueCenterOfGravity` is strictly negative. -/
theorem eigenvalueCenterOfGravity_neg {ρBar : Vw → ℝ} {φBar : E → ℝ} (μBar : E → ℝ)
    (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∃ k : E, φBar k ≠ 0) :
    G.eigenvalueCenterOfGravity ρBar φBar μBar < 0 := by
  obtain ⟨k₀, hk₀⟩ := hφ; have hcardE : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨k₀⟩
  rw [G.eigenvalueCenterOfGravity_def, G.trace_stateMatrix_eq, neg_div]
  refine neg_lt_zero.mpr (div_pos ?_ (by positivity))
  have hnonneg : ∀ k ∈ (Finset.univ : Finset E),
      0 ≤ G.friction k * |φBar k| / (G.diameter k * (G.posIncidence *ᵥ ρBar) k) := fun k _ ↦ by
    rw [G.posIncidence_mulVec_apply]
    exact div_nonneg (mul_nonneg (G.friction_pos k).le (abs_nonneg _))
      (mul_nonneg (G.diameter_pos k).le (hρ (G.dstWithdrawal k)).le)
  have hpos : 0 < G.friction k₀ * |φBar k₀| / (G.diameter k₀ * (G.posIncidence *ᵥ ρBar) k₀) := by
    rw [G.posIncidence_mulVec_apply]
    exact div_pos (mul_pos (G.friction_pos k₀) (abs_pos.mpr hk₀))
      (mul_pos (G.diameter_pos k₀) (hρ (G.dstWithdrawal k₀)))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ k₀))

end StateEigenvalues

/-- On any gas network with `[Nonempty Vs] [Nonempty Vw]`, strictly positive nominal withdrawal
densities, and nowhere-vanishing nominal pipe fluxes, `eigenvalueCenterOfGravity` is negative. -/
theorem eigenvalueCenterOfGravity_neg_of_forall_ne_zero {Vs Vw E : Type*} [Fintype Vw]
    [DecidableEq Vw] [Fintype E] [DecidableEq E] [Nonempty Vs] [Nonempty Vw]
    (G : GasNetwork Vs Vw E) {ρBar : Vw → ℝ} {φBar : E → ℝ} (μBar : E → ℝ)
    (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0) :
    G.eigenvalueCenterOfGravity ρBar φBar μBar < 0 := by
  obtain ⟨k₀⟩ := G.nonempty_edges; exact G.eigenvalueCenterOfGravity_neg μBar hρ ⟨k₀, hφ k₀⟩

/-! ### 2. Simplified System, Positive-Definite Similarity, and Spectral Stability -/

section PipeConductance
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Diagonal $E \times E$ pipe conductance scaling matrix $R$ with diagonal entries
$R_{kk} = \sqrt{\frac{\sigma^2 \pi D_k^3 (Q_\ell \overline{\bm{\rho}})_k}
{4 \ell_k \lambda_k |\overline{\varphi}_k|}}$. -/
noncomputable def pipeConductanceScale (ρBar : Vw → ℝ) (φBar : E → ℝ) : Matrix E E ℝ :=
  Matrix.diagonal fun k ↦ Real.sqrt (G.soundSpeed ^ 2 * Real.pi * (G.diameter k) ^ 3 *
    (G.posIncidence *ᵥ ρBar) k / (4 * G.length k * G.friction k * |φBar k|))
theorem pipeConductanceScale_def (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.pipeConductanceScale ρBar φBar = Matrix.diagonal fun k ↦ Real.sqrt
      (G.soundSpeed ^ 2 * Real.pi * (G.diameter k) ^ 3 * (G.posIncidence *ᵥ ρBar) k /
        (4 * G.length k * G.friction k * |φBar k|)) := rfl
@[simp, grind =] theorem pipeConductanceScale_apply_self (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.pipeConductanceScale ρBar φBar k k = Real.sqrt
      (G.soundSpeed ^ 2 * Real.pi * (G.diameter k) ^ 3 * (G.posIncidence *ᵥ ρBar) k /
        (4 * G.length k * G.friction k * |φBar k|)) := Matrix.diagonal_apply_eq _ k
theorem pipeConductanceScale_apply (ρBar : Vw → ℝ) (φBar : E → ℝ) (k₁ k₂ : E) :
    G.pipeConductanceScale ρBar φBar k₁ k₂ = if k₁ = k₂ then Real.sqrt
      (G.soundSpeed ^ 2 * Real.pi * (G.diameter k₁) ^ 3 * (G.posIncidence *ᵥ ρBar) k₁ /
        (4 * G.length k₁ * G.friction k₁ * |φBar k₁|)) else 0 := Matrix.diagonal_apply _ k₁ k₂

/-- The diagonal pipe conductance scaling matrix `pipeConductanceScale` is symmetric. -/
theorem isSymm_pipeConductanceScale (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    (G.pipeConductanceScale ρBar φBar).IsSymm := by
  rw [G.pipeConductanceScale_def]; exact Matrix.isSymm_diagonal _

/-- Whenever all nominal withdrawal densities are strictly positive and all nominal pipe fluxes are
nonzero, `pipeConductanceScale` is positive definite. -/
theorem posDef_pipeConductanceScale {ρBar : Vw → ℝ} {φBar : E → ℝ}
    (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0) :
    (G.pipeConductanceScale ρBar φBar).PosDef := by
  rw [G.pipeConductanceScale_def, Matrix.posDef_diagonal_iff]; intro k
  rw [Real.sqrt_pos, G.posIncidence_mulVec_apply]
  have hσ := G.soundSpeed_pos; have hπ := Real.pi_pos; have hD := G.diameter_pos k
  have hρk := hρ (G.dstWithdrawal k); have hℓ := G.length_pos k
  have hfric := G.friction_pos k; have hφk := abs_pos.mpr (hφ k); positivity

end PipeConductance

section SimplifiedStateMatrix
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E]
  (G : GasNetwork Vs Vw E)

/-- Reduced $V_w \times V_w$ state matrix $-\Lambda^{-1} (R Q)^T (R Q)$ of the simplified
($\delta = 0$, $\overline{\alpha} = 0$, $\overline{\mu} = 1$) linear network system. -/
noncomputable def simplifiedStateMatrix (ρBar : Vw → ℝ) (φBar : E → ℝ) : Matrix Vw Vw ℝ :=
  -G.massMatrix⁻¹ * (G.pipeConductanceScale ρBar φBar * G.signedIncidence)ᵀ *
    (G.pipeConductanceScale ρBar φBar * G.signedIncidence)
theorem simplifiedStateMatrix_def (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.simplifiedStateMatrix ρBar φBar =
      -G.massMatrix⁻¹ * (G.pipeConductanceScale ρBar φBar * G.signedIncidence)ᵀ *
        (G.pipeConductanceScale ρBar φBar * G.signedIncidence) := rfl

/-- Algebraic state elimination for the simplified system ($\delta = 0$, $\overline{\alpha} = 0$,
$\overline{\mu} = 1$): if $\overline{\bm{\rho}}_j > 0$, $\overline{\varphi}_k \ne 0$, and
$0 = -\sigma^2 L^{-1} M(1) \bm{\rho} - \overline{\beta} \varphi$, then
$(\Lambda^{-1} Q^T X) \varphi = \mathrm{simplifiedStateMatrix} \cdot \bm{\rho}$. -/
theorem simplifiedStateMatrix_mulVec_eq_of_flux_balance
    {ρBar : Vw → ℝ} {φBar : E → ℝ} (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0)
    {ρ : Vw → ℝ} {φ : E → ℝ}
    (hbal : 0 = -(G.soundSpeed ^ 2) •
        (G.lengthMatrix⁻¹ *ᵥ (G.withdrawalIncidence (fun _ ↦ 1) *ᵥ ρ)) -
      G.nominalBeta ρBar φBar *ᵥ φ) :
    (G.massMatrix⁻¹ * G.signedIncidenceᵀ * G.areaMatrix) *ᵥ φ =
      G.simplifiedStateMatrix ρBar φBar *ᵥ ρ := by
  have hXφ : G.areaMatrix *ᵥ φ = -((G.pipeConductanceScale ρBar φBar *
      G.pipeConductanceScale ρBar φBar) *ᵥ (G.signedIncidence *ᵥ ρ)) := by
    ext k; have hk := congr_fun hbal k
    rw [G.withdrawalIncidence_one_eq_signedIncidence, G.inv_lengthMatrix, G.nominalBeta_eq_diagonal,
      Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at hk
    have hσ := G.soundSpeed_pos; have hπ := Real.pi_pos
    have hD := G.diameter_pos k; have hρk := hρ (G.dstWithdrawal k)
    have hℓ := G.length_pos k; have hfric := G.friction_pos k; have hφk := abs_pos.mpr (hφ k)
    have hrad : 0 ≤ G.soundSpeed ^ 2 * Real.pi * (G.diameter k) ^ 3 * ρBar (G.dstWithdrawal k) /
        (4 * G.length k * G.friction k * |φBar k|) := by positivity
    rw [G.areaMatrix_def, G.pipeConductanceScale_def, Matrix.diagonal_mul_diagonal,
      Matrix.mulVec_diagonal, Pi.neg_apply, Matrix.mulVec_diagonal, G.area_def,
      G.posIncidence_mulVec_apply, Real.mul_self_sqrt hrad]
    have hβ_mul : G.friction k * |φBar k| / (G.diameter k * ρBar (G.dstWithdrawal k)) * φ k =
        -(G.soundSpeed ^ 2 * ((G.length k)⁻¹ * (G.signedIncidence *ᵥ ρ) k)) := by linarith
    have hD0 := hD.ne'; have hρ0 := hρk.ne'; have hℓ0 := hℓ.ne'
    have hfric0 := hfric.ne'; have hφ0 := hφk.ne'
    have hφ_eq : φ k = -(G.soundSpeed ^ 2 * G.diameter k * ρBar (G.dstWithdrawal k) *
        (G.signedIncidence *ᵥ ρ) k) / (G.length k * G.friction k * |φBar k|) := by
      apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero hfric0 hφ0) (mul_ne_zero hD0 hρ0))
      rw [hβ_mul]; field_simp
    rw [hφ_eq]; field_simp
  rw [G.simplifiedStateMatrix_def, Matrix.transpose_mul,
    (G.isSymm_pipeConductanceScale ρBar φBar).eq]
  simp only [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hXφ, Matrix.mulVec_neg]

end SimplifiedStateMatrix

section PosDefMulMul
variable {n : Type*} [Fintype n]

/-- If `A` and `B` are real positive-definite $n \times n$ matrices, then `A * B * A` is positive
definite. -/
theorem posDef_mul_mul_self_of_posDef {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (A * B * A).PosDef := by
  have hconj : (Aᴴ * B * A).PosDef := hB.conjTranspose_mul_mul_same hA.mulVec_injective
  rwa [hA.isHermitian.eq] at hconj

end PosDefMulMul

section SymmetricSimilarityPreliminaries
variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma aeval_charpoly_eq_zero_iff_exists_eigenvalue_of_isHermitian {B : Matrix n n ℝ}
    (hB : B.IsHermitian) (z : ℂ) :
    Polynomial.aeval z B.charpoly = 0 ↔ ∃ i : n, z = (hB.eigenvalues i : ℂ) := by
  rw [hB.charpoly_eq, map_prod, Finset.prod_eq_zero_iff]
  simp [Complex.coe_algebraMap, sub_eq_zero]

/-- Every complex root of the characteristic polynomial of a real symmetric matrix has zero
imaginary part. -/
theorem im_eq_zero_of_isSymm_of_aeval_charpoly_eq_zero {B : Matrix n n ℝ} (hB : B.IsSymm)
    {z : ℂ} (hz : Polynomial.aeval z B.charpoly = 0) : z.im = 0 := by
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  obtain ⟨i, rfl⟩ := (aeval_charpoly_eq_zero_iff_exists_eigenvalue_of_isHermitian hBh z).mp hz
  exact Complex.ofReal_im _

/-- A real symmetric matrix `B` is positive definite if and only if every complex root of its
characteristic polynomial has strictly positive real part. -/
theorem posDef_iff_aeval_charpoly_re_pos_of_isSymm {B : Matrix n n ℝ} (hB : B.IsSymm) :
    B.PosDef ↔ ∀ z : ℂ, Polynomial.aeval z B.charpoly = 0 → 0 < z.re := by
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [hBh.posDef_iff_eigenvalues_pos]; refine ⟨fun hpos z hz ↦ ?_, fun hre i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (aeval_charpoly_eq_zero_iff_exists_eigenvalue_of_isHermitian hBh z).mp hz
    simpa using hpos i
  · exact_mod_cast hre (hBh.eigenvalues i : ℂ)
      ((aeval_charpoly_eq_zero_iff_exists_eigenvalue_of_isHermitian hBh _).mpr ⟨i, rfl⟩)

/-- If `d : n → ℝ` has strictly positive entries and `B` is positive definite, then
`Ahalf * B * Ahalf` is positive definite where `Ahalf = Matrix.diagonal (fun i ↦ √(d i))`. -/
theorem posDef_diagonal_sqrt_mul_mul_self {d : n → ℝ} {B : Matrix n n ℝ}
    (hd : ∀ i : n, 0 < d i) (hB : B.PosDef) :
    ((Matrix.diagonal fun i ↦ Real.sqrt (d i)) * B *
      (Matrix.diagonal fun i ↦ Real.sqrt (d i))).PosDef :=
  posDef_mul_mul_self_of_posDef
    (Matrix.posDef_diagonal_iff.mpr fun i ↦ Real.sqrt_pos.mpr (hd i)) hB

/-- Similarity factorization $A B = A^{1/2} (A^{1/2} B A^{1/2}) A^{-1/2}$ for a positive diagonal
matrix $A = \mathrm{diag}(d)$. -/
theorem diagonal_mul_eq_sqrt_conj {d : n → ℝ} (hd : ∀ i : n, 0 < d i) (B : Matrix n n ℝ) :
    let Ahalf : Matrix n n ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
    let AhalfInv : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
    Matrix.diagonal d * B = Ahalf * (Ahalf * B * Ahalf) * AhalfInv := by
  intro Ahalf AhalfInv
  have hsq : Ahalf * Ahalf = Matrix.diagonal d := by
    dsimp [Ahalf]; rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt (hd i).le)
  have hinv : Ahalf * AhalfInv = 1 := by
    dsimp [Ahalf, AhalfInv]; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := n) (α := ℝ) with i
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))
  calc Matrix.diagonal d * B = (Ahalf * Ahalf) * B * (Ahalf * AhalfInv) := by
        rw [hsq, hinv, Matrix.mul_one]
    _ = Ahalf * (Ahalf * B * Ahalf) * AhalfInv := by simp only [Matrix.mul_assoc]

/-- For $A = \mathrm{diag}(d)$ with $d_i > 0$, $A B$ has the same characteristic polynomial as the
symmetric matrix $A^{1/2} B A^{1/2}$. -/
theorem charpoly_diagonal_mul_eq_sqrt_conj {d : n → ℝ} (hd : ∀ i : n, 0 < d i)
    (B : Matrix n n ℝ) :
    (Matrix.diagonal d * B).charpoly = ((Matrix.diagonal fun i ↦ Real.sqrt (d i)) * B *
      (Matrix.diagonal fun i ↦ Real.sqrt (d i))).charpoly := by
  let Ahalf : Matrix n n ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  let AhalfInv : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (d i))⁻¹
  have hinv : AhalfInv * Ahalf = 1 := by
    dsimp [Ahalf, AhalfInv]; rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := n) (α := ℝ) with i
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i))
  rw [diagonal_mul_eq_sqrt_conj hd B, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

/-- If $d_i > 0$ for all $i$ and $B$ is positive definite, every complex root $z$ of
`(Matrix.diagonal d * B).charpoly` satisfies `z.im = 0 ∧ 0 < z.re`. -/
theorem im_eq_zero_and_re_pos_of_diagonal_mul_posDef {d : n → ℝ} {B : Matrix n n ℝ}
    (hd : ∀ i : n, 0 < d i) (hB : B.PosDef) {z : ℂ}
    (hz : Polynomial.aeval z (Matrix.diagonal d * B).charpoly = 0) : z.im = 0 ∧ 0 < z.re := by
  rw [charpoly_diagonal_mul_eq_sqrt_conj hd B] at hz
  have hP := posDef_diagonal_sqrt_mul_mul_self hd hB
  have hSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  exact ⟨im_eq_zero_of_isSymm_of_aeval_charpoly_eq_zero hSymm hz,
    (posDef_iff_aeval_charpoly_re_pos_of_isSymm hSymm).mp hP z hz⟩

private lemma aeval_charpoly_neg_eq_zero_iff (M : Matrix n n ℝ) (z : ℂ) :
    Polynomial.aeval z (-M).charpoly = 0 ↔ Polynomial.aeval (-z) M.charpoly = 0 := by
  have haeval : ∀ (N : Matrix n n ℝ) (w : ℂ), Polynomial.aeval w N.charpoly =
      (Matrix.scalar n w - N.map (algebraMap ℝ ℂ)).det := fun N w ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map,
      Matrix.eval_charpoly]
  rw [haeval (-M) z, haeval M (-z)]
  have hmat : Matrix.scalar n z - (-M).map (algebraMap ℝ ℂ) =
      -(Matrix.scalar n (-z) - M.map (algebraMap ℝ ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]; ring
  rw [hmat, Matrix.det_neg, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))

end SymmetricSimilarityPreliminaries

section TheoremOneAndSharpness

/-- For any connected gas pipeline network with at least one supply node, multiplication by the
signed withdrawal incidence matrix $Q$ has trivial right kernel (full column rank). -/
theorem mulVec_signedIncidence_injective {Vs Vw E : Type*} [Fintype Vw] [Nonempty Vs]
    (G : GasNetwork Vs Vw E) : Function.Injective G.signedIncidence.mulVec := by
  classical
  intro y₁ y₂ hmul
  have hy0 : G.signedIncidence *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hmul, sub_self]
  let y : Vw → ℝ := y₁ - y₂; let yExt : Vs ⊕ Vw → ℝ := Sum.elim 0 y
  have hedge : ∀ k : E, yExt (G.src k) = yExt (G.dst k) := by
    intro k; have hk0 : (G.signedIncidence *ᵥ y) k = 0 := congr_fun hy0 k
    rw [Matrix.mulVec, dotProduct] at hk0; rcases hsrc : G.src k with i | j₀
    · have hsum : ∑ j : Vw, G.signedIncidence k j * y j = y (G.dstWithdrawal k) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (G.dstWithdrawal k))]
        have hrest : ∑ j ∈ Finset.univ.erase (G.dstWithdrawal k),
            G.signedIncidence k j * y j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hne : G.dstWithdrawal k ≠ j := (Finset.mem_erase.mp hj).1.symm; simp [hsrc, hne]
        rw [hrest, add_zero, G.signedIncidence_apply, hsrc]; simp
      rw [hsum] at hk0; rw [G.dst_eq_inr_dstWithdrawal]; simp [yExt, hk0]
    · have hj₀ : j₀ ≠ G.dstWithdrawal k := fun h ↦
        G.src_ne_inr_dstWithdrawal k (hsrc.trans (congrArg Sum.inr h))
      have hsum : ∑ j : Vw, G.signedIncidence k j * y j = y (G.dstWithdrawal k) - y j₀ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₀.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase (G.dstWithdrawal k),
            G.signedIncidence k j * y j = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hne1 : G.dstWithdrawal k ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hne2 : j₀ ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1.symm
          simp [hsrc, hne1, hne2]
        rw [hrest, add_zero, G.signedIncidence_apply, G.signedIncidence_apply, hsrc]
        simp only [Sum.inr.injEq, ↓reduceIte, ite_eq_right hj₀]; ring
      rw [hsum, sub_eq_zero] at hk0; rw [G.dst_eq_inr_dstWithdrawal]; simpa [yExt] using hk0.symm
  have hadj : ∀ {u v : Vs ⊕ Vw}, G.underlyingGraph.Adj u v → yExt u = yExt v := by
    intro u v h; rw [G.underlyingGraph_adj] at h
    rcases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩; exacts [hedge k, (hedge k).symm]
  have hwalk : ∀ {u v : Vs ⊕ Vw}, G.underlyingGraph.Walk u v → yExt u = yExt v := by
    intro u v p; induction p with | nil => rfl | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨i₀⟩ := ‹Nonempty Vs›
  have hy_eq : y = 0 := funext fun j ↦ by
    obtain ⟨p⟩ := G.connected_underlyingGraph (Sum.inl i₀) (Sum.inr j)
    simpa [yExt] using (hwalk p).symm
  exact sub_eq_zero.mp hy_eq

/-- Under `[Nonempty Vs]`, positive nominal withdrawal densities, and nowhere-vanishing nominal
pipe fluxes, the Gram matrix $(R Q)^T (R Q)$ is positive definite. -/
theorem posDef_transpose_pipeConductanceScale_signedIncidence {Vs Vw E : Type*}
    [Fintype Vw] [Fintype E] [DecidableEq E] [Nonempty Vs] (G : GasNetwork Vs Vw E)
    {ρBar : Vw → ℝ} {φBar : E → ℝ} (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0) :
    ((G.pipeConductanceScale ρBar φBar * G.signedIncidence)ᵀ *
      (G.pipeConductanceScale ρBar φBar * G.signedIncidence)).PosDef := by
  let RQ := G.pipeConductanceScale ρBar φBar * G.signedIncidence
  have hRQ_inj : Function.Injective RQ.mulVec := fun y₁ y₂ h ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    exact G.mulVec_signedIncidence_injective
      ((G.posDef_pipeConductanceScale hρ hφ).mulVec_injective h)
  have hPos : (RQᴴ * RQ).PosDef := Matrix.PosDef.conjTranspose_mul_self RQ hRQ_inj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hPos

/-- Under `[Nonempty Vs]`, `G.HasIncomingAtWithdrawals`, strictly positive nominal withdrawal
densities, and nowhere-vanishing nominal pipe fluxes, every complex root $z$ of
`(G.simplifiedStateMatrix ρBar φBar).charpoly` satisfies `z.im = 0 ∧ z.re < 0`. -/
theorem simplifiedStateMatrix_eigenvalues_real_and_neg {Vs Vw E : Type*}
    [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] [Nonempty Vs]
    (G : GasNetwork Vs Vw E) (hIn : G.HasIncomingAtWithdrawals)
    {ρBar : Vw → ℝ} {φBar : E → ℝ} (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0)
    (z : ℂ) (hz : Polynomial.aeval z (G.simplifiedStateMatrix ρBar φBar).charpoly = 0) :
    z.im = 0 ∧ z.re < 0 := by
  let B := (G.pipeConductanceScale ρBar φBar * G.signedIncidence)ᵀ *
    (G.pipeConductanceScale ρBar φBar * G.signedIncidence)
  have hB : B.PosDef := G.posDef_transpose_pipeConductanceScale_signedIncidence hρ hφ
  have hd : ∀ j : Vw, 0 < (G.withdrawalVolume j)⁻¹ :=
    fun j ↦ inv_pos.mpr (G.withdrawalVolume_pos_iff.mpr hIn j)
  have hmat : G.simplifiedStateMatrix ρBar φBar =
      -(Matrix.diagonal (fun j ↦ (G.withdrawalVolume j)⁻¹) * B) := by
    rw [G.simplifiedStateMatrix_def, hIn.inv_massMatrix, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_assoc]
  rw [hmat, aeval_charpoly_neg_eq_zero_iff] at hz
  obtain ⟨him, hre⟩ := im_eq_zero_and_re_pos_of_diagonal_mul_posDef hd hB hz
  simp only [Complex.neg_im, neg_eq_zero, Complex.neg_re, Left.neg_pos_iff] at him hre
  exact ⟨him, hre⟩

/-- Under `[Nonempty Vs]`, `G.HasIncomingAtWithdrawals`, strictly positive nominal withdrawal
densities, and nowhere-vanishing nominal pipe fluxes, `simplifiedStateMatrix` is Hurwitz stable. -/
theorem isHurwitzStable_simplifiedStateMatrix {Vs Vw E : Type*}
    [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] [Nonempty Vs]
    (G : GasNetwork Vs Vw E) (hIn : G.HasIncomingAtWithdrawals)
    {ρBar : Vw → ℝ} {φBar : E → ℝ} (hρ : ∀ j : Vw, 0 < ρBar j) (hφ : ∀ k : E, φBar k ≠ 0) :
    (G.simplifiedStateMatrix ρBar φBar).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  exact fun z hz ↦ (G.simplifiedStateMatrix_eigenvalues_real_and_neg hIn hρ hφ z hz).2

/-- The connected, loopless 3-node network `sinkSourceWithdrawalNetwork` does not satisfy
`HasIncomingAtWithdrawals` because withdrawal node `1` has no incoming pipes. -/
theorem not_hasIncomingAtWithdrawals_sinkSource :
    ¬ sinkSourceWithdrawalNetwork.HasIncomingAtWithdrawals := by
  rw [sinkSourceWithdrawalNetwork.hasIncomingAtWithdrawals_iff]; push Not; refine ⟨1, fun k ↦ ?_⟩
  have hdst : sinkSourceWithdrawalNetwork.dst k = Sum.inr 0 := rfl; rw [hdst]; decide

/-- Sharpness of `HasIncomingAtWithdrawals`: on `sinkSourceWithdrawalNetwork`, `massMatrix` is
singular ($\det \Lambda = 0$, so `massMatrix⁻¹ = 0` under Mathlib's `Matrix.nonsing_inv`
convention), and for every nominal pair $(\overline{\bm{\rho}}, \overline{\varphi})$,
$0 \in \mathbb{C}$ is a characteristic root of `simplifiedStateMatrix ρBar φBar`, which is
therefore not Hurwitz stable. -/
theorem not_isHurwitzStable_simplifiedStateMatrix_sinkSource
    (ρBar : Fin 2 → ℝ) (φBar : Fin 2 → ℝ) :
    Polynomial.aeval (0 : ℂ)
        (sinkSourceWithdrawalNetwork.simplifiedStateMatrix ρBar φBar).charpoly = 0 ∧
      ¬ (sinkSourceWithdrawalNetwork.simplifiedStateMatrix ρBar φBar).IsHurwitzStable := by
  have hnotPos : ¬ sinkSourceWithdrawalNetwork.massMatrix.PosDef :=
    sinkSourceWithdrawalNetwork.posDef_massMatrix_iff.not.mpr
      not_hasIncomingAtWithdrawals_sinkSource
  have hpsd : sinkSourceWithdrawalNetwork.massMatrix.PosSemidef := by
    rw [sinkSourceWithdrawalNetwork.massMatrix_eq_diagonal, Matrix.posSemidef_diagonal_iff]
    exact sinkSourceWithdrawalNetwork.withdrawalVolume_nonneg
  have hnotUnit : ¬ IsUnit sinkSourceWithdrawalNetwork.massMatrix.det := by
    rw [isUnit_iff_ne_zero]; exact fun hdet ↦ hnotPos (hpsd.posDef_iff_det_ne_zero.mpr hdet)
  have hinv0 : sinkSourceWithdrawalNetwork.massMatrix⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ hnotUnit
  have hmat0 : sinkSourceWithdrawalNetwork.simplifiedStateMatrix ρBar φBar = 0 := by
    rw [sinkSourceWithdrawalNetwork.simplifiedStateMatrix_def, hinv0, neg_zero, Matrix.zero_mul,
      Matrix.zero_mul]
  have hroot0 : Polynomial.aeval (0 : ℂ)
      (sinkSourceWithdrawalNetwork.simplifiedStateMatrix ρBar φBar).charpoly = 0 := by
    rw [hmat0, Matrix.charpoly_zero, Fintype.card_fin, map_pow, Polynomial.aeval_X]; norm_num
  refine ⟨hroot0, fun hHurwitz ↦ ?_⟩
  have hlt := Matrix.isHurwitzStable_iff.mp hHurwitz 0 hroot0; simp at hlt

end TheoremOneAndSharpness

/-! ### 3. Average Friction-Flux Jacobian and Single-Pipe Pole-Asymptote Alignment -/

section AvgNominalBeta
variable {Vs Vw E : Type*} [Fintype Vw] [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Arithmetic mean $\beta = \frac{1}{|E|} \sum_{k \in E} \overline{\beta}_{kk}$ of the diagonal
components of the nominal friction-flux Jacobian matrix $\overline{\beta}$. -/
noncomputable def avgNominalBeta (ρBar : Vw → ℝ) (φBar : E → ℝ) : ℝ :=
  (∑ k : E, G.nominalBeta ρBar φBar k k) / (Fintype.card E : ℝ)
theorem avgNominalBeta_def (ρBar : Vw → ℝ) (φBar : E → ℝ) :
    G.avgNominalBeta ρBar φBar =
      (∑ k : E, G.nominalBeta ρBar φBar k k) / (Fintype.card E : ℝ) := rfl

end AvgNominalBeta

section SinglePipePoleAsymptote
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq Vw] [Fintype E] [DecidableEq E] [Nonempty E]
  (G : GasNetwork Vs Vw E)

/-- On a gas network with `[Nonempty E]`, `avgNominalBeta` satisfies
$\beta = -c \frac{|E| + |V_w|}{|E|}$. -/
theorem avgNominalBeta_eq_neg_eigenvalueCenterOfGravity_mul
    (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    G.avgNominalBeta ρBar φBar = -G.eigenvalueCenterOfGravity ρBar φBar μBar *
      ((Fintype.card E + Fintype.card Vw : ℝ) / (Fintype.card E : ℝ)) := by
  have hden : (Fintype.card E + Fintype.card Vw : ℝ) ≠ 0 := by
    have : 0 < Fintype.card E := Fintype.card_pos; positivity
  rw [G.avgNominalBeta_def, G.eigenvalueCenterOfGravity_def,
    G.trace_stateMatrix_eq_neg_sum_nominalBeta]; field_simp

/-- Whenever `E` is nonempty and `Fintype.card E = Fintype.card Vw`, $-\beta / 2$ equals
`G.eigenvalueCenterOfGravity ρBar φBar μBar`, and the real parts of
`pipeTransferPole P (G.avgNominalBeta ρBar φBar) posSign m` converge to
`G.eigenvalueCenterOfGravity ρBar φBar μBar` as $m \to \infty$. -/
theorem singlePipe_poleAsymptote_eq_eigenvalueCenterOfGravity
    (hCard : Fintype.card E = Fintype.card Vw) (ρBar : Vw → ℝ) (φBar μBar : E → ℝ) :
    -G.avgNominalBeta ρBar φBar / 2 = G.eigenvalueCenterOfGravity ρBar φBar μBar ∧
      ∀ (P : PipeParams) (posSign : Bool),
        Filter.Tendsto
          (fun m : ℕ ↦ (pipeTransferPole P (G.avgNominalBeta ρBar φBar) posSign m).re)
          Filter.atTop (nhds (G.eigenvalueCenterOfGravity ρBar φBar μBar)) := by
  have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : -G.avgNominalBeta ρBar φBar / 2 = G.eigenvalueCenterOfGravity ρBar φBar μBar := by
    rw [G.avgNominalBeta_eq_neg_eigenvalueCenterOfGravity_mul ρBar φBar μBar, hCard]
    have hVw : (Fintype.card Vw : ℝ) ≠ 0 := hCard ▸ hE; field_simp; ring
  exact ⟨heq, fun P posSign ↦
    heq ▸ tendsto_re_pipeTransferPole P (G.avgNominalBeta ρBar φBar) posSign⟩

end SinglePipePoleAsymptote

/-! ### 4. Network Transfer Matrix, Edgewise Pole Asymptotes, and Gunbarrel Cascade -/

section EdgePipeParams
variable {Vs Vw E : Type*} (G : GasNetwork Vs Vw E)

/-- Single-pipe parameter bundle `PipeParams` associated with pipeline segment `k : E` of `G`. -/
def edgePipeParams (k : E) : PipeParams :=
  ⟨G.length k, G.diameter k, G.friction k, G.soundSpeed, G.length_pos k, G.diameter_pos k,
    G.friction_pos k, G.soundSpeed_pos⟩
theorem edgePipeParams_def (k : E) :
    G.edgePipeParams k = ⟨G.length k, G.diameter k, G.friction k, G.soundSpeed, G.length_pos k,
      G.diameter_pos k, G.friction_pos k, G.soundSpeed_pos⟩ := rfl
@[simp, grind =] theorem edgePipeParams_length (k : E) :
    (G.edgePipeParams k).length = G.length k := rfl
@[simp, grind =] theorem edgePipeParams_diameter (k : E) :
    (G.edgePipeParams k).diameter = G.diameter k := rfl
@[simp, grind =] theorem edgePipeParams_friction (k : E) :
    (G.edgePipeParams k).friction = G.friction k := rfl
@[simp, grind =] theorem edgePipeParams_soundSpeed (k : E) :
    (G.edgePipeParams k).soundSpeed = G.soundSpeed := rfl
/-- Cross-sectional area of `G.edgePipeParams k` equals `G.area k`. -/
@[grind =] theorem edgePipeParams_area (k : E) :
    (G.edgePipeParams k).area = G.area k := by rw [PipeParams.area_def, G.area_def]; rfl

end EdgePipeParams

section EdgeBetaAndPoles
variable {Vs Vw E : Type*} [Fintype Vw] (G : GasNetwork Vs Vw E)

/-- Edgewise friction-flux Jacobian parameter
$\beta_k = \frac{\lambda_k |\overline{\varphi}_k|}{D_k (Q_\ell \overline{\bm{\rho}})_k}$. -/
noncomputable def edgeJacobianBeta (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) : ℝ :=
  G.friction k * |φBar k| / (G.diameter k * (G.posIncidence *ᵥ ρBar) k)
theorem edgeJacobianBeta_def (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.edgeJacobianBeta ρBar φBar k =
      G.friction k * |φBar k| / (G.diameter k * (G.posIncidence *ᵥ ρBar) k) := rfl

/-- `edgeJacobianBeta` agrees with `pipeJacobianBeta` on `G.edgePipeParams k`. -/
theorem edgeJacobianBeta_eq_pipeJacobianBeta (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.edgeJacobianBeta ρBar φBar k =
      pipeJacobianBeta (G.edgePipeParams k) ((G.posIncidence *ᵥ ρBar) k) (φBar k) := by
  rw [G.edgeJacobianBeta_def, pipeJacobianBeta_def]; rfl

/-- Whenever `0 < ρBar (G.dstWithdrawal k)` and `φBar k ≠ 0`, `edgeJacobianBeta` is positive. -/
theorem edgeJacobianBeta_pos {ρBar : Vw → ℝ} {φBar : E → ℝ} {k : E}
    (hρ : 0 < ρBar (G.dstWithdrawal k)) (hφ : φBar k ≠ 0) :
    0 < G.edgeJacobianBeta ρBar φBar k := by
  rw [G.edgeJacobianBeta_eq_pipeJacobianBeta, G.posIncidence_mulVec_apply]
  exact pipeJacobianBeta_pos (G.edgePipeParams k) hρ hφ

/-- Closed-form pole $\zeta_k^{\pm}(m)$ in the $k$-th and $(|E| + k)$-th rows of the inertial
($\delta = 1$, $\alpha = 0$) network transfer matrix. -/
noncomputable def networkTransferPole (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E)
    (posSign : Bool) (m : ℕ) : ℂ :=
  pipeTransferPole (G.edgePipeParams k) (G.edgeJacobianBeta ρBar φBar k) posSign m
theorem networkTransferPole_def (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E)
    (posSign : Bool) (m : ℕ) :
    G.networkTransferPole ρBar φBar k posSign m =
      pipeTransferPole (G.edgePipeParams k) (G.edgeJacobianBeta ρBar φBar k) posSign m := rfl

/-- Explicit radical formula for `networkTransferPole`. -/
theorem networkTransferPole_eq (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E)
    (posSign : Bool) (m : ℕ) :
    G.networkTransferPole ρBar φBar k posSign m = -(G.edgeJacobianBeta ρBar φBar k : ℂ) / 2 +
      (if posSign then (1 : ℂ) else -1) * Complex.I * complexSqrt
        ((((Real.pi * G.soundSpeed / (2 * G.length k)) ^ 2 * (2 * (m : ℝ) + 1) ^ 2 -
          (G.edgeJacobianBeta ρBar φBar k / 2) ^ 2 : ℝ) : ℂ)) := by
  rw [G.networkTransferPole_def, pipeTransferPole_def]; simp

/-- Complete characterization of the $k$-th pipe hyperbolic denominator zeros in the inertial
($\delta = 1$, $\alpha = 0$) network transfer matrix. -/
theorem cosh_network_propFactor_eq_zero_iff (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) (s : ℂ) :
    Complex.cosh ((G.length k : ℂ) *
      propFactor (G.edgePipeParams k) 1 0 (G.edgeJacobianBeta ρBar φBar k) s) = 0 ↔
      ∃ (posSign : Bool) (m : ℕ), s = G.networkTransferPole ρBar φBar k posSign m := by
  simpa [G.networkTransferPole_def] using
    cosh_mul_propFactor_eq_zero_iff (G.edgePipeParams k) (G.edgeJacobianBeta ρBar φBar k) s

/-- Whenever `0 < ρBar (G.dstWithdrawal k)` and `φBar k ≠ 0`, every `networkTransferPole` of pipe
`k` has strictly negative real part. -/
theorem re_networkTransferPole_neg {ρBar : Vw → ℝ} {φBar : E → ℝ} {k : E}
    (hρ : 0 < ρBar (G.dstWithdrawal k)) (hφ : φBar k ≠ 0) (posSign : Bool) (m : ℕ) :
    (G.networkTransferPole ρBar φBar k posSign m).re < 0 := by
  rw [G.networkTransferPole_def]
  exact re_pipeTransferPole_neg (G.edgePipeParams k) (G.edgeJacobianBeta_pos hρ hφ) posSign m

/-- Real-axis intersection $c_k = -\beta_k / 2$ of the imaginary pole asymptote of pipe $k$. -/
noncomputable def edgePoleAsymptote (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) : ℝ :=
  -G.edgeJacobianBeta ρBar φBar k / 2
theorem edgePoleAsymptote_def (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.edgePoleAsymptote ρBar φBar k = -G.edgeJacobianBeta ρBar φBar k / 2 := rfl

/-- As $m \to \infty$, `(G.networkTransferPole ρBar φBar k posSign m).re` converges to
`G.edgePoleAsymptote ρBar φBar k`. -/
theorem tendsto_re_networkTransferPole (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) (posSign : Bool) :
    Filter.Tendsto (fun m : ℕ ↦ (G.networkTransferPole ρBar φBar k posSign m).re)
      Filter.atTop (nhds (G.edgePoleAsymptote ρBar φBar k)) := by
  rw [G.edgePoleAsymptote_def]
  simpa [G.networkTransferPole_def] using
    tendsto_re_pipeTransferPole (G.edgePipeParams k) (G.edgeJacobianBeta ρBar φBar k) posSign

/-- Distance $|c_{k_1} - c_{k_2}| = |\beta_{k_1} - \beta_{k_2}| / 2$ between pipe pole asymptotes.
-/
theorem abs_edgePoleAsymptote_sub (ρBar : Vw → ℝ) (φBar : E → ℝ) (k₁ k₂ : E) :
    |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| =
      |G.edgeJacobianBeta ρBar φBar k₁ - G.edgeJacobianBeta ρBar φBar k₂| / 2 := by
  rw [G.edgePoleAsymptote_def, G.edgePoleAsymptote_def,
    show -G.edgeJacobianBeta ρBar φBar k₁ / 2 - -G.edgeJacobianBeta ρBar φBar k₂ / 2 =
      -(G.edgeJacobianBeta ρBar φBar k₁ - G.edgeJacobianBeta ρBar φBar k₂) / 2 by ring,
    abs_div, abs_neg]; norm_num

/-- Under shared diameter $D$, friction $\lambda$, and outlet density $\rho_0 > 0$,
$|c_{k_1} - c_{k_2}| = \frac{\lambda}{2 D \rho_0} \bigl||\overline{\varphi}_{k_1}| -
|\overline{\varphi}_{k_2}|\bigr|$. -/
theorem abs_edgePoleAsymptote_sub_of_uniform (ρBar : Vw → ℝ) (φBar : E → ℝ)
    {k₁ k₂ : E} {D lam ρ₀ : ℝ} (hD₁ : G.diameter k₁ = D) (hD₂ : G.diameter k₂ = D)
    (hlam₁ : G.friction k₁ = lam) (hlam₂ : G.friction k₂ = lam)
    (hρ₁ : (G.posIncidence *ᵥ ρBar) k₁ = ρ₀) (hρ₂ : (G.posIncidence *ᵥ ρBar) k₂ = ρ₀)
    (hρ₀ : 0 < ρ₀) :
    |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| =
      (lam / (2 * D * ρ₀)) * |(|φBar k₁| - |φBar k₂|)| := by
  have hD_pos : 0 < D := hD₁ ▸ G.diameter_pos k₁
  have hlam_pos : 0 < lam := hlam₁ ▸ G.friction_pos k₁
  rw [G.abs_edgePoleAsymptote_sub, G.edgeJacobianBeta_def, G.edgeJacobianBeta_def, hD₁, hD₂,
    hlam₁, hlam₂, hρ₁, hρ₂,
    show (lam * |φBar k₁| / (D * ρ₀) - lam * |φBar k₂| / (D * ρ₀)) =
      (lam / (D * ρ₀)) * (|φBar k₁| - |φBar k₂|) by ring,
    abs_mul, abs_of_pos (div_pos hlam_pos (mul_pos hD_pos hρ₀))]; ring

/-- Specialization of `abs_edgePoleAsymptote_sub_of_uniform` to nonnegative nominal fluxes. -/
theorem abs_edgePoleAsymptote_sub_of_uniform_nonneg (ρBar : Vw → ℝ) (φBar : E → ℝ)
    {k₁ k₂ : E} {D lam ρ₀ : ℝ} (hD₁ : G.diameter k₁ = D) (hD₂ : G.diameter k₂ = D)
    (hlam₁ : G.friction k₁ = lam) (hlam₂ : G.friction k₂ = lam)
    (hρ₁ : (G.posIncidence *ᵥ ρBar) k₁ = ρ₀) (hρ₂ : (G.posIncidence *ᵥ ρBar) k₂ = ρ₀)
    (hρ₀ : 0 < ρ₀) (hφ₁ : 0 ≤ φBar k₁) (hφ₂ : 0 ≤ φBar k₂) :
    |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| =
      (lam / (2 * D * ρ₀)) * |φBar k₁ - φBar k₂| := by
  rw [G.abs_edgePoleAsymptote_sub_of_uniform ρBar φBar hD₁ hD₂ hlam₁ hlam₂ hρ₁ hρ₂ hρ₀,
    abs_of_nonneg hφ₁, abs_of_nonneg hφ₂]

/-- When two pipes share diameter $D$, friction $\lambda$, and outlet density $\rho_0 > 0$ and
carry nonzero opposite-sign fluxes $\overline{\varphi}_{k_2} = -\overline{\varphi}_{k_1} \ne 0$,
$|c_{k_1} - c_{k_2}| = 0 \ne \frac{\lambda}{2 D \rho_0} |\overline{\varphi}_{k_1} -
\overline{\varphi}_{k_2}|$. -/
theorem abs_edgePoleAsymptote_sub_eq_zero_of_eq_neg (ρBar : Vw → ℝ) (φBar : E → ℝ)
    {k₁ k₂ : E} {D lam ρ₀ : ℝ} (hD₁ : G.diameter k₁ = D) (hD₂ : G.diameter k₂ = D)
    (hlam₁ : G.friction k₁ = lam) (hlam₂ : G.friction k₂ = lam)
    (hρ₁ : (G.posIncidence *ᵥ ρBar) k₁ = ρ₀) (hρ₂ : (G.posIncidence *ᵥ ρBar) k₂ = ρ₀)
    (hρ₀ : 0 < ρ₀) (hφ₁ : φBar k₁ ≠ 0) (hφ₂ : φBar k₂ = -φBar k₁) :
    |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| = 0 ∧
      |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| ≠
        (lam / (2 * D * ρ₀)) * |φBar k₁ - φBar k₂| := by
  have hD_pos : 0 < D := hD₁ ▸ G.diameter_pos k₁
  have hlam_pos : 0 < lam := hlam₁ ▸ G.friction_pos k₁
  have h0 : |G.edgePoleAsymptote ρBar φBar k₁ - G.edgePoleAsymptote ρBar φBar k₂| = 0 := by
    rw [G.abs_edgePoleAsymptote_sub_of_uniform ρBar φBar hD₁ hD₂ hlam₁ hlam₂ hρ₁ hρ₂ hρ₀,
      hφ₂, abs_neg, sub_self, abs_zero, mul_zero]
  have hdiff : φBar k₁ - φBar k₂ ≠ 0 := by
    rw [hφ₂, sub_neg_eq_add, ← two_mul]; exact mul_ne_zero two_ne_zero hφ₁
  have hpos : 0 < (lam / (2 * D * ρ₀)) * |φBar k₁ - φBar k₂| :=
    mul_pos (div_pos hlam_pos (by positivity)) (abs_pos.mpr hdiff)
  exact ⟨h0, h0 ▸ hpos.ne⟩

end EdgeBetaAndPoles

section NetworkTransferMatrix
variable {Vs Vw E : Type*} [Fintype Vw] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- Block-diagonal $(E \oplus E) \times (E \oplus E)$ Laplace-domain network transfer matrix
mapping $(\bm{P}^0, \bm{\Phi}^\ell)$ to $(\bm{P}^\ell, \bm{\Phi}^0)$ for $\alpha = 0$ and
$\beta_k = \text{edgeJacobianBeta}$. -/
noncomputable def networkTransferMatrix (δ : ℝ) (ρBar : Vw → ℝ) (φBar : E → ℝ) (s : ℂ) :
    Matrix (E ⊕ E) (E ⊕ E) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun k ↦
      pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 0 0)
    (Matrix.diagonal fun k ↦
      pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 0 1)
    (Matrix.diagonal fun k ↦
      pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 1 0)
    (Matrix.diagonal fun k ↦
      pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 1 1)
theorem networkTransferMatrix_def (δ : ℝ) (ρBar : Vw → ℝ) (φBar : E → ℝ) (s : ℂ) :
    G.networkTransferMatrix δ ρBar φBar s = Matrix.fromBlocks
      (Matrix.diagonal fun k ↦
        pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 0 0)
      (Matrix.diagonal fun k ↦
        pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 0 1)
      (Matrix.diagonal fun k ↦
        pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 1 0)
      (Matrix.diagonal fun k ↦
        pipeTransferMatrix (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s 1 1) := rfl

/-- Hyperbolic diagonal-block representation of `networkTransferMatrix` when $s \ne 0$ and each
pipe's series impedance $\delta s + \beta_k$ is nonzero. -/
theorem networkTransferMatrix_eq_hyperbolic (δ : ℝ) (ρBar : Vw → ℝ) (φBar : E → ℝ) {s : ℂ}
    (hs : s ≠ 0) (hz : ∀ k : E, seriesImpedance δ (G.edgeJacobianBeta ρBar φBar k) s ≠ 0) :
    G.networkTransferMatrix δ ρBar φBar s = Matrix.fromBlocks
      (Matrix.diagonal fun k ↦ (Complex.cosh ((G.length k : ℂ) *
        propFactor (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s))⁻¹)
      (Matrix.diagonal fun k ↦ -(charImpedance (G.edgePipeParams k) δ
          (G.edgeJacobianBeta ρBar φBar k) s / (G.soundSpeed : ℂ)) *
        Complex.tanh ((G.length k : ℂ) *
          propFactor (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s))
      (Matrix.diagonal fun k ↦ ((G.soundSpeed : ℂ) / charImpedance (G.edgePipeParams k) δ
          (G.edgeJacobianBeta ρBar φBar k) s) *
        Complex.tanh ((G.length k : ℂ) *
          propFactor (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s))
      (Matrix.diagonal fun k ↦ (Complex.cosh ((G.length k : ℂ) *
        propFactor (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s))⁻¹) := by
  rw [G.networkTransferMatrix_def]
  congr 1 <;> refine congrArg Matrix.diagonal (funext fun k ↦ ?_) <;>
    (rw [pipeTransferMatrix_alpha_zero_eq (G.edgePipeParams k) δ
      (G.edgeJacobianBeta ρBar φBar k) hs (hz k)]; rfl)
end NetworkTransferMatrix

section NetworkTransferFiniteEdges
variable {Vs Vw E : Type*} [Fintype Vw] [Fintype E] [DecidableEq E] (G : GasNetwork Vs Vw E)

/-- On a finite edge set, `edgeJacobianBeta` equals the $k$-th diagonal entry of `nominalBeta`. -/
theorem nominalBeta_apply_self_eq_edgeJacobianBeta (ρBar : Vw → ℝ) (φBar : E → ℝ) (k : E) :
    G.nominalBeta ρBar φBar k k = G.edgeJacobianBeta ρBar φBar k := by
  rw [G.nominalBeta_apply_self, G.edgeJacobianBeta_def, G.posIncidence_mulVec_apply]

/-- Concatenated input-to-output Laplace boundary relation across all network pipes for classical
frequency-domain solutions with $\alpha = 0$ and $\beta_k = \text{edgeJacobianBeta}$. -/
theorem network_boundary_vec_eq_networkTransferMatrix_mulVec
    {δ : ℝ} {ρBar : Vw → ℝ} {φBar : E → ℝ} {s : ℂ} {Ps Φs : E → ℝ → ℂ}
    (hsol : ∀ k : E, IsLinearFreqDomainSolution (G.edgePipeParams k) δ 0
      (G.edgeJacobianBeta ρBar φBar k) s (Ps k) (Φs k))
    (hγ : ∀ k : E, propFactor (G.edgePipeParams k) δ 0 (G.edgeJacobianBeta ρBar φBar k) s ≠ 0)
    (ha22 : ∀ k : E, transferCoeffPhiPhi (G.edgePipeParams k) δ 0
      (G.edgeJacobianBeta ρBar φBar k) s (G.length k) ≠ 0) :
    Sum.elim (fun k ↦ Ps k (G.length k)) (fun k ↦ Φs k 0) =
      G.networkTransferMatrix δ ρBar φBar s *ᵥ
        Sum.elim (fun k ↦ Ps k 0) (fun k ↦ Φs k (G.length k)) := by
  rw [G.networkTransferMatrix_def, Matrix.fromBlocks_mulVec]; ext u; rcases u with k | k
  · have hk := congr_fun (boundary_vec_eq_pipeTransferMatrix_mulVec (hsol k) (hγ k) (ha22 k)) 0
    simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec_diagonal]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hk
  · have hk := congr_fun (boundary_vec_eq_pipeTransferMatrix_mulVec (hsol k) (hγ k) (ha22 k)) 1
    simp only [Sum.elim_inr, Pi.add_apply, Matrix.mulVec_diagonal]
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hk

end NetworkTransferFiniteEdges

section GunbarrelCascade

/-- Three-pipe series gunbarrel cascade (`0_s → 0_w → 1_w → 2_w`) formed by splitting the 100 km
benchmark pipe ($D = 0.75\text{ m}$, $\lambda = 0.01$, $\sigma = 377\text{ m/s}$) into three equal
segments of length $100000 / 3\text{ m}$. -/
noncomputable def gunbarrelCascadeNetwork : GasNetwork (Fin 1) (Fin 3) (Fin 3) where
  src k := match k with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1
  dst k := Sum.inr k
  compressors := ∅
  length _ := 100000 / 3
  diameter _ := 3 / 4
  friction _ := 1 / 100
  soundSpeed := 377
  loopless k := by fin_cases k <;> decide
  supply_outgoing _ _ h := by cases h
  connected := (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨(Sum.inl 0 : Fin 1 ⊕ Fin 3), fun u ↦ by
      let rel : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3 → Prop := fun a b ↦ ∃ k : Fin 3,
        (match k with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1) = a ∧ Sum.inr k = b
      have h0 : (SimpleGraph.fromRel rel).Adj (Sum.inl 0) (Sum.inr 0) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨0, rfl, rfl⟩⟩
      have h1 : (SimpleGraph.fromRel rel).Adj (Sum.inr 0) (Sum.inr 1) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨1, rfl, rfl⟩⟩
      have h2 : (SimpleGraph.fromRel rel).Adj (Sum.inr 1) (Sum.inr 2) :=
        (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl ⟨2, rfl, rfl⟩⟩
      rcases u with i | j
      · fin_cases i; exact SimpleGraph.Reachable.refl _
      · fin_cases j; exacts [h0.reachable, h0.reachable.trans h1.reachable,
          (h0.reachable.trans h1.reachable).trans h2.reachable]⟩
  length_pos _ := by norm_num
  diameter_pos _ := by norm_num
  friction_pos _ := by norm_num
  soundSpeed_pos := by norm_num
@[simp, grind =] theorem gunbarrelCascadeNetwork_dst (k : Fin 3) :
    gunbarrelCascadeNetwork.dst k = Sum.inr k := rfl
@[simp, grind =] theorem gunbarrelCascadeNetwork_dstWithdrawal (k : Fin 3) :
    gunbarrelCascadeNetwork.dstWithdrawal k = k :=
  gunbarrelCascadeNetwork.dstWithdrawal_eq_iff.mpr rfl
@[simp, grind =] theorem gunbarrelCascadeNetwork_length (k : Fin 3) :
    gunbarrelCascadeNetwork.length k = 100000 / 3 := rfl
@[simp, grind =] theorem gunbarrelCascadeNetwork_diameter (k : Fin 3) :
    gunbarrelCascadeNetwork.diameter k = 3 / 4 := rfl
@[simp, grind =] theorem gunbarrelCascadeNetwork_friction (k : Fin 3) :
    gunbarrelCascadeNetwork.friction k = 1 / 100 := rfl
@[simp, grind =] theorem gunbarrelCascadeNetwork_soundSpeed :
    gunbarrelCascadeNetwork.soundSpeed = 377 := rfl

/-- Every withdrawal node in `gunbarrelCascadeNetwork` has an incoming pipe (`k ↦ k`). -/
theorem hasIncomingAtWithdrawals_gunbarrelCascadeNetwork :
    gunbarrelCascadeNetwork.HasIncomingAtWithdrawals :=
  gunbarrelCascadeNetwork.hasIncomingAtWithdrawals_iff.mpr fun j ↦ ⟨j, rfl⟩

private lemma gunbarrelCascadeNetwork_area_eq (k₁ k₂ : Fin 3) :
    gunbarrelCascadeNetwork.area k₁ = gunbarrelCascadeNetwork.area k₂ := by
  rw [gunbarrelCascadeNetwork.area_def, gunbarrelCascadeNetwork.area_def]; simp
private lemma gunbarrelCascadeNetwork_incomingEdges (j : Fin 3) :
    gunbarrelCascadeNetwork.incomingEdges (Sum.inr j) = {j} := by ext k; simp [eq_comm]
private lemma gunbarrelCascadeNetwork_outgoingEdges (j : Fin 3) :
    gunbarrelCascadeNetwork.outgoingEdges (Sum.inr j) =
      match j with | 0 => {1} | 1 => {2} | 2 => ∅ := by
  fin_cases j <;>
    (ext k; rw [gunbarrelCascadeNetwork.mem_outgoingEdges_iff]; fin_cases k <;> decide)

/-- Steady nodal mass-flow conservation on `gunbarrelCascadeNetwork`: for area-normalized
withdrawal mass fluxes $(500, 200, 70)$, the steady boundary balance holds at all withdrawal nodes
if and only if $\varphi = (770, 270, 70)$. -/
theorem gunbarrelCascade_steady_flux_iff (φ : Fin 3 → ℝ) :
    (∀ j : Fin 3,
      gunbarrelCascadeNetwork.area j * (![500, 200, 70] : Fin 3 → ℝ) j =
        (∑ k ∈ gunbarrelCascadeNetwork.incomingEdges (Sum.inr j),
          gunbarrelCascadeNetwork.area k * φ k) -
        ∑ k ∈ gunbarrelCascadeNetwork.outgoingEdges (Sum.inr j),
          gunbarrelCascadeNetwork.area k * φ k) ↔ φ = ![770, 270, 70] := by
  have hχ : 0 < gunbarrelCascadeNetwork.area 0 := gunbarrelCascadeNetwork.area_pos 0
  have harea : ∀ k : Fin 3, gunbarrelCascadeNetwork.area k = gunbarrelCascadeNetwork.area 0 :=
    fun k ↦ gunbarrelCascadeNetwork_area_eq k 0
  let nodeEq (j : Fin 3) : Prop :=
    gunbarrelCascadeNetwork.area j * (![500, 200, 70] : Fin 3 → ℝ) j =
      (∑ k ∈ gunbarrelCascadeNetwork.incomingEdges (Sum.inr j),
        gunbarrelCascadeNetwork.area k * φ k) -
      ∑ k ∈ gunbarrelCascadeNetwork.outgoingEdges (Sum.inr j),
        gunbarrelCascadeNetwork.area k * φ k
  have heq0 : nodeEq 0 ↔ 500 = φ 0 - φ 1 := by
    dsimp [nodeEq]; rw [gunbarrelCascadeNetwork_incomingEdges,
      gunbarrelCascadeNetwork_outgoingEdges, Finset.sum_singleton, Finset.sum_singleton, harea 0,
      harea 1, ← mul_sub, mul_right_inj' hχ.ne']
  have heq1 : nodeEq 1 ↔ 200 = φ 1 - φ 2 := by
    dsimp [nodeEq]; rw [gunbarrelCascadeNetwork_incomingEdges,
      gunbarrelCascadeNetwork_outgoingEdges, Finset.sum_singleton, Finset.sum_singleton, harea 1,
      harea 2, ← mul_sub, mul_right_inj' hχ.ne']
  have heq2 : nodeEq 2 ↔ 70 = φ 2 := by
    dsimp [nodeEq]; rw [gunbarrelCascadeNetwork_incomingEdges,
      gunbarrelCascadeNetwork_outgoingEdges, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      harea 2, mul_right_inj' hχ.ne']
  refine ⟨fun hbal ↦ ?_, fun h j ↦ ?_⟩
  · have h0 := heq0.mp (hbal 0); have h1 := heq1.mp (hbal 1); have h2 := heq2.mp (hbal 2)
    ext k; fin_cases k <;> simp <;> linarith
  · subst h; fin_cases j; exacts [heq0.mpr (by norm_num), heq1.mpr (by norm_num),
      heq2.mpr (by norm_num)]

/-- Matrix-form steady conservation `(Qᵀ * X) *ᵥ φ = w` on `gunbarrelCascadeNetwork` with
`w j = area j * ![500, 200, 70] j` uniquely forces `φ = ![770, 270, 70]`. -/
theorem gunbarrelCascade_steady_matrix_flux_iff (φ : Fin 3 → ℝ) :
    (gunbarrelCascadeNetwork.signedIncidenceᵀ * gunbarrelCascadeNetwork.areaMatrix) *ᵥ φ =
        (fun j : Fin 3 ↦ gunbarrelCascadeNetwork.area j * (![500, 200, 70] : Fin 3 → ℝ) j) ↔
      φ = ![770, 270, 70] := by
  rw [← gunbarrelCascade_steady_flux_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
  rw [← gunbarrelCascadeNetwork.posIncidence_add_negIncidence, Matrix.transpose_add, Matrix.add_mul,
    Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    gunbarrelCascadeNetwork.areaMatrix_def,
    gunbarrelCascadeNetwork.posIncidence_transpose_mulVec_apply,
    gunbarrelCascadeNetwork.negIncidence_transpose_mulVec_apply]
  simp only [Matrix.mulVec_diagonal]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At the gunbarrel steady mass-flux profile `![770, 270, 70]` and any positive nominal withdrawal
density profile `ρBar`, `gunbarrelCascadeNetwork.simplifiedStateMatrix` is Hurwitz stable. -/
theorem isHurwitzStable_simplifiedStateMatrix_gunbarrelCascade {ρBar : Fin 3 → ℝ}
    (hρ : ∀ j : Fin 3, 0 < ρBar j) :
    (gunbarrelCascadeNetwork.simplifiedStateMatrix ρBar ![770, 270, 70]).IsHurwitzStable :=
  gunbarrelCascadeNetwork.isHurwitzStable_simplifiedStateMatrix
    hasIncomingAtWithdrawals_gunbarrelCascadeNetwork hρ (fun k ↦ by fin_cases k <;> norm_num)

/-- Under a uniform positive nominal density `ρ₀ > 0` and the gunbarrel steady fluxes
`![770, 270, 70]`, the three pipes produce three strictly ordered negative imaginary-asymptote
intercepts $c_0 < c_1 < c_2 < 0$. -/
theorem gunbarrelCascade_edgePoleAsymptote_strictMono {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    let c := gunbarrelCascadeNetwork.edgePoleAsymptote (fun _ ↦ ρ₀) ![770, 270, 70]
    c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < 0 := by
  intro c
  have hc (k : Fin 3) :
      c k = -((1 / 100 : ℝ) * |((![770, 270, 70] : Fin 3 → ℝ) k)| / ((3 / 4 : ℝ) * ρ₀)) / 2 := by
    dsimp [c]; rw [gunbarrelCascadeNetwork.edgePoleAsymptote_def,
      gunbarrelCascadeNetwork.edgeJacobianBeta_def,
      gunbarrelCascadeNetwork.posIncidence_mulVec_apply,
      gunbarrelCascadeNetwork_friction, gunbarrelCascadeNetwork_diameter]
  have hc0 : c 0 = -(77 / (15 * ρ₀)) := by
    rw [hc 0]; simp only [Matrix.cons_val_zero]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 770)]; field_simp; ring
  have hc1 : c 1 = -(9 / (5 * ρ₀)) := by
    rw [hc 1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 270)]; field_simp; ring
  have hc2 : c 2 = -(7 / (15 * ρ₀)) := by
    rw [hc 2]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 70)]; field_simp; ring
  rw [hc0, hc1, hc2]; have h15 : 0 < 15 * ρ₀ := by positivity
  refine ⟨?_, ?_, neg_lt_zero.mpr (div_pos (by norm_num) h15)⟩
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) h15]; linarith
  · rw [neg_lt_neg_iff, div_lt_div_iff₀ h15 (by positivity)]; linarith

end GunbarrelCascade

end GasNetwork

end Papers.arxiv_2305_06658
