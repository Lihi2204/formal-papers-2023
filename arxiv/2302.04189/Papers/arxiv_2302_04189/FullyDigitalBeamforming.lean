module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Xidong Mu, Jian Chen, "Physical Layer Security in Near-Field Communications",
   arXiv:2302.04189 (v1), https://arxiv.org/abs/2302.04189v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04189.VariationalWMMSE

import PaperLib.Analysis.Matrix.CongruenceDiag

/-!
# Stage-I Fully-Digital Beamformer Design: Subproblem 3, Lagrangian KKT Optimality, and BCD Ascent

This module formalizes Subproblem 3 with respect to $\mathbf{W}_{\mathrm{FD}}$, Lagrangian duality,
Algorithm 2 (Bisection search), and the Stage-I block coordinate descent (BCD) monotonic
convergence analysis of Section III-A and Section III-C of *Physical Layer Security in Near-Field
Communications* (`arXiv:2302.04189v1`):

1. **Subproblem 3 with respect to $\mathbf{W}_{\mathrm{FD}}$, Lagrangian duality, and Bisection**:
   - The quadratic beamformer objective (`subproblemWObjective`), the Lagrangian function
     $\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu)$ (`beamformerLagrangian`), and the dual function
     $f(\mu)$ (`beamformerDualFunction`).
   - Positive-definiteness of $\mathbf{\Phi}(\mu) = \mu\mathbf{I}_M +
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}\mathbf{U}^H
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} +
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$ for $\mu > 0$, completion of squares for
     $\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu)$ (`beamformerLagrangian_eq_add_quad`), unique
     unconstrained Lagrangian minimization by
     $\mathbf{W}_{\mathrm{FD}}^*(\mu) = \mathbf{\Phi}(\mu)^{-1}
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}$
     (`beamformerLagrangian_min`, `beamformerLagrangian_eq_min_iff`), equivalence with the unitary
     eigendecomposition formula $\mathbf{E}(\mu\mathbf{I}_M + \mathbf{D})^{-1}\mathbf{E}^H
     \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}$, KKT global
     optimality under the power constraint (`subproblemW_kkt_global_min`), and antitonicity of the
     transmit power $\mu \mapsto \lVert \mathbf{W}_{\mathrm{FD}}^*(\mu) \rVert_{\mathrm{F}}^2$
     underpinning the Bisection algorithm (`optimalBeamformer_power_antitone`).
2. **Stage-I BCD block-by-block monotonic ascent and secrecy-capacity monotonicity**:
   - Monotonic ascent of the four-block BCD objective across Step 3 ($\mathbf{U}$ update,
     `bcd_step_U_le`), Step 4 ($\{\mathbf{V}_{\mathrm{U}}, \mathbf{V}_{\mathrm{E}}\}$ update,
     `bcd_step_V_le`), and Step 5 ($\mathbf{W}_{\mathrm{FD}}$ update, `bcd_step_W_le`,
     `bcd_step_W_kkt_le`), together with the full three-step chain (`bcd_full_iteration_chain_le`).
   - Monotonic non-decrease of the true unclipped secrecy rate $C_{\mathrm{U}} - C_{\mathrm{E}}$
     (`bcd_iteration_secrecyRate_le`) and secrecy capacity $C_{\mathrm{s}} = [C_{\mathrm{U}} -
     C_{\mathrm{E}}]^+$ (`bcd_iteration_secrecyCapacity_le`) across each BCD iteration.

## Main declarations

- **Subproblem 3, Lagrangian & Bisection**: `beamformerQuadMatrix`, `lagrangianQuadMatrix`,
  `posSemidef_beamformerQuadMatrix`, `posDef_lagrangianQuadMatrix`, `subproblemWObjective`,
  `beamformerLagrangian`, `optimalFullyDigitalBeamformer`,
  `optimalFullyDigitalBeamformer_eq_spectral`, `beamformerLagrangian_eq_add_quad`,
  `beamformerLagrangian_min`, `beamformerLagrangian_eq_min_iff`, `beamformerDualFunction`,
  `subproblemW_kkt_global_min`, `optimalBeamformer_power_antitone`,
  `errata_eq20_printed_not_minimizer`.
- **Stage-I BCD monotonic convergence**: `bcd_step_U_le`, `bcd_step_V_le`, `bcd_step_W_le`,
  `bcd_step_W_kkt_le`, `bcd_full_iteration_chain_le`, `bcd_iteration_natSecrecy_le`,
  `bcd_iteration_secrecyRate_le`, `bcd_iteration_secrecyCapacity_le`,
  `errata_eq26_printed_direction_false`.

## Source correspondence

- `NF_PLS.tex` (`arXiv:2302.04189v1`), Section III-A & III-C:
  - , , , , ,
    (Subproblem 3 quadratic minimization, Lagrangian $\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu)$,
    dual problem $f(\mu)$, and closed-form solution $\mathbf{W}_{\mathrm{FD}}^*(\mu)$):
    `subproblemWObjective`, `beamformerLagrangian`, `beamformerDualFunction`,
    `optimalFullyDigitalBeamformer`, `optimalFullyDigitalBeamformer_eq_spectral`,
    `beamformerLagrangian_min`, `beamformerLagrangian_eq_min_iff`, `subproblemW_kkt_global_min`.
  -  (Algorithm 2 Bisection search on $\mu$):
    `optimalBeamformer_power_antitone`.
  -  (Algorithm 1 Stage-I BCD loop) &  (Section III-C BCD monotonic
    convergence): `bcd_step_U_le`, `bcd_step_V_le`, `bcd_step_W_le`, `bcd_step_W_kkt_le`,
    `bcd_full_iteration_chain_le`, `bcd_iteration_natSecrecy_le`,
    `bcd_iteration_secrecyRate_le`, `bcd_iteration_secrecyCapacity_le`.

## Formalization Notes

- In  (Eq. (20), line 281), the trailing factor of $\mathbf{W}_{\mathrm{FD}}^*(\mu)$ is
  printed as $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}
  \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}$ instead of
  $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}$, and line 286
  prints $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{U}}
  \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$ instead of
  $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
  \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$. Even when $M = M_{\mathrm{U}} = M_{\mathrm{E}} = K =
  1$ so that all matrix dimensions coincide, replacing $\mathbf{V}_{\mathrm{U}}$ by
  $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}$ fails to minimize the Lagrangian; see
  `errata_eq20_printed_not_minimizer` and `README.md#formalization-notes`.
- In  (Eq. (26), lines 369–373), the three block-update inequalities are printed with
  $\ge$ instead of $\le$. Because Problem (13) is a maximization problem and each BCD block update
  maximizes the auxiliary objective over that block, the sequence of BCD objective values is
  monotonically non-decreasing ($\le$); see `bcd_full_iteration_chain_le`,
  `errata_eq26_printed_direction_false`, and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_04189

open Matrix
open scoped ComplexOrder Matrix

/-! ### 1. Subproblem 3 ($\mathbf{W}_{\mathrm{FD}}$), Lagrangian Duality, and Bisection -/

section SubproblemW

/-- The **quadratic channel Gram matrix**
$\mathbf{\Psi} = \mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}
\mathbf{U}^H\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$. -/
def beamformerQuadMatrix {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) : Matrix m m ℂ :=
  (Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU) + H_BEᴴ * V_E * H_BE

theorem beamformerQuadMatrix_def {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) :
    beamformerQuadMatrix H_BU H_BE U V_U V_E =
      (Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU) + H_BEᴴ * V_E * H_BE :=
  rfl

/-- For positive-semidefinite weight matrices $\mathbf{V}_{\mathrm{U}} \succeq \mathbf{0}$ and
$\mathbf{V}_{\mathrm{E}} \succeq \mathbf{0}$, `beamformerQuadMatrix` is positive semidefinite. -/
theorem posSemidef_beamformerQuadMatrix {mU mE m k : Type*} [Fintype mU] [Fintype mE]
    [Finite m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (U : Matrix mU k ℂ) :
    (beamformerQuadMatrix H_BU H_BE U V_U V_E).PosSemidef :=
  (hVU.conjTranspose_mul_mul_same (Uᴴ * H_BU)).add (hVE.conjTranspose_mul_mul_same H_BE)

/-- The **regularized Lagrangian quadratic matrix**
$\mathbf{\Phi}(\mu) = \mu\mathbf{I}_M +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}\mathbf{U}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}$. -/
noncomputable def lagrangianQuadMatrix {mU mE m k : Type*} [Fintype mU] [Fintype mE]
    [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) (μ : ℝ) :
    Matrix m m ℂ :=
  (μ : ℂ) • (1 : Matrix m m ℂ) + beamformerQuadMatrix H_BU H_BE U V_U V_E

theorem lagrangianQuadMatrix_def {mU mE m k : Type*} [Fintype mU] [Fintype mE]
    [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) (μ : ℝ) :
    lagrangianQuadMatrix H_BU H_BE U V_U V_E μ =
      (μ : ℂ) • (1 : Matrix m m ℂ) + beamformerQuadMatrix H_BU H_BE U V_U V_E :=
  rfl

/-- For $\mu > 0$ and positive-semidefinite $\mathbf{V}_{\mathrm{U}}, \mathbf{V}_{\mathrm{E}}$, the
regularized Lagrangian quadratic matrix $\mathbf{\Phi}(\mu)$ is Hermitian positive definite. -/
theorem posDef_lagrangianQuadMatrix {mU mE m k : Type*} [Fintype mU] [Fintype mE]
    [Finite m] [DecidableEq m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (U : Matrix mU k ℂ) :
    (lagrangianQuadMatrix H_BU H_BE U V_U V_E μ).PosDef := by
  rw [lagrangianQuadMatrix_def]
  have hμ1 : ((μ : ℂ) • (1 : Matrix m m ℂ)).PosDef := by
    rw [show (μ : ℂ) • (1 : Matrix m m ℂ) = diagonal fun _ : m ↦ (μ : ℂ) by
      ext i j; simp [diagonal_apply, Matrix.one_apply]]
    exact posDef_diagonal_iff.mpr fun _ ↦ RCLike.ofReal_pos.mpr hμ
  exact hμ1.add_posSemidef (posSemidef_beamformerQuadMatrix hVU hVE H_BU H_BE U)

/-- The **Subproblem 3 objective function**
$\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}}
\mathbb{F}_{\mathrm{U}}(\mathbf{U}, \mathbf{W}_{\mathrm{FD}})) +
\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{E}}(\mathbf{I}_{M_{\mathrm{E}}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}\mathbf{W}_{\mathrm{FD}}\mathbf{W}_{\mathrm{FD}}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H))$ to be minimized with respect to
$\mathbf{W}_{\mathrm{FD}}$. -/
noncomputable def subproblemWObjective {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (W_FD : Matrix m k ℂ) : ℝ :=
  RCLike.re (V_U * mseMatrix H_BU U W_FD).trace +
    RCLike.re (V_E * (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ)).trace

/-- Minimizing `subproblemWObjective` with respect to $\mathbf{W}_{\mathrm{FD}}$ is equivalent to
maximizing `bcdAuxObjective` with fixed $\{\mathbf{U}, \mathbf{V}_{\mathrm{U}},
\mathbf{V}_{\mathrm{E}}\}$. -/
theorem bcdAuxObjective_eq_const_sub_subproblemWObjective
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [DecidableEq mE]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD =
      (Real.log (RCLike.re V_U.det) + Fintype.card k +
        Real.log (RCLike.re V_E.det) + Fintype.card mE) -
        subproblemWObjective H_BU H_BE U V_U V_E W_FD := by
  simp only [bcdAuxObjective_def, logDetVarObj_def, subproblemWObjective]
  ring

/-- The **Lagrangian function** $\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu)$ for Subproblem 3
(omitting terms constant with respect to $\mathbf{W}_{\mathrm{FD}}$). -/
noncomputable def beamformerLagrangian {mU mE m k : Type*} [Fintype mU] [Fintype mE]
    [Fintype m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (P_max : ℝ) (W_FD : Matrix m k ℂ) (μ : ℝ) : ℝ :=
  RCLike.re (W_FDᴴ * beamformerQuadMatrix H_BU H_BE U V_U V_E * W_FD).trace -
    RCLike.re (V_U * Uᴴ * H_BU * W_FD).trace -
    RCLike.re (V_U * W_FDᴴ * H_BUᴴ * U).trace +
    μ * (frobeniusNormSq W_FD - P_max)

/-- Exact relation between `subproblemWObjective` and `beamformerLagrangian`: adding the penalty
$\mu(\lVert \mathbf{W}_{\mathrm{FD}} \rVert_{\mathrm{F}}^2 - P_{\max})$ to `subproblemWObjective`
equals `beamformerLagrangian` plus the $\mathbf{W}_{\mathrm{FD}}$-independent constant
$\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{U}}(\mathbf{I}_K + \mathbf{U}^H\mathbf{U})) +
\Re\mathrm{Tr}(\mathbf{V}_{\mathrm{E}})$. -/
theorem subproblemWObjective_add_penalty_eq_lagrangian
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [DecidableEq mE]
    [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (P_max : ℝ) (W_FD : Matrix m k ℂ) (μ : ℝ) :
    subproblemWObjective H_BU H_BE U V_U V_E W_FD +
      μ * (frobeniusNormSq W_FD - P_max) =
      beamformerLagrangian H_BU H_BE U V_U V_E P_max W_FD μ +
        (RCLike.re (V_U * (1 + Uᴴ * U)).trace + RCLike.re V_E.trace) := by
  unfold subproblemWObjective beamformerLagrangian beamformerQuadMatrix
  rw [mseMatrix_def]
  have h1 :
      (V_U * ((1 - Uᴴ * H_BU * W_FD) * (1 - Uᴴ * H_BU * W_FD)ᴴ + Uᴴ * U)).trace =
        (V_U * (1 + Uᴴ * U)).trace - (V_U * Uᴴ * H_BU * W_FD).trace -
          (V_U * W_FDᴴ * H_BUᴴ * U).trace +
          (W_FDᴴ * ((Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU)) * W_FD).trace := by
    have hcyc :
        (V_U * (Uᴴ * H_BU * W_FD * (W_FDᴴ * (H_BUᴴ * U)))).trace =
          (W_FDᴴ * (H_BUᴴ * U * V_U * (Uᴴ * H_BU)) * W_FD).trace := by
      calc (V_U * (Uᴴ * H_BU * W_FD * (W_FDᴴ * (H_BUᴴ * U)))).trace
          = ((V_U * Uᴴ * H_BU * W_FD) * (W_FDᴴ * H_BUᴴ * U)).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((W_FDᴴ * H_BUᴴ * U) * (V_U * Uᴴ * H_BU * W_FD)).trace :=
            trace_mul_comm _ _
        _ = (W_FDᴴ * (H_BUᴴ * U * V_U * (Uᴴ * H_BU)) * W_FD).trace := by
            simp only [Matrix.mul_assoc]
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_add, trace_add, trace_sub, Matrix.mul_assoc] at hcyc ⊢
    rw [hcyc]
    abel
  have h2 :
      (V_E * (1 + H_BE * W_FD * (H_BE * W_FD)ᴴ)).trace =
        V_E.trace + (W_FDᴴ * (H_BEᴴ * V_E * H_BE) * W_FD).trace := by
    have hcyc :
        (V_E * (H_BE * W_FD * (H_BE * W_FD)ᴴ)).trace =
          (W_FDᴴ * (H_BEᴴ * V_E * H_BE) * W_FD).trace := by
      calc (V_E * (H_BE * W_FD * (H_BE * W_FD)ᴴ)).trace
          = ((V_E * H_BE * W_FD) * (W_FDᴴ * H_BEᴴ)).trace := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = ((W_FDᴴ * H_BEᴴ) * (V_E * H_BE * W_FD)).trace := trace_mul_comm _ _
        _ = (W_FDᴴ * (H_BEᴴ * V_E * H_BE) * W_FD).trace := by
            simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_one, trace_add, hcyc]
  have hquad_split :
      (W_FDᴴ * ((Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU) + H_BEᴴ * V_E * H_BE) * W_FD).trace =
        (W_FDᴴ * ((Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU)) * W_FD).trace +
          (W_FDᴴ * (H_BEᴴ * V_E * H_BE) * W_FD).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, trace_add]
  rw [h1, h2, hquad_split]
  simp only [map_add, map_sub]
  ring

/-- The **repaired closed-form optimal fully-digital beamformer**
$\mathbf{W}_{\mathrm{FD}}^*(\mu) = (\mu\mathbf{I}_M +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}\mathbf{U}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}})^{-1}
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}$. -/
noncomputable def optimalFullyDigitalBeamformer
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) (μ : ℝ) :
    Matrix m k ℂ :=
  (lagrangianQuadMatrix H_BU H_BE U V_U V_E μ)⁻¹ * (H_BUᴴ * U * V_U)

theorem optimalFullyDigitalBeamformer_def
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) (μ : ℝ) :
    optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ =
      (lagrangianQuadMatrix H_BU H_BE U V_U V_E μ)⁻¹ * (H_BUᴴ * U * V_U) :=
  rfl

/-- **Unitary eigendecomposition representation of $\mathbf{W}_{\mathrm{FD}}^*(\mu)$**: if
$\mathbf{E}$ is unitary ($\mathbf{E}\mathbf{E}^H = \mathbf{I}_M$,
$\mathbf{E}^H\mathbf{E} = \mathbf{I}_M$) and diagonalizes the quadratic matrix
$\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}\mathbf{U}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} +
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}}^H\mathbf{V}_{\mathrm{E}}
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}} = \mathbf{E}\mathbf{D}\mathbf{E}^H$, then
$\mathbf{W}_{\mathrm{FD}}^*(\mu) = \mathbf{E}(\mu\mathbf{I}_M + \mathbf{D})^{-1}\mathbf{E}^H
\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{V}_{\mathrm{U}}$. -/
theorem optimalFullyDigitalBeamformer_eq_spectral
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ) (μ : ℝ)
    (E D : Matrix m m ℂ) (hEEh : E * Eᴴ = 1) (hEhE : Eᴴ * E = 1)
    (hED : beamformerQuadMatrix H_BU H_BE U V_U V_E = E * D * Eᴴ)
    (hD : IsUnit ((μ : ℂ) • (1 : Matrix m m ℂ) + D)) :
    optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ =
      E * ((μ : ℂ) • (1 : Matrix m m ℂ) + D)⁻¹ * Eᴴ * (H_BUᴴ * U * V_U) := by
  rw [optimalFullyDigitalBeamformer_def]
  congr 1
  have hΦ : lagrangianQuadMatrix H_BU H_BE U V_U V_E μ =
      E * ((μ : ℂ) • (1 : Matrix m m ℂ) + D) * Eᴴ := by
    rw [lagrangianQuadMatrix_def, hED, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hEEh]
  have hDdet : IsUnit ((μ : ℂ) • (1 : Matrix m m ℂ) + D).det :=
    (isUnit_iff_isUnit_det _).mp hD
  refine inv_eq_right_inv ?_
  rw [hΦ]
  calc E * ((μ : ℂ) • (1 : Matrix m m ℂ) + D) * Eᴴ *
        (E * ((μ : ℂ) • (1 : Matrix m m ℂ) + D)⁻¹ * Eᴴ)
      = E * ((μ : ℂ) • (1 : Matrix m m ℂ) + D) * (Eᴴ * E) *
          ((μ : ℂ) • (1 : Matrix m m ℂ) + D)⁻¹ * Eᴴ := by
        simp only [Matrix.mul_assoc]
    _ = E * (((μ : ℂ) • (1 : Matrix m m ℂ) + D) *
          ((μ : ℂ) • (1 : Matrix m m ℂ) + D)⁻¹) * Eᴴ := by
        rw [hEhE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [((μ : ℂ) • (1 : Matrix m m ℂ) + D).mul_nonsing_inv hDdet,
          Matrix.mul_one, hEEh]

/-- **Completion of squares for the Subproblem 3 Lagrangian**: for $\mu > 0$ and Hermitian
positive-semidefinite $\mathbf{V}_{\mathrm{U}}, \mathbf{V}_{\mathrm{E}}$,
$\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu) = \mathcal{L}(\mathbf{W}_{\mathrm{FD}}^*(\mu), \mu) +
\Re\mathrm{Tr}((\mathbf{W}_{\mathrm{FD}} - \mathbf{W}_{\mathrm{FD}}^*(\mu))^H \mathbf{\Phi}(\mu)
(\mathbf{W}_{\mathrm{FD}} - \mathbf{W}_{\mathrm{FD}}^*(\mu)))$. -/
theorem beamformerLagrangian_eq_add_quad
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (P_max : ℝ) (W_FD : Matrix m k ℂ) :
    beamformerLagrangian H_BU H_BE U V_U V_E P_max W_FD μ =
      beamformerLagrangian H_BU H_BE U V_U V_E P_max
        (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ +
      RCLike.re ((W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ)ᴴ *
        lagrangianQuadMatrix H_BU H_BE U V_U V_E μ *
        (W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ)).trace := by
  set Φ := lagrangianQuadMatrix H_BU H_BE U V_U V_E μ
  set B := H_BUᴴ * U * V_U
  set W_opt := optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ
  have hΦ : Φ.PosDef := posDef_lagrangianQuadMatrix hVU hVE hμ H_BU H_BE U
  have hΦdet : IsUnit Φ.det := (isUnit_iff_isUnit_det Φ).mp hΦ.isUnit
  have hΦW : Φ * W_opt = B := by
    change Φ * (Φ⁻¹ * B) = B
    rw [← Matrix.mul_assoc, Φ.mul_nonsing_inv hΦdet, Matrix.one_mul]
  have hWΦ : W_optᴴ * Φ = Bᴴ := by
    change (Φ⁻¹ * B)ᴴ * Φ = Bᴴ
    rw [conjTranspose_mul, hΦ.inv.isHermitian.eq, Matrix.mul_assoc,
      Φ.nonsing_inv_mul hΦdet, Matrix.mul_one]
  have hBh : Bᴴ = V_U * Uᴴ * H_BU := by
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose,
      hVU.isHermitian.eq, Matrix.mul_assoc]
  have hL_rewrite : ∀ W : Matrix m k ℂ,
      beamformerLagrangian H_BU H_BE U V_U V_E P_max W μ =
        RCLike.re (Wᴴ * Φ * W - Bᴴ * W - Wᴴ * B).trace - μ * P_max := by
    intro W
    unfold beamformerLagrangian
    have hnorm : μ * (frobeniusNormSq W - P_max) =
        RCLike.re (((μ : ℂ) • (Wᴴ * W)).trace) - μ * P_max := by
      have hre_smul : RCLike.re (((μ : ℂ) • (Wᴴ * W)).trace) = μ * RCLike.re (Wᴴ * W).trace := by
        rw [trace_smul, smul_eq_mul]
        change ((μ : ℂ) * (Wᴴ * W).trace).re = μ * (Wᴴ * W).trace.re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre_smul, frobeniusNormSq_eq_re_trace_conjTranspose_mul]
      ring
    have hΦW_trace :
        (Wᴴ * Φ * W).trace =
          (Wᴴ * beamformerQuadMatrix H_BU H_BE U V_U V_E * W).trace +
            ((μ : ℂ) • (Wᴴ * W)).trace := by
      simp only [Φ, lagrangianQuadMatrix_def, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_add]
      abel
    have hlin2 : (V_U * Wᴴ * H_BUᴴ * U).trace = (Wᴴ * B).trace := by
      calc (V_U * Wᴴ * H_BUᴴ * U).trace
          = (V_U * (Wᴴ * H_BUᴴ * U)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Wᴴ * H_BUᴴ * U) * V_U).trace := trace_mul_comm _ _
        _ = (Wᴴ * B).trace := by simp only [B, Matrix.mul_assoc]
    rw [hnorm, hBh, hlin2, trace_sub, trace_sub, hΦW_trace, map_sub, map_sub, map_add]
    ring
  have hquad :
      (W_FD - W_opt)ᴴ * Φ * (W_FD - W_opt) =
        (W_FDᴴ * Φ * W_FD - Bᴴ * W_FD - W_FDᴴ * B) -
          (W_optᴴ * Φ * W_opt - Bᴴ * W_opt - W_optᴴ * B) := by
    have h1 : W_FDᴴ * Φ * W_opt = W_FDᴴ * B := by rw [Matrix.mul_assoc, hΦW]
    have h2 : W_optᴴ * Φ * W_FD = Bᴴ * W_FD := by rw [hWΦ]
    have h3 : W_optᴴ * Φ * W_opt = Bᴴ * W_opt := by rw [hWΦ]
    have h4 : Bᴴ * W_opt = W_optᴴ * B := by rw [← h3, Matrix.mul_assoc, hΦW]
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [h1, h2, h3, h4]
    abel
  have htr :
      RCLike.re ((W_FD - W_opt)ᴴ * Φ * (W_FD - W_opt)).trace =
        RCLike.re (W_FDᴴ * Φ * W_FD - Bᴴ * W_FD - W_FDᴴ * B).trace -
          RCLike.re (W_optᴴ * Φ * W_opt - Bᴴ * W_opt - W_optᴴ * B).trace := by
    rw [hquad, trace_sub, map_sub]
  rw [hL_rewrite W_FD, hL_rewrite W_opt, htr]
  ring

/-- **Global unconstrained Lagrangian optimality of $\mathbf{W}_{\mathrm{FD}}^*(\mu)$**: for
$\mu > 0$ and $\mathbf{V}_{\mathrm{U}} \succeq \mathbf{0}, \mathbf{V}_{\mathrm{E}} \succeq
\mathbf{0}$, $\mathbf{W}_{\mathrm{FD}}^*(\mu)$ minimizes $\mathcal{L}(\mathbf{W}_{\mathrm{FD}},
\mu)$ over all matrices $\mathbf{W}_{\mathrm{FD}}$. -/
theorem beamformerLagrangian_min
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (P_max : ℝ) (W_FD : Matrix m k ℂ) :
    beamformerLagrangian H_BU H_BE U V_U V_E P_max
      (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ ≤
      beamformerLagrangian H_BU H_BE U V_U V_E P_max W_FD μ := by
  classical
  rw [beamformerLagrangian_eq_add_quad hVU hVE hμ H_BU H_BE U P_max W_FD]
  have hΦ : (lagrangianQuadMatrix H_BU H_BE U V_U V_E μ).PosDef :=
    posDef_lagrangianQuadMatrix hVU hVE hμ H_BU H_BE U
  have hnonneg :
      (0 : ℂ) ≤ ((W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ)ᴴ *
        lagrangianQuadMatrix H_BU H_BE U V_U V_E μ *
        (W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) * 1).trace :=
    hΦ.posSemidef.trace_conjTranspose_mul_mul_mul_nonneg
      (PosDef.one (n := k) (R := ℂ)).posSemidef _
  rw [Matrix.mul_one] at hnonneg
  have hre : 0 ≤ RCLike.re (((W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ)ᴴ *
      lagrangianQuadMatrix H_BU H_BE U V_U V_E μ *
      (W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ)).trace) :=
    (Complex.le_def.mp hnonneg).1
  linarith

/-- **Uniqueness of the Lagrangian minimizer**: for $\mu > 0$,
$\mathcal{L}(\mathbf{W}_{\mathrm{FD}}, \mu) = \mathcal{L}(\mathbf{W}_{\mathrm{FD}}^*(\mu), \mu)$
holds if and only if $\mathbf{W}_{\mathrm{FD}} = \mathbf{W}_{\mathrm{FD}}^*(\mu)$. -/
theorem beamformerLagrangian_eq_min_iff
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (P_max : ℝ) (W_FD : Matrix m k ℂ) :
    beamformerLagrangian H_BU H_BE U V_U V_E P_max W_FD μ =
      beamformerLagrangian H_BU H_BE U V_U V_E P_max
        (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ ↔
      W_FD = optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ := by
  classical
  rw [beamformerLagrangian_eq_add_quad hVU hVE hμ H_BU H_BE U P_max W_FD, add_eq_left]
  have hΦ : (lagrangianQuadMatrix H_BU H_BE U V_U V_E μ).PosDef :=
    posDef_lagrangianQuadMatrix hVU hVE hμ H_BU H_BE U
  set Δ := W_FD - optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ
  have hnonneg :
      (0 : ℂ) ≤ (Δᴴ * lagrangianQuadMatrix H_BU H_BE U V_U V_E μ * Δ * 1).trace :=
    hΦ.posSemidef.trace_conjTranspose_mul_mul_mul_nonneg
      (PosDef.one (n := k) (R := ℂ)).posSemidef Δ
  rw [Matrix.mul_one] at hnonneg
  have him : (Δᴴ * lagrangianQuadMatrix H_BU H_BE U V_U V_E μ * Δ).trace.im = 0 :=
    (Complex.le_def.mp hnonneg).2.symm
  have hre_zero_iff :
      RCLike.re (Δᴴ * lagrangianQuadMatrix H_BU H_BE U V_U V_E μ * Δ).trace = 0 ↔
        (Δᴴ * lagrangianQuadMatrix H_BU H_BE U V_U V_E μ * Δ * 1).trace = 0 := by
    rw [Matrix.mul_one]
    exact ⟨fun hre ↦ Complex.ext hre him, fun h0 ↦ by rw [h0, map_zero]⟩
  rw [hre_zero_iff,
    hΦ.trace_conjTranspose_mul_mul_mul_eq_zero_iff (PosDef.one (n := k) (R := ℂ)),
    sub_eq_zero]

/-- The **Lagrangian dual function**
$f(\mu) = \mathcal{L}(\mathbf{W}_{\mathrm{FD}}^*(\mu), \mu)$. -/
noncomputable def beamformerDualFunction
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    (P_max : ℝ) (μ : ℝ) : ℝ :=
  beamformerLagrangian H_BU H_BE U V_U V_E P_max
    (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ

/-- **KKT global optimality for Subproblem 3**: if $\mu > 0$,
$\mathbf{W}_{\mathrm{FD}}^*(\mu)$ satisfies the power constraint
$\lVert \mathbf{W}_{\mathrm{FD}}^*(\mu) \rVert_{\mathrm{F}}^2 \le P_{\max}$ with complementary
slackness $\mu(\lVert \mathbf{W}_{\mathrm{FD}}^*(\mu) \rVert_{\mathrm{F}}^2 - P_{\max}) = 0$, then
$\mathbf{W}_{\mathrm{FD}}^*(\mu)$ minimizes `subproblemWObjective` over all power-feasible
beamformers $\mathbf{W}_{\mathrm{FD}} \in \mathrm{FullyDigitalFeasibleSet}(P_{\max})$. -/
theorem subproblemW_kkt_global_min
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [DecidableEq mE]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (P_max : ℝ)
    (hcompl : μ * (frobeniusNormSq
      (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) - P_max) = 0)
    {W_FD : Matrix m k ℂ} (hfeas : W_FD ∈ FullyDigitalFeasibleSet P_max) :
    subproblemWObjective H_BU H_BE U V_U V_E
      (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) ≤
      subproblemWObjective H_BU H_BE U V_U V_E W_FD := by
  have hmin := beamformerLagrangian_min hVU hVE hμ H_BU H_BE U P_max W_FD
  have hrel_opt := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E P_max
    (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ
  have hrel_W := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E P_max
    W_FD μ
  have hpen_nonpos : μ * (frobeniusNormSq W_FD - P_max) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hfeas)
  linarith

/-- **Bisection power antitonicity**: for $0 < \mu_1 \le \mu_2$, the transmit power
$\lVert \mathbf{W}_{\mathrm{FD}}^*(\mu) \rVert_{\mathrm{F}}^2$ is monotonically non-increasing:
$\lVert \mathbf{W}_{\mathrm{FD}}^*(\mu_2) \rVert_{\mathrm{F}}^2 \le
\lVert \mathbf{W}_{\mathrm{FD}}^*(\mu_1) \rVert_{\mathrm{F}}^2$. -/
theorem optimalBeamformer_power_antitone
    {mU mE m k : Type*} [Fintype mU] [Fintype mE] [Fintype m] [DecidableEq m] [Fintype k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (h₁₂ : μ₁ ≤ μ₂)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ) (U : Matrix mU k ℂ) :
    frobeniusNormSq (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ₂) ≤
      frobeniusNormSq (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ₁) := by
  classical
  rcases eq_or_lt_of_le h₁₂ with rfl | hlt
  · exact le_rfl
  · have hμ₂ : 0 < μ₂ := hμ₁.trans hlt
    set W₁ := optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ₁
    set W₂ := optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ₂
    have hL₁ := beamformerLagrangian_min hVU hVE hμ₁ H_BU H_BE U 0 W₂
    have hL₂ := beamformerLagrangian_min hVU hVE hμ₂ H_BU H_BE U 0 W₁
    have hrel₁₁ := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E 0 W₁ μ₁
    have hrel₁₂ := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E 0 W₂ μ₁
    have hrel₂₂ := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E 0 W₂ μ₂
    have hrel₂₁ := subproblemWObjective_add_penalty_eq_lagrangian H_BU H_BE U V_U V_E 0 W₁ μ₂
    have hsum : (μ₂ - μ₁) * (frobeniusNormSq W₂ - frobeniusNormSq W₁) ≤ 0 := by
      nlinarith
    have hdiff_pos : 0 < μ₂ - μ₁ := sub_pos.mpr hlt
    have hnonpos : frobeniusNormSq W₂ - frobeniusNormSq W₁ ≤ 0 :=
      nonpos_of_mul_nonpos_right hsum hdiff_pos
    linarith

/-- **Counterexample to the misprinted trailing factor in Eq. (20)**: on $1 \times 1$ complex
matrices satisfying all standing assumptions ($\mathbf{V}_{\mathrm{U}} = [2] \succ \mathbf{0}$,
$\mathbf{V}_{\mathrm{E}} = [1] \succ \mathbf{0}$, $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} =
[1]$, $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}} = [1]$, $\mathbf{U} = [1]$, $\mu = 1 > 0$), the
formula printed in Eq. (20) with trailing factor
$\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}^H\mathbf{U}\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}}$
(and $\mathbf{V}_{\mathrm{U}}$ in the eavesdropper quadratic term) yields a strictly larger
Lagrangian value than the true minimizer `optimalFullyDigitalBeamformer`. -/
theorem errata_eq20_printed_not_minimizer :
    ∃ (H_BU H_BE U V_U V_E : Matrix (Fin 1) (Fin 1) ℂ) (μ P_max : ℝ),
      V_U.PosDef ∧ V_E.PosDef ∧ 0 < μ ∧
      let W_printed : Matrix (Fin 1) (Fin 1) ℂ :=
        ((μ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) +
          ((Uᴴ * H_BU)ᴴ * V_U * (Uᴴ * H_BU) + H_BEᴴ * V_U * H_BE))⁻¹ *
          (H_BUᴴ * U * H_BU)
      beamformerLagrangian H_BU H_BE U V_U V_E P_max
        (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) μ <
      beamformerLagrangian H_BU H_BE U V_U V_E P_max W_printed μ := by
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  refine ⟨I1, I1, I1, (2 : ℂ) • I1, I1, 1, 1, ?_, PosDef.one, zero_lt_one, ?_⟩
  · rw [show (2 : ℂ) • I1 = diagonal fun _ : Fin 1 ↦ (2 : ℂ) by
      ext i j; fin_cases i; fin_cases j; simp [I1]]
    exact posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  · intro W_printed
    have hVU : ((2 : ℂ) • I1).PosSemidef := by
      rw [show (2 : ℂ) • I1 = diagonal fun _ : Fin 1 ↦ (2 : ℂ) by
        ext i j; fin_cases i; fin_cases j; simp [I1]]
      exact (posDef_diagonal_iff.mpr fun _ ↦ by norm_num).posSemidef
    have hmin := beamformerLagrangian_min hVU PosDef.one.posSemidef zero_lt_one
      I1 I1 I1 1 W_printed
    refine lt_of_le_of_ne hmin fun heq ↦ ?_
    have hW_eq := (beamformerLagrangian_eq_min_iff hVU PosDef.one.posSemidef zero_lt_one
      I1 I1 I1 1 W_printed).mp heq.symm
    have hne : W_printed 0 0 ≠
        (optimalFullyDigitalBeamformer I1 I1 I1 ((2 : ℂ) • I1) I1 1) 0 0 := by
      dsimp [W_printed, optimalFullyDigitalBeamformer, lagrangianQuadMatrix,
        beamformerQuadMatrix, I1]
      simp
      norm_num
    exact hne (congrFun (congrFun hW_eq 0) 0)

end SubproblemW

/-! ### 2. Stage-I BCD Block-by-Block Monotonic Ascent and Secrecy-Capacity Monotonicity -/

section StageIBCDConvergence

/-- **Stage-I BCD Step 3 ($\mathbf{U}$ block update) monotonic ascent**: updating
$\mathbf{U}^n \mapsto \mathbf{U}^{n+1} =
\mathrm{optimalReceiverFilter}(\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}},
\mathbf{W}_{\mathrm{FD}}^n)$
according to Eq. (14) increases `bcdAuxObjective`. -/
theorem bcd_step_U_le
    {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} (hVU : V_U.PosDef)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_E : Matrix mE mE ℂ) (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE (optimalReceiverFilter H_BU W_FD) V_U V_E W_FD := by
  simp only [bcdAuxObjective_def, logDetVarObj_def]
  linarith [subproblem_U_le hVU H_BU U W_FD]

/-- **Stage-I BCD Step 4 ($\{\mathbf{V}_{\mathrm{U}}, \mathbf{V}_{\mathrm{E}}\}$ block update)
monotonic ascent**: updating $(\mathbf{V}_{\mathrm{U}}^n, \mathbf{V}_{\mathrm{E}}^n) \mapsto
(\mathbf{V}_{\mathrm{U}}^{n+1}, \mathbf{V}_{\mathrm{E}}^{n+1})$ according to Eqs. (15) and (16)
increases `bcdAuxObjective`. -/
theorem bcd_step_V_le
    {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosDef) (hVE : V_E.PosDef)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (W_FD : Matrix m k ℂ) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE U
        (optimalWeightU H_BU U W_FD) (optimalWeightE H_BE W_FD) W_FD := by
  rw [bcdAuxObjective_def, bcdAuxObjective_def]
  exact add_le_add (subproblem_VU_le hVU H_BU U W_FD) (subproblem_VE_le hVE H_BE W_FD)

/-- **Stage-I BCD Step 5 ($\mathbf{W}_{\mathrm{FD}}$ block update) monotonic ascent**: any update
$\mathbf{W}_{\mathrm{FD}}^n \mapsto \mathbf{W}_{\mathrm{FD}}^{n+1}$ that does not increase
`subproblemWObjective` monotonically increases `bcdAuxObjective`. -/
theorem bcd_step_W_le
    {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (V_U : Matrix k k ℂ) (V_E : Matrix mE mE ℂ)
    {W_FD W_FD' : Matrix m k ℂ}
    (hW : subproblemWObjective H_BU H_BE U V_U V_E W_FD' ≤
      subproblemWObjective H_BU H_BE U V_U V_E W_FD) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE U V_U V_E W_FD' := by
  rw [bcdAuxObjective_eq_const_sub_subproblemWObjective H_BU H_BE U V_U V_E W_FD,
    bcdAuxObjective_eq_const_sub_subproblemWObjective H_BU H_BE U V_U V_E W_FD']
  linarith

/-- **Stage-I BCD Step 5 KKT monotonic ascent**: when $\mathbf{W}_{\mathrm{FD}}^{n+1} =
\mathbf{W}_{\mathrm{FD}}^*(\mu)$ is obtained via the KKT solution of Subproblem 3 with $\mu > 0$
and complementary slackness, updating $\mathbf{W}_{\mathrm{FD}}^n \mapsto
\mathbf{W}_{\mathrm{FD}}^*(\mu)$ for any feasible $\mathbf{W}_{\mathrm{FD}}^n$ increases
`bcdAuxObjective`. -/
theorem bcd_step_W_kkt_le
    {mU mE m k : Type*} [Fintype mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosSemidef) (hVE : V_E.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) (P_max : ℝ)
    (hcompl : μ * (frobeniusNormSq
      (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) - P_max) = 0)
    {W_FD : Matrix m k ℂ} (hfeas : W_FD ∈ FullyDigitalFeasibleSet P_max) :
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE U V_U V_E
        (optimalFullyDigitalBeamformer H_BU H_BE U V_U V_E μ) :=
  bcd_step_W_le H_BU H_BE U V_U V_E
    (subproblemW_kkt_global_min hVU hVE hμ H_BU H_BE U P_max hcompl hfeas)

/-- **Repaired three-step Stage-I BCD monotonic ascent chain (repaired Eq. (26))**: across one
full BCD cycle $(\mathbf{U}^n, \mathbf{V}_{\mathrm{U}}^n, \mathbf{V}_{\mathrm{E}}^n,
\mathbf{W}_{\mathrm{FD}}^n) \mapsto (\mathbf{U}^{n+1}, \mathbf{V}_{\mathrm{U}}^{n+1},
\mathbf{V}_{\mathrm{E}}^{n+1}, \mathbf{W}_{\mathrm{FD}}^{n+1})$ of Algorithm 1,
$$\mathrm{bcdAuxObjective}(\mathbf{U}^n, \mathbf{V}_{\mathrm{U}}^n, \mathbf{V}_{\mathrm{E}}^n,
\mathbf{W}_{\mathrm{FD}}^n) \le \mathrm{bcdAuxObjective}(\mathbf{U}^{n+1},
\mathbf{V}_{\mathrm{U}}^n, \mathbf{V}_{\mathrm{E}}^n, \mathbf{W}_{\mathrm{FD}}^n)$$
$$\le \mathrm{bcdAuxObjective}(\mathbf{U}^{n+1}, \mathbf{V}_{\mathrm{U}}^{n+1},
\mathbf{V}_{\mathrm{E}}^{n+1}, \mathbf{W}_{\mathrm{FD}}^n) \le
\mathrm{bcdAuxObjective}(\mathbf{U}^{n+1}, \mathbf{V}_{\mathrm{U}}^{n+1},
\mathbf{V}_{\mathrm{E}}^{n+1}, \mathbf{W}_{\mathrm{FD}}^{n+1}).$$ -/
theorem bcd_full_iteration_chain_le
    {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    {V_U : Matrix k k ℂ} {V_E : Matrix mE mE ℂ}
    (hVU : V_U.PosDef) (hVE : V_E.PosDef)
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    (U : Matrix mU k ℂ) {W_FD W_FD' : Matrix m k ℂ}
    (hW : subproblemWObjective H_BU H_BE
      (optimalReceiverFilter H_BU W_FD)
      (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
      (optimalWeightE H_BE W_FD) W_FD' ≤
      subproblemWObjective H_BU H_BE
        (optimalReceiverFilter H_BU W_FD)
        (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
        (optimalWeightE H_BE W_FD) W_FD) :
    let U' := optimalReceiverFilter H_BU W_FD
    let V_U' := optimalWeightU H_BU U' W_FD
    let V_E' := optimalWeightE H_BE W_FD
    bcdAuxObjective H_BU H_BE U V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE U' V_U V_E W_FD ∧
    bcdAuxObjective H_BU H_BE U' V_U V_E W_FD ≤
      bcdAuxObjective H_BU H_BE U' V_U' V_E' W_FD ∧
    bcdAuxObjective H_BU H_BE U' V_U' V_E' W_FD ≤
      bcdAuxObjective H_BU H_BE U' V_U' V_E' W_FD' :=
  ⟨bcd_step_U_le hVU H_BU H_BE U V_E W_FD,
   bcd_step_V_le hVU hVE H_BU H_BE (optimalReceiverFilter H_BU W_FD) W_FD,
   bcd_step_W_le H_BU H_BE _ _ _ hW⟩

/-- **Stage-I BCD natural-logarithm secrecy-rate improvement**: after updating $\mathbf{U}^{n+1}$
and $(\mathbf{V}_{\mathrm{U}}^{n+1}, \mathbf{V}_{\mathrm{E}}^{n+1})$ optimally for
$\mathbf{W}_{\mathrm{FD}}^n$ and choosing $\mathbf{W}_{\mathrm{FD}}^{n+1}$ with non-increasing
Subproblem 3 objective, the natural-logarithm secrecy rate at $\mathbf{W}_{\mathrm{FD}}^{n+1}$ is
at least that at $\mathbf{W}_{\mathrm{FD}}^n$. -/
theorem bcd_iteration_natSecrecy_le
    {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    {W_FD W_FD' : Matrix m k ℂ}
    (hW : subproblemWObjective H_BU H_BE
      (optimalReceiverFilter H_BU W_FD)
      (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
      (optimalWeightE H_BE W_FD) W_FD' ≤
      subproblemWObjective H_BU H_BE
        (optimalReceiverFilter H_BU W_FD)
        (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
        (optimalWeightE H_BE W_FD) W_FD) :
    Real.log (RCLike.re (1 + (H_BU * W_FD) * (H_BU * W_FD)ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ).det) ≤
      Real.log (RCLike.re (1 + (H_BU * W_FD') * (H_BU * W_FD')ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD') * (H_BE * W_FD')ᴴ).det) := by
  calc Real.log (RCLike.re (1 + (H_BU * W_FD) * (H_BU * W_FD)ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD) * (H_BE * W_FD)ᴴ).det)
      = bcdAuxObjective H_BU H_BE
          (optimalReceiverFilter H_BU W_FD)
          (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
          (optimalWeightE H_BE W_FD) W_FD :=
        (bcdAuxObjective_eval_optimal H_BU H_BE W_FD).symm
    _ ≤ bcdAuxObjective H_BU H_BE
          (optimalReceiverFilter H_BU W_FD)
          (optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
          (optimalWeightE H_BE W_FD) W_FD' :=
        bcd_step_W_le H_BU H_BE _ _ _ hW
    _ ≤ Real.log (RCLike.re (1 + (H_BU * W_FD') * (H_BU * W_FD')ᴴ).det) -
        Real.log (RCLike.re (1 + (H_BE * W_FD') * (H_BE * W_FD')ᴴ).det) :=
        bcdAuxObjective_le_natSecrecy
          (posDef_optimalWeightU H_BU (optimalReceiverFilter H_BU W_FD) W_FD)
          (posDef_optimalWeightE H_BE W_FD) H_BU H_BE _ W_FD'

/-- **Stage-I BCD unclipped secrecy-rate monotonicity**: one full BCD iteration monotonically
increases the unclipped secrecy rate $C_{\mathrm{U}} - C_{\mathrm{E}}$ (in bits/s/Hz). -/
theorem bcd_iteration_secrecyRate_le
    {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    {W_FD W_FD' : Matrix m k ℂ}
    (hW : subproblemWObjective (normalizedChannel σ H_BU) (normalizedChannel σ H_BE)
      (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD)
      (optimalWeightU (normalizedChannel σ H_BU)
        (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD) W_FD)
      (optimalWeightE (normalizedChannel σ H_BE) W_FD) W_FD' ≤
      subproblemWObjective (normalizedChannel σ H_BU) (normalizedChannel σ H_BE)
        (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD)
        (optimalWeightU (normalizedChannel σ H_BU)
          (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD) W_FD)
        (optimalWeightE (normalizedChannel σ H_BE) W_FD) W_FD) :
    secrecyRate σ H_BU H_BE W_FD ≤ secrecyRate σ H_BU H_BE W_FD' := by
  rw [secrecyRate_eq_div_log_two, secrecyRate_eq_div_log_two]
  exact div_le_div_of_nonneg_right
    (bcd_iteration_natSecrecy_le (normalizedChannel σ H_BU) (normalizedChannel σ H_BE) hW)
    (Real.log_nonneg one_le_two)

/-- **Stage-I BCD secrecy-capacity monotonicity**: one full BCD iteration monotonically increases
the secrecy capacity $C_{\mathrm{s}} = [C_{\mathrm{U}} - C_{\mathrm{E}}]^+$. -/
theorem bcd_iteration_secrecyCapacity_le
    {mU mE m k : Type*} [Fintype mU] [DecidableEq mU]
    [Fintype mE] [DecidableEq mE] [Fintype m] [Fintype k] [DecidableEq k]
    (σ : ℝ) (H_BU : Matrix mU m ℂ) (H_BE : Matrix mE m ℂ)
    {W_FD W_FD' : Matrix m k ℂ}
    (hW : subproblemWObjective (normalizedChannel σ H_BU) (normalizedChannel σ H_BE)
      (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD)
      (optimalWeightU (normalizedChannel σ H_BU)
        (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD) W_FD)
      (optimalWeightE (normalizedChannel σ H_BE) W_FD) W_FD' ≤
      subproblemWObjective (normalizedChannel σ H_BU) (normalizedChannel σ H_BE)
        (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD)
        (optimalWeightU (normalizedChannel σ H_BU)
          (optimalReceiverFilter (normalizedChannel σ H_BU) W_FD) W_FD)
        (optimalWeightE (normalizedChannel σ H_BE) W_FD) W_FD) :
    secrecyCapacity σ H_BU H_BE W_FD ≤ secrecyCapacity σ H_BU H_BE W_FD' :=
  max_le_max_right 0 (bcd_iteration_secrecyRate_le σ H_BU H_BE hW)

/-- **Counterexample to the reversed inequality signs printed in Eq. (26)**: on $1 \times 1$
complex matrices with $\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{U}} = [1]$,
$\mathbf{\tilde{H}}_{\mathrm{B},\mathrm{E}} = [0]$, $\mathbf{U}^n = [0]$,
$\mathbf{V}_{\mathrm{U}}^n = [2] \succ \mathbf{0}$, $\mathbf{V}_{\mathrm{E}}^n = [2] \succ
\mathbf{0}$, and $\mathbf{W}_{\mathrm{FD}}^n = [1]$, both Step 3 ($\mathbf{U}^n \mapsto
\mathbf{U}^{n+1}$) and Step 4 ($(\mathbf{V}_{\mathrm{U}}^n, \mathbf{V}_{\mathrm{E}}^n) \mapsto
(\mathbf{V}_{\mathrm{U}}^{n+1}, \mathbf{V}_{\mathrm{E}}^{n+1})$) strictly increase
`bcdAuxObjective`, refuting the $\ge$ direction printed in Eq. (26). -/
theorem errata_eq26_printed_direction_false :
    ∃ (H_BU H_BE U V_U V_E W_FD : Matrix (Fin 1) (Fin 1) ℂ),
      V_U.PosDef ∧ V_E.PosDef ∧
      let U' := optimalReceiverFilter H_BU W_FD
      let V_U' := optimalWeightU H_BU U' W_FD
      let V_E' := optimalWeightE H_BE W_FD
      bcdAuxObjective H_BU H_BE U V_U V_E W_FD <
        bcdAuxObjective H_BU H_BE U' V_U V_E W_FD ∧
      bcdAuxObjective H_BU H_BE U' V_U V_E W_FD <
        bcdAuxObjective H_BU H_BE U' V_U' V_E' W_FD := by
  let I1 : Matrix (Fin 1) (Fin 1) ℂ := 1
  have h2Pos : ((2 : ℂ) • I1).PosDef := by
    rw [show (2 : ℂ) • I1 = diagonal fun _ : Fin 1 ↦ (2 : ℂ) by
      ext i j; fin_cases i; fin_cases j; simp [I1]]
    exact posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  refine ⟨I1, 0, 0, (2 : ℂ) • I1, (2 : ℂ) • I1, I1, h2Pos, h2Pos, ?_, ?_⟩
  · refine lt_of_le_of_ne (bcd_step_U_le h2Pos I1 0 0 ((2 : ℂ) • I1) I1) fun heq ↦ ?_
    have htr_eq :
        RCLike.re (((2 : ℂ) • I1) * mseMatrix I1 0 I1).trace =
          RCLike.re (((2 : ℂ) • I1) *
            mseMatrix I1 (optimalReceiverFilter I1 I1) I1).trace := by
      simp only [bcdAuxObjective_def, logDetVarObj_def] at heq
      linarith
    have hU_eq := (subproblem_U_eq_iff h2Pos I1 0 I1).mp htr_eq
    have h01 : (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ≠ (optimalReceiverFilter I1 I1) 0 0 := by
      rw [optimalReceiverFilter_def]
      dsimp [I1]
      simp
      norm_num
    exact h01 (congrFun (congrFun hU_eq 0) 0)
  · refine lt_of_le_of_ne
      (bcd_step_V_le h2Pos h2Pos I1 0 (optimalReceiverFilter I1 I1) I1) fun heq ↦ ?_
    have hVU_le := subproblem_VU_le h2Pos I1 (optimalReceiverFilter I1 I1) I1
    have hVE_le := subproblem_VE_le h2Pos (0 : Matrix (Fin 1) (Fin 1) ℂ) I1
    have hVE_eq :
        logDetVarObj ((2 : ℂ) • I1)
          (1 + ((0 : Matrix (Fin 1) (Fin 1) ℂ) * I1) *
            ((0 : Matrix (Fin 1) (Fin 1) ℂ) * I1)ᴴ) =
        logDetVarObj (optimalWeightE (0 : Matrix (Fin 1) (Fin 1) ℂ) I1)
          (1 + ((0 : Matrix (Fin 1) (Fin 1) ℂ) * I1) *
            ((0 : Matrix (Fin 1) (Fin 1) ℂ) * I1)ᴴ) := by
      simp only [bcdAuxObjective_def] at heq
      linarith
    have hV_eq := (subproblem_VE_eq_iff h2Pos (0 : Matrix (Fin 1) (Fin 1) ℂ) I1).mp hVE_eq
    have h21 : ((2 : ℂ) • I1) 0 0 ≠
        (optimalWeightE (0 : Matrix (Fin 1) (Fin 1) ℂ) I1) 0 0 := by
      rw [optimalWeightE_def]
      dsimp [I1]
      simp
    exact h21 (congrFun (congrFun hV_eq 0) 0)

end StageIBCDConvergence

end Papers.arxiv_2302_04189
