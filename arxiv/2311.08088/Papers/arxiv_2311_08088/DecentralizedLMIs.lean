module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Ahmed Aboudonia, John
   Lygeros, "Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time", arXiv:2311.08088
   (v3), https://arxiv.org/abs/2311.08088. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2311_08088.Control
public import Papers.arxiv_2311_08088.Interconnection

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Decentralized Primal/Dual LMIs and Network Witnesses (`arXiv:2311.08088v3`)

Formalization in Lean 4 under standard Lean axioms of Sections IV-B–C, V, and Appendix C
(Theorem 2, Proposition 2, Corollary 2, continuous-time passivity comparison, and Buck-converter
microgrid network stability) of *Interconnection of (Q,S,R)-Dissipative Systems in Discrete Time*
(`arXiv:2311.08088v3`, `Interconnection_DT_Dissipative_Sys_v3.tex`).

## Main declarations & source correspondence

* **Section IV-B & Appendix C (Theorem 2, Eqs. `(19a)–(19d)`)**:
  `theorem2_branch1`, `theorem2_branch2`, `theorem2_branch3`, `theorem2_branch4`,
  `theorem2_decentralized_primal`, `theorem2_branch1_alpha_one`.
* **Section IV-C (Proposition 2, Corollary 2, Eqs. `(21)`, `(22a)–(22d)`)**:
  `prop2_dual_network_lmi_iff`, `prop2_dual_network_lmi_inv_iff`,
  `prop2_dual_network_lmi_blockDiagProd_iff`, `cor2_branch1`, `cor2_branch2`, `cor2_branch3`,
  `cor2_branch4_matrix`, `cor2_branch4_full`, `cor2_branch4_literal_not_neg_posDef_witness`.
* **Section IV-C & V (CT comparison Fact 1 and Buck-converter DGU microgrid)**:
  `coupledControlAffineCTDynamics`, `fact_chopra_ct_passive_network_lyapunov_stable`,
  `ct_buck_dgu_passivity_and_network_lyapunov`, `ct_buck_dgu_network_isLyapunovStable`,
  `dt_buck_dgu_euler_network_stability_witness`, `coupled_two_node_nonlinear_stability_witness`,
  `isQSRDissipative_posDef_R_not_hasPDQuadraticQSRStorage_witness`.

## Formalization notes

* Section III-B, Lemma 3:
  `isQSRDissipative_posDef_R_not_hasPDQuadraticQSRStorage_witness` complements
  `isQSRDissipative_not_hasPDQuadraticQSRStorage_witness` by showing that even with `Q ≺ 0` and
  `R ≻ 0`, general `IsQSRDissipative` does not imply `HasPDQuadraticQSRStorage` or `dualControlLMI`
  feasibility.
* Corollary 2, branch `(22d)` (line 808): `(22d)` implies the dual matrix
  inequality of `(21)` and `ℛ ≻ 0` unconditionally (`cor2_branch4_matrix`), and implies
  `(-𝒬).PosDef ∧ ℛ.PosDef` when `∀ i, (-𝒬 i).PosDef` holds (`cor2_branch4_full`);
  `cor2_branch4_literal_not_neg_posDef_witness` shows on `K₂` that `(22d)` does not force
  `(-𝒬).PosDef`.
-/

public section

open Matrix Set Filter
open scoped Kronecker Matrix Topology

namespace Papers.arxiv_2311_08088

/-! ### 1. Decentralized Primal Conditions for Laplacian-Coupled Networks (Theorem 2) -/

section DecentralizedPrimal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma injective_fromRows_one_mulVec {α β : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix β α ℝ) : Function.Injective (fromRows (1 : Matrix α α ℝ) M).mulVec := by
  intro x y hxy; ext i; simpa [fromRows_one_mulVec] using congrFun hxy (Sum.inl i)

omit [Nontrivial V] in
private lemma neg_lmi_laplacian_eq (A : Matrix V V ℝ) (hsym : A.IsSymm)
    (Q S R : V → Matrix m m ℝ) :
    -((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m)) =
      (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) * (blockDiagProd S)ᵀ +
        blockDiagProd S * (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) - blockDiagProd Q -
        (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) * blockDiagProd R *
          (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) := by
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  rw [fromRows_one_transpose_mul_fromBlocks, laplacianCouplingMatrix_def]
  change -((blockDiagProd Q) + (blockDiagProd S) * (-L) + (-L)ᵀ * (blockDiagProd S)ᵀ +
    (-L)ᵀ * (blockDiagProd R) * (-L)) = _
  rw [transpose_neg, hL_sym.eq]; simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel

private lemma kron_degree_inv {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hconn : A.IsStronglyConnected) : (degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ))⁻¹ =
      blockDiagProd (fun i ↦ (A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)) := by
  rw [(inv_kronecker_one (m := m) (posDef_degreeMatrix hnn hconn).isUnit).2,
    degreeMatrix_inv hnn hconn, diagonal_kronecker_one_eq_blockDiagProd]

private lemma posDef_schur_inv_blockDiagProd {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) (M_left : Matrix (V × m) (V × m) ℝ)
    (R : V → Matrix m m ℝ) (hR_pos : ∀ i, (R i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef)
    (hM_gt : (M_left - (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))).PosDef) :
    (M_left - (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) * blockDiagProd R *
      (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ))).PosDef := by
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  have hRblk : (blockDiagProd R).PosDef := posDef_blockDiagProd_iff.mpr hR_pos
  let _ : Invertible (blockDiagProd R) := hRblk.isUnit.invertible
  have hblk : (fromBlocks M_left L Lᵀ (blockDiagProd R)⁻¹).PosDef := by
    rw [hL_sym.eq]; exact posDef_fromBlocks_of_gt hM_gt
      (posDef_inv_blockDiagProd_sub_kronLap hnn hsym hconn hR_pos hR_ub)
      (posSemidef_kronecker_one (laplacian_posSemidef hnn hsym))
  have hres := ((posDef_fromBlocks₂₂_iff (A := M_left) (B := L)
    (D := (blockDiagProd R)⁻¹)).mp hblk).2
  rwa [inv_inv_of_invertible, hL_sym.eq] at hres

/-- Decentralized primal condition, branch 1 (`Sᵢ = (α/2) I`, `0 ≺ Rᵢ ≺ (2 dᵢ)⁻¹ I`,
`Qᵢ ≺ -2 dᵢ max(1 - α, 0) I`). -/
theorem theorem2_branch1 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ) (α : ℝ)
    (hS : ∀ i, S i = ((1 / 2 : ℝ) * α) • (1 : Matrix m m ℝ)) (hR_pos : ∀ i, (R i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef)
    (hQ_ub : ∀ i, (-(2 * A.outWeight i * max (1 - α) 0) • (1 : Matrix m m ℝ) - Q i).PosDef) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef := by
  rw [neg_lmi_laplacian_eq A hsym Q S R]
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ); let D := degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)
  have hL_psd : L.PosSemidef := posSemidef_kronecker_one (laplacian_posSemidef hnn hsym)
  have hS_eq : blockDiagProd S = ((1 / 2 : ℝ) * α) • (1 : Matrix (V × m) (V × m) ℝ) := by
    rw [show S = ((1 / 2 : ℝ) * α) • (1 : V → Matrix m m ℝ) from funext hS,
      blockDiagProd_smul, blockDiagProd_one]
  have hSL_eq : L * (blockDiagProd S)ᵀ + blockDiagProd S * L = α • L := by
    rw [hS_eq, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, ← two_smul ℝ (((1 / 2 : ℝ) * α) • L), smul_smul]; congr 1; ring
  change (L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q -
    L * blockDiagProd R * L).PosDef; rw [hSL_eq]
  refine posDef_schur_inv_blockDiagProd hnn hsym hconn (α • L - blockDiagProd Q) R hR_pos hR_ub ?_
  have hQblk_ub : (-(2 * max (1 - α) 0) • D - blockDiagProd Q).PosDef := by
    rw [neg_smul, smul_degree_kron_eq_blockDiagProd, ← blockDiagProd_neg, ← blockDiagProd_sub]
    exact posDef_blockDiagProd_iff.mpr fun i ↦ by
      simpa [neg_smul, mul_assoc, mul_comm, mul_left_comm] using hQ_ub i
  rcases le_or_gt 1 α with hα | hα
  · simp only [max_eq_right (sub_nonpos.mpr hα), mul_zero, zero_smul, neg_zero, zero_sub]
      at hQblk_ub
    rw [show α • L - blockDiagProd Q - L = (-blockDiagProd Q) + (α - 1) • L by module]
    exact hQblk_ub.add_posSemidef (hL_psd.smul (sub_nonneg.mpr hα))
  · rw [max_eq_left (sub_pos.mpr hα).le] at hQblk_ub
    rw [show α • L - blockDiagProd Q - L =
      (-(2 * (1 - α)) • D - blockDiagProd Q) + (1 - α) • ((2 : ℝ) • D - L) by module]
    exact hQblk_ub.add_posSemidef ((kronLap_le_two_mul_kronDeg (m := m) hnn hsym).smul
      (sub_pos.mpr hα).le)

/-- Decentralized primal condition, branch 2 (`Sᵢ = 𝒮 ⪰ 0`, `0 ≺ Rᵢ ≺ (2 dᵢ)⁻¹ I`,
`Qᵢ ≺ -2 dᵢ I`). -/
theorem theorem2_branch2 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ) (𝒮 : Matrix m m ℝ)
    (h𝒮 : 𝒮.PosSemidef) (hS : ∀ i, S i = 𝒮) (hR_pos : ∀ i, (R i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef)
    (hQ_ub : ∀ i, (-(2 * A.outWeight i) • (1 : Matrix m m ℝ) - Q i).PosDef) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef := by
  rw [neg_lmi_laplacian_eq A hsym Q S R]
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ); let D := degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)
  have hSL_psd : (L * (blockDiagProd S)ᵀ + blockDiagProd S * L).PosSemidef := by
    rw [add_comm, show blockDiagProd S = (1 : Matrix V V ℝ) ⊗ₖ 𝒮 by
      rw [show S = fun _ ↦ 𝒮 from funext hS, one_kronecker_eq_blockDiagProd]]
    exact extendedLaplacian_lyapunov hnn hsym h𝒮
  have hQ_gt : (-blockDiagProd Q - L).PosDef := by
    have hQblk : (-(2 : ℝ) • D - blockDiagProd Q).PosDef := by
      rw [neg_smul, smul_degree_kron_eq_blockDiagProd, ← blockDiagProd_neg, ← blockDiagProd_sub]
      exact posDef_blockDiagProd_iff.mpr fun i ↦ by simpa [neg_smul] using hQ_ub i
    rw [show -blockDiagProd Q - L = (-(2 : ℝ) • D - blockDiagProd Q) + ((2 : ℝ) • D - L) by module]
    exact hQblk.add_posSemidef (kronLap_le_two_mul_kronDeg (m := m) hnn hsym)
  have hLRQ := posDef_schur_inv_blockDiagProd hnn hsym hconn (-blockDiagProd Q) R hR_pos hR_ub hQ_gt
  change (L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q -
    L * blockDiagProd R * L).PosDef
  rw [show L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q -
    L * blockDiagProd R * L = (-blockDiagProd Q - L * blockDiagProd R * L) +
      (L * (blockDiagProd S)ᵀ + blockDiagProd S * L) by module]
  exact hLRQ.add_posSemidef hSL_psd

/-- Decentralized primal condition, branch 3 (`0 ⪯ Sᵢ ≺ (3 dᵢ)⁻¹ I`, `0 ≺ Rᵢ ≺ (2 dᵢ)⁻¹ I`,
`Qᵢ + Sᵢ ≺ -4 dᵢ I`). -/
theorem theorem2_branch3 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ) (hS_nn : ∀ i, (S i).PosSemidef)
    (hS_ub : ∀ i, ((3 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - S i).PosDef)
    (hR_pos : ∀ i, (R i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef)
    (hQS_ub : ∀ i, (-(4 * A.outWeight i) • (1 : Matrix m m ℝ) - (Q i + S i)).PosDef) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef := by
  rw [neg_lmi_laplacian_eq A hsym Q S R]
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ); let D := degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  let Jt := (minDegree A * Fintype.card V)⁻¹ • (allOnesMatrix V ⊗ₖ (1 : Matrix m m ℝ))
  have hL_pinv_eq : L * (L.pinv + Jt) * L = L := by
    have hLJ : L * (allOnesMatrix V ⊗ₖ (1 : Matrix m m ℝ)) = 0 := by
      rw [show L = A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ) from rfl, ← mul_kronecker_mul,
        (laplacian_mul_allOnesMatrix hsym).1, zero_kronecker]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hLJ, Matrix.zero_mul,
      smul_zero, add_zero, mul_pinv_mul_self]
  have hQS_gt : (-blockDiagProd Q - (2 : ℝ) • L - blockDiagProd S).PosDef := by
    have hQS_blk : (-(4 : ℝ) • D - (blockDiagProd Q + blockDiagProd S)).PosDef := by
      rw [neg_smul, smul_degree_kron_eq_blockDiagProd, ← blockDiagProd_add, ← blockDiagProd_neg,
        ← blockDiagProd_sub]
      exact posDef_blockDiagProd_iff.mpr fun i ↦ by simpa [neg_smul] using hQS_ub i
    rw [show -blockDiagProd Q - (2 : ℝ) • L - blockDiagProd S =
      (-(4 : ℝ) • D - (blockDiagProd Q + blockDiagProd S)) + (2 : ℝ) • ((2 : ℝ) • D - L) by
      module]
    exact hQS_blk.add_posSemidef ((kronLap_le_two_mul_kronDeg (m := m) hnn hsym).smul (by norm_num))
  have hLpinv_gt_S : (L.pinv + Jt - blockDiagProd S).PosDef := by
    have h1 : ((3 : ℝ)⁻¹ • D⁻¹ - blockDiagProd S).PosDef := by
      rw [kron_degree_inv hnn hconn, ← blockDiagProd_smul, ← blockDiagProd_sub]
      exact posDef_blockDiagProd_iff.mpr fun i ↦ by
        simpa [smul_smul, _root_.mul_inv_rev, mul_comm] using hS_ub i
    rw [show L.pinv + Jt - blockDiagProd S =
      ((3 : ℝ)⁻¹ • D⁻¹ - blockDiagProd S) + (L.pinv + Jt - (3 : ℝ)⁻¹ • D⁻¹) by module]
    exact h1.add_posSemidef (kronLap_pinv_add_ge_inv_three_kronDeg (m := m) hnn hsym hconn)
  have hM_pd := posDef_fromBlocks_transpose_of_gt hQS_gt hLpinv_gt_S
    (posSemidef_blockDiagProd_iff.mpr hS_nn)
  have hLHS_gt_L :
      (L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q - L).PosDef := by
    rw [show L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q - L =
        (fromRows (1 : Matrix (V × m) (V × m) ℝ) L)ᵀ *
          fromBlocks (-blockDiagProd Q - (2 : ℝ) • L) (blockDiagProd S)
            (blockDiagProd S)ᵀ (L.pinv + Jt) * fromRows (1 : Matrix (V × m) (V × m) ℝ) L by
      rw [fromRows_one_transpose_mul_fromBlocks, hL_sym.eq, hL_pinv_eq]; module]
    exact (posDef_transpose_mul_mul_iff_injective hM_pd _).mpr (injective_fromRows_one_mulVec L)
  exact posDef_schur_inv_blockDiagProd hnn hsym hconn
    (L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q) R hR_pos hR_ub hLHS_gt_L

/-- Decentralized primal condition, branch 4 (`Sᵢ ⪰ 0`, `Rᵢ + Sᵢ ≺ (2 dᵢ)⁻¹ I`, `Qᵢ ≺ -2 Sᵢ`,
`Qᵢ ≺ -4 dᵢ I`). -/
theorem theorem2_branch4 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ) (hS_nn : ∀ i, (S i).PosSemidef)
    (hRS : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - (R i + S i)).PosDef)
    (hQ_S : ∀ i, (-(2 : ℝ) • S i - Q i).PosDef)
    (hQ_deg : ∀ i, (-(4 * A.outWeight i) • (1 : Matrix m m ℝ) - Q i).PosDef) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef := by
  rw [neg_lmi_laplacian_eq A hsym Q S R]
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ); let D := degreeMatrix A ⊗ₖ (1 : Matrix m m ℝ)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  have hD_pd : D.PosDef := posDef_kronecker_one (posDef_degreeMatrix hnn hconn)
  let M₁ : Matrix (V × m) (V × m) ℝ :=
    -((1 / 2 : ℝ) • blockDiagProd Q) - (1 / 2 : ℝ) • (L * D⁻¹ * L)
  let M₂ : Matrix (V × m) (V × m) ℝ := L * (blockDiagProd S)ᵀ + blockDiagProd S * L -
    (1 / 2 : ℝ) • blockDiagProd Q - L * (blockDiagProd R - (1 / 2 : ℝ) • D⁻¹) * L
  have hM₁_psd : M₁.PosSemidef := by
    have hQ_blk_deg : (-(4 : ℝ) • D - blockDiagProd Q).PosDef := by
      rw [neg_smul, smul_degree_kron_eq_blockDiagProd, ← blockDiagProd_neg, ← blockDiagProd_sub]
      exact posDef_blockDiagProd_iff.mpr fun i ↦ by simpa [neg_smul] using hQ_deg i
    have hhalf : (-((1 / 2 : ℝ) • blockDiagProd Q) - L).PosSemidef := by
      rw [show -((1 / 2 : ℝ) • blockDiagProd Q) - L =
        (1 / 2 : ℝ) • (-(4 : ℝ) • D - blockDiagProd Q) + ((2 : ℝ) • D - L) by module]
      exact (hQ_blk_deg.posSemidef.smul (by norm_num)).add
        (kronLap_le_two_mul_kronDeg (m := m) hnn hsym)
    have hblk_psd :
        (fromBlocks (-((1 / 2 : ℝ) • blockDiagProd Q)) L Lᵀ ((2 : ℝ) • D)).PosSemidef := by
      rw [hL_sym.eq]; exact posSemidef_fromBlocks_of_ge hhalf
        (kronLap_le_two_mul_kronDeg (m := m) hnn hsym)
        (posSemidef_kronecker_one (laplacian_posSemidef hnn hsym))
    have hschur := (posSemidef_fromBlocks₂₂_iff (A := -((1 / 2 : ℝ) • blockDiagProd Q)) (B := L)
      (hD_pd.smul (by norm_num : (0 : ℝ) < 2))).mp hblk_psd
    have h2D_inv : ((2 : ℝ) • D)⁻¹ = (1 / 2 : ℝ) • D⁻¹ := inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hD_pd.isUnit)])
    rwa [h2D_inv, Matrix.mul_smul, Matrix.smul_mul, hL_sym.eq] at hschur
  have hM₂_pd : M₂.PosDef := by
    have hQS_gt : (-((1 / 2 : ℝ) • blockDiagProd Q) - blockDiagProd S).PosDef := by
      have h1 : (-(2 : ℝ) • blockDiagProd S - blockDiagProd Q).PosDef := by
        rw [neg_smul, ← blockDiagProd_smul, ← blockDiagProd_neg, ← blockDiagProd_sub]
        exact posDef_blockDiagProd_iff.mpr fun i ↦ by simpa [neg_smul] using hQ_S i
      rw [show -((1 / 2 : ℝ) • blockDiagProd Q) - blockDiagProd S =
        (1 / 2 : ℝ) • (-(2 : ℝ) • blockDiagProd S - blockDiagProd Q) by module]
      exact h1.smul (by norm_num)
    have hRS_gt : ((1 / 2 : ℝ) • D⁻¹ - blockDiagProd R - blockDiagProd S).PosDef := by
      rw [show (1 / 2 : ℝ) • D⁻¹ - blockDiagProd R - blockDiagProd S =
          blockDiagProd (fun i ↦ (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - (R i + S i)) by
        rw [kron_degree_inv hnn hconn, ← blockDiagProd_smul, ← blockDiagProd_sub,
          ← blockDiagProd_sub]
        congr 1; ext i a b; simp [smul_smul, _root_.mul_inv_rev, mul_comm]; ring]
      exact posDef_blockDiagProd_iff.mpr hRS
    have hblk_pd := posDef_fromBlocks_transpose_of_gt hQS_gt hRS_gt
      (posSemidef_blockDiagProd_iff.mpr hS_nn)
    rw [show M₂ = (fromRows (1 : Matrix (V × m) (V × m) ℝ) L)ᵀ *
        fromBlocks (-((1 / 2 : ℝ) • blockDiagProd Q)) (blockDiagProd S)
          (blockDiagProd S)ᵀ ((1 / 2 : ℝ) • D⁻¹ - blockDiagProd R) *
        fromRows (1 : Matrix (V × m) (V × m) ℝ) L by
      rw [fromRows_one_transpose_mul_fromBlocks, hL_sym.eq]; dsimp only [M₂]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]; module]
    exact (posDef_transpose_mul_mul_iff_injective hblk_pd _).mpr (injective_fromRows_one_mulVec L)
  change (L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q -
    L * blockDiagProd R * L).PosDef
  rw [show L * (blockDiagProd S)ᵀ + blockDiagProd S * L - blockDiagProd Q -
      L * blockDiagProd R * L = M₂ + M₁ by
    dsimp only [M₁, M₂]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul]; module]
  exact hM₂_pd.add_posSemidef hM₁_psd

/-- Combined decentralized LMI theorem for Laplacian-coupled networks. -/
theorem theorem2_decentralized_primal {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ)
    (hBranch :
      (∃ α : ℝ, (∀ i, S i = ((1 / 2 : ℝ) * α) • (1 : Matrix m m ℝ)) ∧ (∀ i, (R i).PosDef) ∧
        (∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef) ∧
        (∀ i, (-(2 * A.outWeight i * max (1 - α) 0) • (1 : Matrix m m ℝ) - Q i).PosDef)) ∨
      (∃ 𝒮 : Matrix m m ℝ, 𝒮.PosSemidef ∧ (∀ i, S i = 𝒮) ∧ (∀ i, (R i).PosDef) ∧
        (∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef) ∧
        (∀ i, (-(2 * A.outWeight i) • (1 : Matrix m m ℝ) - Q i).PosDef)) ∨
      ((∀ i, (S i).PosSemidef) ∧ (∀ i, ((3 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - S i).PosDef) ∧
        (∀ i, (R i).PosDef) ∧ (∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef) ∧
        (∀ i, (-(4 * A.outWeight i) • (1 : Matrix m m ℝ) - (Q i + S i)).PosDef)) ∨
      ((∀ i, (S i).PosSemidef) ∧
        (∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - (R i + S i)).PosDef) ∧
        (∀ i, (-(2 : ℝ) • S i - Q i).PosDef) ∧
        (∀ i, (-(4 * A.outWeight i) • (1 : Matrix m m ℝ) - Q i).PosDef))) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef := by
  rcases hBranch with ⟨α, hS, hR, hRub, hQub⟩ | ⟨𝒮, h𝒮, hS, hR, hRub, hQub⟩ |
      ⟨hSnn, hSub, hR, hRub, hQSub⟩ | ⟨hSnn, hRS, hQS, hQdeg⟩
  · exact theorem2_branch1 hnn hsym hconn Q S R α hS hR hRub hQub
  · exact theorem2_branch2 hnn hsym hconn Q S R 𝒮 h𝒮 hS hR hRub hQub
  · exact theorem2_branch3 hnn hsym hconn Q S R hSnn hSub hR hRub hQSub
  · exact theorem2_branch4 hnn hsym hconn Q S R hSnn hRS hQS hQdeg

/-- Specialization of branch 1 at `α = 1`, lifting the diagonal and upper-bound restrictions on
`-Qᵢ`. -/
theorem theorem2_branch1_alpha_one {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix)
    (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) (Q S R : V → Matrix m m ℝ)
    (hS : ∀ i, S i = (1 / 2 : ℝ) • (1 : Matrix m m ℝ)) (hR_pos : ∀ i, (R i).PosDef)
    (hR_ub : ∀ i, ((2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - R i).PosDef)
    (hQ_neg : ∀ i, (-Q i).PosDef) :
    (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))).PosDef :=
  theorem2_branch1 hnn hsym hconn Q S R 1 (fun i ↦ by simpa using hS i) hR_pos hR_ub
    fun i ↦ by simpa using hQ_neg i
end DecentralizedPrimal

/-! ### 2. Dual Network LMI and Decentralized Dual Conditions (Prop. 2 & Cor. 2) -/

section DualLMI

/-- Dualization equivalence for general network interconnection LMIs under `Q ≺ 0, R ≻ 0` and
`𝒬 ≺ 0, ℛ ≻ 0`. -/
theorem prop2_dual_network_lmi_iff {pN mN : Type*} [Fintype pN] [Fintype mN] [DecidableEq pN]
    [DecidableEq mN] {Q 𝒬 : Matrix pN pN ℝ} {S 𝒮 : Matrix pN mN ℝ} {R ℛ : Matrix mN mN ℝ}
    (H : Matrix mN pN ℝ) (hinv : fromBlocks Q S Sᵀ R * fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ = 1) :
    ((-((fromRows (1 : Matrix pN pN ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
        fromRows (1 : Matrix pN pN ℝ) H)).PosDef ∧ (-Q).PosDef ∧ R.PosDef) ↔
      (((fromRows (-Hᵀ) (1 : Matrix mN mN ℝ))ᵀ * fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ *
        fromRows (-Hᵀ) (1 : Matrix mN mN ℝ)).PosDef ∧ (-𝒬).PosDef ∧ ℛ.PosDef) := by
  let P := fromBlocks Q S Sᵀ R; let P' := fromBlocks 𝒬 𝒮 𝒮ᵀ ℛ
  have hP_unit : IsUnit P := isUnit_iff_exists_inv.mpr ⟨P', hinv⟩
  have hP_inv : P⁻¹ = P' := inv_eq_right_inv hinv
  have h11 : P⁻¹.toBlocks₁₁ = 𝒬 := by rw [hP_inv]; rfl
  have h22 : P⁻¹.toBlocks₂₂ = ℛ := by rw [hP_inv]; rfl
  constructor
  · rintro ⟨hL, hQ, hR⟩
    have hQs : Q.IsSymm := by simpa using (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).neg
    have hRs : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
    have hdual := (dualization_strict_iff hQs hRs hP_unit H).mp ⟨hL, hR.posSemidef⟩
    have hsign := (neg_posDef_and_posDef_inv_iff hQs hRs hP_unit).mp ⟨hQ, hR⟩
    rw [hP_inv] at hdual; rw [h11, h22] at hsign; exact ⟨hdual.1, hsign.1, hsign.2⟩
  · rintro ⟨hR_dual, h𝒬, hℛ⟩
    have h𝒬s : 𝒬.IsSymm := by simpa using (Matrix.isHermitian_iff_isSymm.mp h𝒬.isHermitian).neg
    have hℛs : ℛ.IsSymm := Matrix.isHermitian_iff_isSymm.mp hℛ.isHermitian
    have hP's : P'.IsSymm := by
      rw [IsSymm, fromBlocks_transpose, transpose_transpose, h𝒬s.eq, hℛs.eq]
    have hPs : P.IsSymm := by dsimp only [P]; rw [(inv_eq_left_inv hinv).symm]; exact hP's.inv
    have hQs : Q.IsSymm := by ext i j; exact hPs.apply (Sum.inl i) (Sum.inl j)
    have hRs : R.IsSymm := by ext i j; exact hPs.apply (Sum.inr i) (Sum.inr j)
    have hdual := (dualization_strict_iff hQs hRs hP_unit H).mpr
      ⟨by rwa [hP_inv], by rw [h11]; exact h𝒬.posSemidef⟩
    have hsign := (neg_posDef_and_posDef_inv_iff hQs hRs hP_unit).mpr
      ⟨by rwa [h11], by rwa [h22]⟩
    exact ⟨hdual.1, hsign.1, hsign.2⟩

/-- Companion dualization equivalence for network interconnection LMIs expressed directly in terms
of `M = (fromBlocks Q S Sᵀ R)⁻¹` without a pre-supplied invertibility witness. -/
theorem prop2_dual_network_lmi_inv_iff {pN mN : Type*} [Fintype pN] [Fintype mN] [DecidableEq pN]
    [DecidableEq mN] {Q : Matrix pN pN ℝ} {S : Matrix pN mN ℝ} {R : Matrix mN mN ℝ}
    (H : Matrix mN pN ℝ) (hQs : Q.IsSymm) (hRs : R.IsSymm) :
    let M := (fromBlocks Q S Sᵀ R)⁻¹
    ((-((fromRows (1 : Matrix pN pN ℝ) H)ᵀ * fromBlocks Q S Sᵀ R *
        fromRows (1 : Matrix pN pN ℝ) H)).PosDef ∧ (-Q).PosDef ∧ R.PosDef) ↔
      (((fromRows (-Hᵀ) (1 : Matrix mN mN ℝ))ᵀ * M *
        fromRows (-Hᵀ) (1 : Matrix mN mN ℝ)).PosDef ∧
        (-M.toBlocks₁₁).PosDef ∧ M.toBlocks₂₂.PosDef) := by
  intro M
  constructor
  · rintro ⟨hL, hQ, hR⟩
    have hP_unit : IsUnit (fromBlocks Q S Sᵀ R) := isUnit_fromBlocks_of_neg_posDef_of_posDef hQ hR
    have hdual := (dualization_strict_iff hQs hRs hP_unit H).mp ⟨hL, hR.posSemidef⟩
    have hsign := (neg_posDef_and_posDef_inv_iff hQs hRs hP_unit).mp ⟨hQ, hR⟩
    exact ⟨hdual.1, hsign.1, hsign.2⟩
  · rintro ⟨hR_dual, h𝒬, hℛ⟩
    have hP_unit : IsUnit (fromBlocks Q S Sᵀ R) := by
      by_contra hnu
      have hdet0 : (fromBlocks Q S Sᵀ R).det = 0 := by
        by_contra h0; exact hnu ((isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ h0))
      have hM0 : M = 0 := by
        rw [show M = (fromBlocks Q S Sᵀ R)⁻¹ from rfl, Matrix.inv_def, hdet0, Ring.inverse_zero,
          zero_smul]
      by_cases hp : Nonempty pN
      · obtain ⟨i⟩ := hp; have hpos := h𝒬.diag_pos (i := i); simp [hM0, Matrix.toBlocks₁₁] at hpos
      · by_cases hm : Nonempty mN
        · obtain ⟨j⟩ := hm; have hpos := hℛ.diag_pos (i := j); simp [hM0, Matrix.toBlocks₂₂] at hpos
        · have : IsEmpty pN := not_nonempty_iff.mp hp
          have : IsEmpty mN := not_nonempty_iff.mp hm
          exact hnu (by rw [isUnit_iff_isUnit_det, det_isEmpty]; exact isUnit_one)
    have hdual := (dualization_strict_iff hQs hRs hP_unit H).mpr ⟨hR_dual, h𝒬.posSemidef⟩
    have hsign := (neg_posDef_and_posDef_inv_iff hQs hRs hP_unit).mpr ⟨h𝒬, hℛ⟩
    exact ⟨hdual.1, hsign.1, hsign.2⟩

/-- Block-diagonal dualization equivalence for networked systems over `V`. -/
theorem prop2_dual_network_lmi_blockDiagProd_iff {V p m : Type*} [Fintype V] [Fintype p]
    [Fintype m] [DecidableEq V] [DecidableEq p] [DecidableEq m]
    {Q 𝒬 : V → Matrix p p ℝ} {S 𝒮 : V → Matrix p m ℝ} {R ℛ : V → Matrix m m ℝ}
    (H : Matrix (V × m) (V × p) ℝ) (hinv : ∀ i, fromBlocks (Q i) (S i) (S i)ᵀ (R i) *
      fromBlocks (𝒬 i) (𝒮 i) (𝒮 i)ᵀ (ℛ i) = 1) :
    ((-((fromRows (1 : Matrix (V × p) (V × p) ℝ) H)ᵀ *
        fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
        fromRows (1 : Matrix (V × p) (V × p) ℝ) H)).PosDef ∧
        (∀ i, (-Q i).PosDef ∧ (R i).PosDef)) ↔
      (((fromRows (-Hᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
        fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
        fromRows (-Hᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
        (∀ i, (-𝒬 i).PosDef ∧ (ℛ i).PosDef)) := by
  have hmul : fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) = 1 := by
    obtain ⟨hunit, hinv_blk⟩ := fromBlocks_blockDiagProd_inv hinv
    rw [← hinv_blk]; exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)
  have hQ_iff : (-blockDiagProd Q).PosDef ∧ (blockDiagProd R).PosDef ↔
      ∀ i, (-Q i).PosDef ∧ (R i).PosDef := by
    rw [← blockDiagProd_neg, posDef_blockDiagProd_iff, posDef_blockDiagProd_iff, forall_and]; rfl
  have h𝒬_iff : (-blockDiagProd 𝒬).PosDef ∧ (blockDiagProd ℛ).PosDef ↔
      ∀ i, (-𝒬 i).PosDef ∧ (ℛ i).PosDef := by
    rw [← blockDiagProd_neg, posDef_blockDiagProd_iff, posDef_blockDiagProd_iff, forall_and]; rfl
  exact (and_congr_right' hQ_iff).symm.trans ((prop2_dual_network_lmi_iff H hmul).trans
    (and_congr_right' h𝒬_iff))

section Corollary2
variable {V m : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype m] [DecidableEq m]

omit [Nontrivial V] in
private lemma dual_lmi_eq_primal_lmi (A : Matrix V V ℝ) (hsym : A.IsSymm)
    (𝒬 𝒮 ℛ : V → Matrix m m ℝ) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)) =
      (-((fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))ᵀ *
        fromBlocks (blockDiagProd (fun i ↦ -ℛ i)) (blockDiagProd (fun i ↦ (𝒮 i)ᵀ))
          (blockDiagProd (fun i ↦ (𝒮 i)ᵀ))ᵀ (blockDiagProd (fun i ↦ -𝒬 i)) *
        fromRows (1 : Matrix (V × m) (V × m) ℝ) (laplacianCouplingMatrix A m))) := by
  let L := A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)
  have hL_sym : L.IsSymm := isSymm_kronecker (laplacian_isSymm hsym) isSymm_one
  rw [neg_lmi_laplacian_eq A hsym (fun i ↦ -ℛ i) (fun i ↦ (𝒮 i)ᵀ) (fun i ↦ -𝒬 i),
    fromRows_neg_transpose_one_mul_fromBlocks (M := laplacianCouplingMatrix A m),
    show laplacianCouplingMatrix A m = -L from rfl, transpose_neg, hL_sym.eq,
    show (fun i ↦ -ℛ i) = -ℛ from rfl, show (fun i ↦ -𝒬 i) = -𝒬 from rfl,
    blockDiagProd_neg, blockDiagProd_neg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← blockDiagProd_transpose,
    transpose_transpose]; abel

omit [Fintype m] in
private lemma posDef_of_sub_smul_one {R : Matrix m m ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : (R - c • (1 : Matrix m m ℝ)).PosDef) : R.PosDef := by
  rw [show R = (R - c • (1 : Matrix m m ℝ)) + c • (1 : Matrix m m ℝ) by abel]
  exact h.add_posSemidef ((PosDef.one : (1 : Matrix m m ℝ).PosDef).posSemidef.smul hc)

/-- Dual decentralized LMI, branch 1 (`𝒮ᵢ = (α/2) I`, `-(2 dᵢ)⁻¹ I ≺ 𝒬ᵢ ≺ 0`,
`ℛᵢ ≻ 2 dᵢ max(1 - α, 0) I`). -/
theorem cor2_branch1 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (𝒬 𝒮 ℛ : V → Matrix m m ℝ) (α : ℝ)
    (h𝒮 : ∀ i, 𝒮 i = ((1 / 2 : ℝ) * α) • (1 : Matrix m m ℝ))
    (h𝒬_lb : ∀ i, (𝒬 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)).PosDef)
    (h𝒬_ub : ∀ i, (-𝒬 i).PosDef)
    (hℛ_lb : ∀ i, (ℛ i - (2 * A.outWeight i * max (1 - α) 0) • (1 : Matrix m m ℝ)).PosDef) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
      (-blockDiagProd 𝒬).PosDef ∧ (blockDiagProd ℛ).PosDef := by
  refine ⟨?_, by rw [← blockDiagProd_neg]; exact posDef_blockDiagProd_iff.mpr h𝒬_ub,
    posDef_blockDiagProd_iff.mpr fun i ↦ posDef_of_sub_smul_one
      (mul_nonneg (mul_nonneg zero_le_two (outWeight_pos_of_isStronglyConnected hnn hconn i).le)
        (le_max_right _ _)) (hℛ_lb i)⟩
  rw [dual_lmi_eq_primal_lmi A hsym 𝒬 𝒮 ℛ]
  exact theorem2_branch1 hnn hsym hconn _ _ _ α
    (fun i ↦ by rw [h𝒮 i, transpose_smul, transpose_one]) h𝒬_ub
    (fun i ↦ by simpa [sub_neg_eq_add, add_comm] using h𝒬_lb i)
    (fun i ↦ by simpa [sub_neg_eq_add, neg_smul, add_comm, sub_eq_add_neg] using hℛ_lb i)

/-- Dual decentralized LMI, branch 2 (`𝒮ᵢ = 𝒮₀ ⪰ 0`, `-(2 dᵢ)⁻¹ I ≺ 𝒬ᵢ ≺ 0`,
`ℛᵢ ≻ 2 dᵢ I`). -/
theorem cor2_branch2 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (𝒬 𝒮 ℛ : V → Matrix m m ℝ) (𝒮₀ : Matrix m m ℝ)
    (h𝒮₀ : 𝒮₀.PosSemidef) (h𝒮 : ∀ i, 𝒮 i = 𝒮₀)
    (h𝒬_lb : ∀ i, (𝒬 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)).PosDef)
    (h𝒬_ub : ∀ i, (-𝒬 i).PosDef)
    (hℛ_lb : ∀ i, (ℛ i - (2 * A.outWeight i) • (1 : Matrix m m ℝ)).PosDef) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
      (-blockDiagProd 𝒬).PosDef ∧ (blockDiagProd ℛ).PosDef := by
  refine ⟨?_, by rw [← blockDiagProd_neg]; exact posDef_blockDiagProd_iff.mpr h𝒬_ub,
    posDef_blockDiagProd_iff.mpr fun i ↦ posDef_of_sub_smul_one
      (mul_nonneg zero_le_two (outWeight_pos_of_isStronglyConnected hnn hconn i).le) (hℛ_lb i)⟩
  rw [dual_lmi_eq_primal_lmi A hsym 𝒬 𝒮 ℛ]
  have h𝒮₀s : 𝒮₀ᵀ = 𝒮₀ := (Matrix.isHermitian_iff_isSymm.mp h𝒮₀.isHermitian).eq
  exact theorem2_branch2 hnn hsym hconn _ _ _ 𝒮₀ h𝒮₀ (fun i ↦ by rw [h𝒮 i, h𝒮₀s]) h𝒬_ub
    (fun i ↦ by simpa [sub_neg_eq_add, add_comm] using h𝒬_lb i)
    (fun i ↦ by simpa [sub_neg_eq_add, neg_smul, sub_eq_add_neg, add_comm] using hℛ_lb i)

/-- Dual decentralized LMI, branch 3 (`0 ⪯ 𝒮ᵢ ≺ (3 dᵢ)⁻¹ I`, `-(2 dᵢ)⁻¹ I ≺ 𝒬ᵢ ≺ 0`,
`ℛᵢ - 𝒮ᵢ ≻ 4 dᵢ I`). -/
theorem cor2_branch3 {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (𝒬 𝒮 ℛ : V → Matrix m m ℝ) (h𝒮_nn : ∀ i, (𝒮 i).PosSemidef)
    (h𝒮_ub : ∀ i, ((3 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - 𝒮 i).PosDef)
    (h𝒬_lb : ∀ i, (𝒬 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)).PosDef)
    (h𝒬_ub : ∀ i, (-𝒬 i).PosDef)
    (hℛ𝒮 : ∀ i, (ℛ i - 𝒮 i - (4 * A.outWeight i) • (1 : Matrix m m ℝ)).PosDef) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
      (-blockDiagProd 𝒬).PosDef ∧ (blockDiagProd ℛ).PosDef := by
  have h𝒮_sym : ∀ i, (𝒮 i)ᵀ = 𝒮 i := fun i ↦
    (Matrix.isHermitian_iff_isSymm.mp (h𝒮_nn i).isHermitian).eq
  refine ⟨?_, by rw [← blockDiagProd_neg]; exact posDef_blockDiagProd_iff.mpr h𝒬_ub,
    posDef_blockDiagProd_iff.mpr fun i ↦ by
      rw [show ℛ i = (ℛ i - 𝒮 i) + 𝒮 i by abel]
      exact (posDef_of_sub_smul_one (mul_nonneg (by norm_num)
        (outWeight_pos_of_isStronglyConnected hnn hconn i).le) (hℛ𝒮 i)).add_posSemidef (h𝒮_nn i)⟩
  rw [dual_lmi_eq_primal_lmi A hsym 𝒬 𝒮 ℛ]
  exact theorem2_branch3 hnn hsym hconn _ _ _
    (fun i ↦ by rw [h𝒮_sym i]; exact h𝒮_nn i) (fun i ↦ by rw [h𝒮_sym i]; exact h𝒮_ub i)
    h𝒬_ub (fun i ↦ by simpa [sub_neg_eq_add, add_comm] using h𝒬_lb i)
    (fun i ↦ by
      rw [h𝒮_sym i, show -(4 * A.outWeight i) • (1 : Matrix m m ℝ) - (-ℛ i + 𝒮 i) =
        ℛ i - 𝒮 i - (4 * A.outWeight i) • (1 : Matrix m m ℝ) by rw [neg_smul]; abel]
      exact hℛ𝒮 i)

/-- Dual decentralized LMI, branch 4 unconditional conclusion: guarantees the dual network matrix
inequality and `ℛ ≻ 0` (without forcing `𝒬 ≺ 0`). -/
theorem cor2_branch4_matrix {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (𝒬 𝒮 ℛ : V → Matrix m m ℝ) (h𝒮_nn : ∀ i, (𝒮 i).PosSemidef)
    (h𝒬𝒮 : ∀ i, (𝒬 i - 𝒮 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)).PosDef)
    (hℛ𝒮 : ∀ i, (ℛ i - (2 : ℝ) • 𝒮 i).PosDef)
    (hℛ_deg : ∀ i, (ℛ i - (4 * A.outWeight i) • (1 : Matrix m m ℝ)).PosDef) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
      (blockDiagProd ℛ).PosDef := by
  have h𝒮_sym : ∀ i, (𝒮 i)ᵀ = 𝒮 i := fun i ↦
    (Matrix.isHermitian_iff_isSymm.mp (h𝒮_nn i).isHermitian).eq
  refine ⟨?_, posDef_blockDiagProd_iff.mpr fun i ↦ posDef_of_sub_smul_one
    (mul_nonneg (by norm_num) (outWeight_pos_of_isStronglyConnected hnn hconn i).le) (hℛ_deg i)⟩
  rw [dual_lmi_eq_primal_lmi A hsym 𝒬 𝒮 ℛ]
  exact theorem2_branch4 hnn hsym hconn _ _ _ (fun i ↦ by rw [h𝒮_sym i]; exact h𝒮_nn i)
    (fun i ↦ by
      rw [h𝒮_sym i, show (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) - (-𝒬 i + 𝒮 i) =
        𝒬 i - 𝒮 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ) by abel]; exact h𝒬𝒮 i)
    (fun i ↦ by
      rw [h𝒮_sym i, show -(2 : ℝ) • 𝒮 i - (-ℛ i) = ℛ i - (2 : ℝ) • 𝒮 i by rw [neg_smul]; abel]
      exact hℛ𝒮 i)
    (fun i ↦ by
      rw [show -(4 * A.outWeight i) • (1 : Matrix m m ℝ) - (-ℛ i) =
        ℛ i - (4 * A.outWeight i) • (1 : Matrix m m ℝ) by rw [neg_smul]; abel]; exact hℛ_deg i)

/-- Dual decentralized LMI, branch 4 together with `𝒬ᵢ ≺ 0`: guarantees the full dual condition
equivalent to the primal network LMI via dualization. -/
theorem cor2_branch4_full {A : Matrix V V ℝ} (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hconn : A.IsStronglyConnected) (𝒬 𝒮 ℛ : V → Matrix m m ℝ) (h𝒮_nn : ∀ i, (𝒮 i).PosSemidef)
    (h𝒬𝒮 : ∀ i, (𝒬 i - 𝒮 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix m m ℝ)).PosDef)
    (h𝒬_ub : ∀ i, (-𝒬 i).PosDef) (hℛ𝒮 : ∀ i, (ℛ i - (2 : ℝ) • 𝒮 i).PosDef)
    (hℛ_deg : ∀ i, (ℛ i - (4 * A.outWeight i) • (1 : Matrix m m ℝ)).PosDef) :
    ((fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ))ᵀ *
      fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
      fromRows (-(laplacianCouplingMatrix A m)ᵀ) (1 : Matrix (V × m) (V × m) ℝ)).PosDef ∧
      (-blockDiagProd 𝒬).PosDef ∧ (blockDiagProd ℛ).PosDef := by
  obtain ⟨hLMI, hℛ_pd⟩ := cor2_branch4_matrix hnn hsym hconn 𝒬 𝒮 ℛ h𝒮_nn h𝒬𝒮 hℛ𝒮 hℛ_deg
  exact ⟨hLMI, by rw [← blockDiagProd_neg]; exact posDef_blockDiagProd_iff.mpr h𝒬_ub, hℛ_pd⟩
end Corollary2
end DualLMI

/-! ### 3. Continuous-Time Passivity, Microgrid Control, and Active Witnesses -/

section MicrogridAndWitnesses

private lemma k2_graph_props :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ A.IsStronglyConnected ∧ ∀ i, A.outWeight i = 1 := by
  intro A; refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun i j ↦ ?_,
    fun i ↦ by fin_cases i <;> simp [outWeight_def, A]⟩
  have h01 : A.supportDigraph.Adj 0 1 := by simp [A]
  have h10 : A.supportDigraph.Adj 1 0 := by simp [A]
  fin_cases i <;> fin_cases j <;> [exact .refl; exact .single h01; exact .single h10; exact .refl]

/-- Concrete `N = 2, m = 1` witness (`K₂`, `dᵢ = 1`, `𝒮ᵢ = 1`, `𝒬ᵢ = 1`, `ℛᵢ = 5`) showing that
the literal conditions of the fourth dual branch hold together with the dual matrix inequality
and `ℛ ≻ 0`, while `¬ (-blockDiagProd 𝒬).PosDef`. -/
theorem cor2_branch4_literal_not_neg_posDef_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let 𝒬 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let 𝒮 : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let ℛ : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (5 : ℝ) • 1
    A.IsNonnegWeightMatrix ∧ A.IsSymm ∧ A.IsStronglyConnected ∧ (∀ i, (𝒮 i).PosSemidef) ∧
      (∀ i, (𝒬 i - 𝒮 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) ∧
      (∀ i, (ℛ i - (2 : ℝ) • 𝒮 i).PosDef) ∧
      (∀ i, (ℛ i - (4 * A.outWeight i) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) ∧
      ((fromRows (-(laplacianCouplingMatrix A (Fin 1))ᵀ)
          (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ))ᵀ *
        fromBlocks (blockDiagProd 𝒬) (blockDiagProd 𝒮) (blockDiagProd 𝒮)ᵀ (blockDiagProd ℛ) *
        fromRows (-(laplacianCouplingMatrix A (Fin 1))ᵀ)
          (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)).PosDef ∧
      (blockDiagProd ℛ).PosDef ∧ ¬ (-blockDiagProd 𝒬).PosDef := by
  intro A 𝒬 𝒮 ℛ; obtain ⟨hnn, hsym, hconn, hd⟩ := k2_graph_props
  have h𝒮_nn : ∀ i, (𝒮 i).PosSemidef := fun _ ↦ PosSemidef.one
  have h𝒬𝒮 : ∀ i, (𝒬 i - 𝒮 i + (2 * A.outWeight i)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    fun i ↦ by
      rw [hd i]; simpa [𝒬, 𝒮] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul
        (by norm_num : (0 : ℝ) < (2 * 1)⁻¹)
  have hℛ𝒮 : ∀ i, (ℛ i - (2 : ℝ) • 𝒮 i).PosDef := fun i ↦ by
    rw [show ℛ i - (2 : ℝ) • 𝒮 i = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      dsimp only [ℛ, 𝒮]; ext a b; simp; ring]; exact PosDef.one.smul (by norm_num)
  have hℛ_deg : ∀ i, (ℛ i - (4 * A.outWeight i) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    fun i ↦ by
      rw [hd i, show ℛ i - (4 * 1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by dsimp only [ℛ]; ext a b; simp; ring]
      exact PosDef.one.smul zero_lt_one
  obtain ⟨hLMI, hℛ_pd⟩ := cor2_branch4_matrix hnn hsym hconn 𝒬 𝒮 ℛ h𝒮_nn h𝒬𝒮 hℛ𝒮 hℛ_deg
  have hnot : ¬ (-blockDiagProd 𝒬).PosDef := fun hpd ↦ by
    have h0 := hpd.diag_pos (i := (0, 0)); norm_num [𝒬] at h0
  exact ⟨hnn, hsym, hconn, h𝒮_nn, h𝒬𝒮, hℛ𝒮, hℛ_deg, hLMI, hℛ_pd, hnot⟩

/-- Active nonlinear 2-node network stability witness combining decentralized LMI verification
with the nonlinear asymptotic stability theorem. -/
theorem coupled_two_node_nonlinear_stability_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let f : ∀ _ : Fin 2, (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x u ↦
      fun a ↦ (1 / 4 : ℝ) * (x a / (1 + x a ^ 2)) + (1 / 5 : ℝ) * u a
    let h : ∀ _ : Fin 2, (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ x
    let H := laplacianCouplingMatrix A (Fin 1)
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (coupledNetworkDynamics f h H) 0 ∧
      Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
        (coupledNetworkDynamics f h H) Set.univ 0 := by
  intro A f h H; obtain ⟨hnn, hsym, hconn, hd⟩ := k2_graph_props
  have hSys : ∀ i, IsAdmissibleDTSys (f i) (h i) := fun i ↦ by
    have hcd : ContDiff ℝ 1 (Function.uncurry (f i)) := by
      refine contDiff_pi.mpr fun a ↦ ?_
      have hx : ContDiff ℝ 1 (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 a) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) a).contDiff).comp
          contDiff_fst
      have hu : ContDiff ℝ 1 (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 a) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) a).contDiff).comp
          contDiff_snd
      exact (contDiff_const.mul (hx.div (contDiff_const.add (hx.pow 2)) fun z ↦
        ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).add (contDiff_const.mul hu)
    exact ⟨hcd.locallyLipschitz, continuous_id, by ext a; simp [f], rfl⟩
  let Q : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (-(7 / 2 : ℝ)) • 1
  let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let R : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (8 / 25 : ℝ) • 1
  let V_store : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ (4 : ℝ) * (x ⬝ᵥ x)
  have h4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := PosDef.one.smul (by norm_num)
  have hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i) := fun _ ↦ by
    simpa [V_store, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
      posDef_isPosDefFun_quad h4
  have hV_cont : ∀ i, Continuous (V_store i) := fun _ ↦ by dsimp only [V_store]; fun_prop
  have hV_rad : ∀ i, IsRadiallyUnbounded (V_store i) := fun _ ↦ by
    simpa [V_store, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
      isRadiallyUnbounded_quad_posDef h4
  have hDiss : ∀ i, ∀ xi : Fin 1 → ℝ, ∀ ui,
      V_store i (f i xi ui) - V_store i xi ≤ qsrSupply (Q i) (S i) (R i) (h i xi) ui := by
    intro i xi ui; dsimp only [V_store, f, h, Q, S, R]
    simp only [dotProduct, Fin.sum_univ_one, qsrSupply_apply, smul_mulVec, one_mulVec,
      zero_mulVec, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; set x₀ := xi 0; set u₀ := ui 0
    have hfrac_sq : (x₀ / (1 + x₀ ^ 2)) ^ 2 ≤ x₀ ^ 2 := by
      rw [div_pow]
      exact div_le_self (sq_nonneg x₀) (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg x₀)))
    have hcomb : ((1 / 4 : ℝ) * (x₀ / (1 + x₀ ^ 2)) + (1 / 5 : ℝ) * u₀) ^ 2 ≤
        2 * ((1 / 4 : ℝ) * (x₀ / (1 + x₀ ^ 2))) ^ 2 + 2 * ((1 / 5 : ℝ) * u₀) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * (x₀ / (1 + x₀ ^ 2)) - (1 / 5 : ℝ) * u₀)]
    nlinarith
  have hLMI : (-((fromRows (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd Q) (blockDiagProd S) (blockDiagProd S)ᵀ (blockDiagProd R) *
      fromRows (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) H)).PosDef := by
    refine theorem2_branch2 hnn hsym hconn Q S R 0 PosSemidef.zero (fun _ ↦ rfl)
      (fun _ ↦ PosDef.one.smul (by norm_num)) ?_ ?_
    · intro i; rw [hd i, show (2 * (1 : ℝ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - R i =
        (9 / 50 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by dsimp [R]; ext a b; simp; ring]
      exact PosDef.one.smul (by norm_num)
    · intro i; rw [hd i, show -(2 * (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Q i =
        (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by dsimp [Q]; ext a b; simp; ring]
      exact PosDef.one.smul (by norm_num)
  have hZSD : ∀ i, IsZeroStateDetectable (f i) (h i) := fun _ x _ hh ↦ by
    rw [show x = 0 from funext fun k ↦ hh k]; exact tendsto_const_nhds
  exact ⟨thm1_network_asymptotically_stable f h H (fun _ ↦ Set.univ) Q S R V_store hSys
      (fun _ ↦ Filter.univ_mem) hV_pd (fun i ↦ (hV_cont i).continuousOn)
      (fun i xi _ ui ↦ hDiss i xi ui) hLMI hZSD,
    cor1_network_globally_asymptotically_stable f h H Q S R V_store hSys hV_pd hV_cont hV_rad
      hDiss hLMI hZSD⟩

/-- Coupled continuous-time control-affine network dynamics (`Eqs. (23a)–(23b)`):
`ẋᵢ = fᵢ(xᵢ) + gᵢ(xᵢ) uᵢ` under Laplacian coupling `u = -(A.outLaplacian ⊗ₖ I_m) y` with
`yᵢ = hᵢ(xᵢ)`. -/
@[expose, nolint defsWithUnderscore]
def coupledControlAffineCTDynamics {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → Type*} {m : Type*} [Fintype m] [DecidableEq m]
    (f : ∀ i : V, (n i → ℝ) → (n i → ℝ)) (g : ∀ i : V, (n i → ℝ) → Matrix (n i) m ℝ)
    (h : ∀ i : V, (n i → ℝ) → (m → ℝ)) (A : Matrix V V ℝ)
    (x : ∀ i : V, n i → ℝ) : ∀ i : V, n i → ℝ :=
  fun i ↦ f i (x i) + g i (x i) *ᵥ
    (fun a ↦ (laplacianCouplingMatrix A m *ᵥ stackedOutput h x) (i, a))

theorem coupledControlAffineCTDynamics_def {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → Type*} {m : Type*} [Fintype m] [DecidableEq m]
    (f : ∀ i : V, (n i → ℝ) → (n i → ℝ)) (g : ∀ i : V, (n i → ℝ) → Matrix (n i) m ℝ)
    (h : ∀ i : V, (n i → ℝ) → (m → ℝ)) (A : Matrix V V ℝ)
    (x : ∀ i : V, n i → ℝ) : coupledControlAffineCTDynamics f g h A x =
      fun i ↦ f i (x i) + g i (x i) *ᵥ
        (fun a ↦ (laplacianCouplingMatrix A m *ᵥ stackedOutput h x) (i, a)) := rfl

@[simp, grind =]
theorem coupledControlAffineCTDynamics_apply {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → Type*} {m : Type*} [Fintype m] [DecidableEq m]
    (f : ∀ i : V, (n i → ℝ) → (n i → ℝ)) (g : ∀ i : V, (n i → ℝ) → Matrix (n i) m ℝ)
    (h : ∀ i : V, (n i → ℝ) → (m → ℝ)) (A : Matrix V V ℝ)
    (x : ∀ i : V, n i → ℝ) (i : V) : coupledControlAffineCTDynamics f g h A x i =
      f i (x i) + g i (x i) *ᵥ
        (fun a ↦ (laplacianCouplingMatrix A m *ᵥ stackedOutput h x) (i, a)) := rfl

/-- Continuous-time Laplacian network of passive control-affine subsystems (`Fact 1`):
if each subsystem `ẋᵢ = fᵢ(xᵢ) + gᵢ(xᵢ) uᵢ, yᵢ = hᵢ(xᵢ)` (`fᵢ(0) = 0`,
`hᵢ(0) = 0`) is passive with a differentiable positive definite storage function `V_store i`, then
the origin `0` is Lyapunov stable under undirected nonnegative Laplacian coupling. -/
theorem fact_chopra_ct_passive_network_lyapunov_stable {V : Type*} [Fintype V] [DecidableEq V]
    {n : V → Type*} [∀ i, Fintype (n i)] {m : Type*} [Fintype m] [DecidableEq m]
    {f : ∀ i : V, (n i → ℝ) → (n i → ℝ)} {g : ∀ i : V, (n i → ℝ) → Matrix (n i) m ℝ}
    {h : ∀ i : V, (n i → ℝ) → (m → ℝ)} (A : Matrix V V ℝ)
    (hnn : A.IsNonnegWeightMatrix) (hsym : A.IsSymm)
    (hf0 : ∀ i, f i 0 = 0) (hh0 : ∀ i, h i 0 = 0)
    (V_store : ∀ i : V, (n i → ℝ) → ℝ)
    (hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i))
    (hV_diff : ∀ i, Differentiable ℝ (V_store i))
    (hPass : ∀ i (xi : n i → ℝ) (ui : m → ℝ),
      fderiv ℝ (V_store i) xi (f i xi + g i xi *ᵥ ui) ≤ h i xi ⬝ᵥ ui) :
    ODE.IsLyapunovStable (coupledControlAffineCTDynamics f g h A) 0 := by
  let F := coupledControlAffineCTDynamics f g h A
  have hF0 : F 0 = 0 := by
    ext i c
    rw [show F 0 i c = coupledControlAffineCTDynamics f g h A 0 i c from rfl,
      coupledControlAffineCTDynamics_apply, stackedOutput_zero hh0, mulVec_zero]
    change (f i 0 + g i 0 *ᵥ 0) c = 0
    simp [hf0 i]
  let Vtot : (∀ i : V, n i → ℝ) → ℝ := fun x ↦ ∑ i : V, V_store i (x i)
  have hpi : Set.pi Set.univ (fun i : V ↦ (Set.univ : Set (n i → ℝ))) = Set.univ := by ext; simp
  have hVtot_pd : IsPosDefFun Set.univ Vtot := hpi ▸ isPosDefFun_pi_sum hV_pd
  have hVtot_cont : Continuous Vtot :=
    continuous_finsetSum _ fun i _ ↦ (hV_diff i).continuous.comp (continuous_apply i)
  have hV_mono : ∀ (T : ℝ) (x : ℝ → ∀ i : V, n i → ℝ),
      ODE.IsLocalForwardODESol F Set.univ (x 0) T x → ∀ t ∈ Icc 0 T, Vtot (x t) ≤ Vtot (x 0) := by
    intro T x hx t ht
    have hcont : ContinuousOn (fun s ↦ Vtot (x s)) (Icc 0 T) :=
      hVtot_cont.comp_continuousOn hx.continuousOn
    have hderiv : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ Vtot (x u))
        (∑ i : V, fderiv ℝ (V_store i) (x s i) (F (x s) i)) (Ici s) s := by
      intro s hs
      have hxs : HasDerivWithinAt x (F (x s)) (Ici s) s := hx.hasDerivWithinAt_Ici hs
      have hsum_d : HasDerivWithinAt (∑ i : V, fun u ↦ V_store i (x u i))
          (∑ i : V, fderiv ℝ (V_store i) (x s i) (F (x s) i)) (Ici s) s :=
        HasDerivWithinAt.sum fun i _ ↦ by
          have hproj : HasFDerivAt (fun z : ∀ j : V, n j → ℝ ↦ z i)
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : V ↦ n j → ℝ) i) (x s) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : V ↦ n j → ℝ) i).hasFDerivAt
          have hxi : HasDerivWithinAt (fun u ↦ x u i) (F (x s) i) (Ici s) s :=
            hproj.comp_hasDerivWithinAt s hxs
          exact (hV_diff i (x s i)).hasFDerivAt.comp_hasDerivWithinAt s hxi
      rwa [Finset.sum_fn] at hsum_d
    have hnonpos : ∀ s ∈ Ico 0 T,
        ∑ i : V, fderiv ℝ (V_store i) (x s i) (F (x s) i) ≤ -0 * Vtot (x s) := by
      intro s _
      rw [neg_zero, zero_mul]
      have h1 : ∑ i : V, fderiv ℝ (V_store i) (x s i) (F (x s) i) ≤
          ∑ i : V, h i (x s i) ⬝ᵥ
            (fun a ↦ (laplacianCouplingMatrix A m *ᵥ stackedOutput h (x s)) (i, a)) :=
        Finset.sum_le_sum fun i _ ↦ hPass i (x s i) _
      have h2 : ∑ i : V, h i (x s i) ⬝ᵥ
            (fun a ↦ (laplacianCouplingMatrix A m *ᵥ stackedOutput h (x s)) (i, a)) =
          -(stackedOutput h (x s) ⬝ᵥ
            ((A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ stackedOutput h (x s))) := by
        rw [laplacianCouplingMatrix_def, neg_mulVec]
        simp [dotProduct, Fintype.sum_prod_type]
      have hLpsd : (A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)).PosSemidef :=
        posSemidef_kronecker_one (laplacian_posSemidef hnn hsym)
      have h3 : 0 ≤ stackedOutput h (x s) ⬝ᵥ
          ((A.outLaplacian ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ stackedOutput h (x s)) := by
        simpa only [star_trivial] using hLpsd.dotProduct_mulVec_nonneg (stackedOutput h (x s))
      linarith
    have hbd := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hcont hderiv hnonpos ht
    simpa using hbd
  refine ⟨hF0, fun ε hε ↦ ?_⟩
  rcases subsingleton_or_nontrivial (∀ i : V, n i → ℝ) with hsub | hnt
  · refine ⟨1, zero_lt_one, fun T _ x _ _ t _ ↦ ?_⟩
    simpa [Subsingleton.elim (x t) 0] using hε
  · let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε
    let S : Set (∀ i : V, n i → ℝ) := Metric.sphere 0 r
    have hS_cpt : IsCompact S := isCompact_sphere 0 r
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr hr_pos.le
    obtain ⟨z₀, hz₀S, hz₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hVtot_cont.continuousOn
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0; rw [h0, Metric.mem_sphere, dist_self] at hz₀S; linarith
    have hm_pos : 0 < Vtot z₀ := hVtot_pd.pos (mem_univ z₀) hz₀_ne
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hVtot_cont.continuousAt (Vtot z₀) hm_pos
    let δ : ℝ := min δ₁ r
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hr_pos
    refine ⟨δ, hδ_pos, fun T _ x hx hinit t ht ↦ ?_⟩
    rw [sub_zero] at hinit ⊢
    have hV0_lt : Vtot (x 0) < Vtot z₀ := by
      have hdist := hδ₁ (by rw [dist_zero_right]; exact hinit.trans_le (min_le_left _ _))
      rw [hVtot_pd.map_zero, Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hlt_r : ‖x t‖ < r := by
      by_contra! hge
      have h0_lt : ‖x 0‖ < r := hinit.trans_le (min_le_right _ _)
      have hnorm_cont : ContinuousOn (fun s ↦ ‖x s‖) (Icc 0 t) :=
        continuous_norm.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
      have hmem_ivt : r ∈ (fun s ↦ ‖x s‖) '' Icc 0 t :=
        intermediate_value_Icc ht.1 hnorm_cont ⟨h0_lt.le, hge⟩
      obtain ⟨s, hs, hxs_r⟩ := hmem_ivt
      have hxs_S : x s ∈ S := by rw [Metric.mem_sphere, dist_zero_right]; exact hxs_r
      have hmin_le : Vtot z₀ ≤ Vtot (x s) := hz₀_min hxs_S
      have hmono_le : Vtot (x s) ≤ Vtot (x 0) :=
        hV_mono T x hx s ⟨hs.1, hs.2.trans ht.2⟩
      linarith
    exact hlt_r.trans (half_lt_self hε)

/-- Continuous-time Buck-converter DGU electrical passivity and Laplacian network energy
dissipation (`Fact 1` / `Section V`): for parameters `Yᵢ, Rᵢ, Lᵢ, Cᵢ > 0` and proportional
current feedback `Kᵢ = [0, K_{I,i}]` with `K_{I,i} ≤ 0`, the closed-loop time derivative of the
stored energy `Eᵢ(Vᵢ, Iᵢ) = (1/2) Cᵢ Vᵢ² + (1/2) Lᵢ Iᵢ²` satisfies
`Ėᵢ = -(Yᵢ Vᵢ² + (Rᵢ - K_{I,i}) Iᵢ²) + yᵢ uᵢ` and sums to `∑ᵢ Ėᵢ ≤ 0` under resistive line
coupling `u = -L y`. -/
theorem ct_buck_dgu_passivity_and_network_lyapunov {V : Type*} [Fintype V] [DecidableEq V]
    (Adj : Matrix V V ℝ) (hnn : Adj.IsNonnegWeightMatrix) (hsym : Adj.IsSymm)
    (Y R L C K_I : V → ℝ) (hY : ∀ i, 0 < Y i) (hR : ∀ i, 0 < R i) (hL : ∀ i, 0 < L i)
    (hC : ∀ i, 0 < C i) (hK : ∀ i, K_I i ≤ 0) (x : V → Fin 2 → ℝ) :
    let u : V → ℝ := fun i ↦ ∑ j : V, Adj i j * (x j 0 - x i 0)
    let xdot : V → Fin 2 → ℝ := fun i ↦ ![
      -(Y i / C i) * x i 0 + (1 / C i) * x i 1 + (1 / C i) * u i,
      -(1 / L i) * x i 0 - ((R i - K_I i) / L i) * x i 1]
    (∀ i, C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1 =
      -(Y i * x i 0 ^ 2 + (R i - K_I i) * x i 1 ^ 2) + x i 0 * u i) ∧
    (∑ i : V, (C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1) =
      -(∑ i : V, (Y i * x i 0 ^ 2 + (R i - K_I i) * x i 1 ^ 2)) -
        ((fun i ↦ x i 0) ⬝ᵥ (Adj.outLaplacian *ᵥ fun i ↦ x i 0))) ∧
    (∑ i : V, (C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1) ≤ 0) := by
  intro u xdot
  have hlocal : ∀ i, C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1 =
      -(Y i * x i 0 ^ 2 + (R i - K_I i) * x i 1 ^ 2) + x i 0 * u i := fun i ↦ by
    have hCi : C i ≠ 0 := (hC i).ne'; have hLi : L i ≠ 0 := (hL i).ne'
    dsimp only [xdot]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  have hcouple : ∑ i : V, x i 0 * u i =
      -((fun i ↦ x i 0) ⬝ᵥ (Adj.outLaplacian *ᵥ fun i ↦ x i 0)) := by
    have hLap : ∀ i : V, (Adj.outLaplacian *ᵥ fun j ↦ x j 0) i = -u i := fun i ↦ by
      simp only [mulVec, dotProduct, outLaplacian_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, outWeight_def, u, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [dotProduct, hLap, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hglobal : ∑ i : V, (C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1) =
      -(∑ i : V, (Y i * x i 0 ^ 2 + (R i - K_I i) * x i 1 ^ 2)) -
        ((fun i ↦ x i 0) ⬝ᵥ (Adj.outLaplacian *ᵥ fun i ↦ x i 0)) := by
    simp_rw [hlocal, Finset.sum_add_distrib, Finset.sum_neg_distrib, hcouple]
    rw [sub_eq_add_neg]; congr 1; simp only [neg_add_rev, Finset.sum_add_distrib]
  have hle : ∑ i : V, (C i * x i 0 * xdot i 0 + L i * x i 1 * xdot i 1) ≤ 0 := by
    rw [hglobal]
    have h1 : 0 ≤ ∑ i : V, (Y i * x i 0 ^ 2 + (R i - K_I i) * x i 1 ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (mul_nonneg (hY i).le (sq_nonneg _))
        (mul_nonneg (by linarith [hR i, hK i]) (sq_nonneg _))
    have h2 : 0 ≤ (fun i ↦ x i 0) ⬝ᵥ (Adj.outLaplacian *ᵥ fun i ↦ x i 0) := by
      have h0 := (laplacian_posSemidef hnn hsym).dotProduct_mulVec_nonneg (fun i ↦ x i 0)
      rwa [star_trivial] at h0
    linarith
  exact ⟨hlocal, hglobal, hle⟩

/-- Continuous-time Lyapunov stability (`ODE.IsLyapunovStable ... 0`) of the resistive-line
interconnected Buck-converter DGU microgrid (`Eqs. (24)–(26)` / `Section V`) with proportional
current feedback `K_I i ≤ 0`, instantiating `fact_chopra_ct_passive_network_lyapunov_stable`
with electrical energy storage `Eᵢ(xᵢ) = (1/2) Cᵢ (xᵢ 0)² + (1/2) Lᵢ (xᵢ 1)²`. -/
theorem ct_buck_dgu_network_isLyapunovStable {V : Type*} [Fintype V] [DecidableEq V]
    (Adj : Matrix V V ℝ) (hnn : Adj.IsNonnegWeightMatrix) (hsym : Adj.IsSymm)
    (Y R L C K_I : V → ℝ) (hY : ∀ i, 0 < Y i) (hR : ∀ i, 0 < R i) (hL : ∀ i, 0 < L i)
    (hC : ∀ i, 0 < C i) (hK : ∀ i, K_I i ≤ 0) :
    let f : V → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i xi ↦
      ![-(Y i / C i) * xi 0 + (1 / C i) * xi 1,
        -(1 / L i) * xi 0 - ((R i - K_I i) / L i) * xi 1]
    let g : V → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := fun i _ ↦
      Matrix.of ![![1 / C i], ![0]]
    let h : V → (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ xi ↦ ![xi 0]
    ODE.IsLyapunovStable (coupledControlAffineCTDynamics f g h Adj) 0 := by
  intro f g h
  let E_store : V → (Fin 2 → ℝ) → ℝ := fun i xi ↦
    (1 / 2 : ℝ) * C i * xi 0 ^ 2 + (1 / 2 : ℝ) * L i * xi 1 ^ 2
  have hE_pd : ∀ i, IsPosDefFun Set.univ (E_store i) := fun i ↦ by
    refine ⟨mem_univ 0, by simp [E_store], fun xi _ hne ↦ ?_⟩
    have hne' : xi 0 ≠ 0 ∨ xi 1 ≠ 0 := by
      by_contra! hall
      exact hne (funext fun k ↦ by fin_cases k <;> [exact hall.1; exact hall.2])
    rcases hne' with h0 | h1
    · have hsq : 0 < xi 0 ^ 2 := sq_pos_of_ne_zero h0
      have hnn1 : 0 ≤ (1 / 2 : ℝ) * L i * xi 1 ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (hL i).le) (sq_nonneg _)
      have hp0 : 0 < (1 / 2 : ℝ) * C i * xi 0 ^ 2 :=
        mul_pos (mul_pos (by norm_num) (hC i)) hsq
      dsimp only [E_store]; linarith
    · have hsq : 0 < xi 1 ^ 2 := sq_pos_of_ne_zero h1
      have hnn0 : 0 ≤ (1 / 2 : ℝ) * C i * xi 0 ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (hC i).le) (sq_nonneg _)
      have hp1 : 0 < (1 / 2 : ℝ) * L i * xi 1 ^ 2 :=
        mul_pos (mul_pos (by norm_num) (hL i)) hsq
      dsimp only [E_store]; linarith
  have hE_fderiv : ∀ i (xi : Fin 2 → ℝ), HasFDerivAt (E_store i)
      ((C i * xi 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (L i * xi 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) xi := by
    intro i xi
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hd0 := ((p0.hasFDerivAt (x := xi)).mul (p0.hasFDerivAt (x := xi))).const_mul
      ((1 / 2 : ℝ) * C i)
    have hd1 := ((p1.hasFDerivAt (x := xi)).mul (p1.hasFDerivAt (x := xi))).const_mul
      ((1 / 2 : ℝ) * L i)
    have hsum := hd0.add hd1
    have hfun : E_store i = fun z : Fin 2 → ℝ ↦
        (1 / 2 : ℝ) * C i * (p0 z * p0 z) + (1 / 2 : ℝ) * L i * (p1 z * p1 z) := by
      ext z; simp [E_store, p0, p1, sq]
    rw [hfun]
    refine hsum.congr_fderiv ?_
    ext v; simp [p0, p1]; ring
  have hE_diff : ∀ i, Differentiable ℝ (E_store i) := fun i xi ↦
    (hE_fderiv i xi).differentiableAt
  have hPass : ∀ i (xi : Fin 2 → ℝ) (ui : Fin 1 → ℝ),
      fderiv ℝ (E_store i) xi (f i xi + g i xi *ᵥ ui) ≤ h i xi ⬝ᵥ ui := by
    intro i xi ui
    rw [(hE_fderiv i xi).fderiv]
    have hCi : C i ≠ 0 := (hC i).ne'; have hLi : L i ≠ 0 := (hL i).ne'
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply,
      f, g, h, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero]
    have hident : C i * xi 0 * (-(Y i / C i) * xi 0 + 1 / C i * xi 1 + 1 / C i * ui 0) +
        L i * xi 1 * (-(1 / L i) * xi 0 - (R i - K_I i) / L i * xi 1) =
        -(Y i * xi 0 ^ 2 + (R i - K_I i) * xi 1 ^ 2) + xi 0 * ui 0 := by
      field_simp; ring
    rw [hident]
    have h1 : 0 ≤ Y i * xi 0 ^ 2 := mul_nonneg (hY i).le (sq_nonneg _)
    have h2 : 0 ≤ (R i - K_I i) * xi 1 ^ 2 :=
      mul_nonneg (by linarith [hR i, hK i]) (sq_nonneg _)
    linarith
  exact fact_chopra_ct_passive_network_lyapunov_stable Adj hnn hsym
    (fun i ↦ by ext k; fin_cases k <;> simp [f])
    (fun _ ↦ by ext k; fin_cases k; simp [h]) E_store hE_pd hE_diff hPass

/-- Discretized Buck-converter DGU microgrid network stability witness (`Section V`): a 2-node
resistive microgrid (`R₁₂ = 2 Ω`, `Adj_{01} = 0.5 S`, degree `dᵢ = 0.5`) discretized with forward
Euler at stepsize `h = 0.001` (with nominal Buck parameters `R = 0.2, L = 0.0025, C = 0.01,
Y = 0.02`) admits decentralized dual-LMI dissipative state-feedback controllers (`K₀ = Z₀ P₀⁻¹`)
satisfying `dualControlLMI`, Corollary 2 branch 1 (`α = 1`), and global asymptotic stability of
the coupled discrete-time microgrid network (`Theorem 1` / `Corollary 1`). -/
theorem dt_buck_dgu_euler_network_stability_witness :
    let Adj : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 - 0.002, 0.1], ![-0.4, 1 - 0.08]]
    let B₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![0.4]]
    let G₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0.1], ![0]]
    let C₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let K₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -(0.92 / 0.4)]]
    let f : ∀ _ : Fin 2, (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
      fun _ x u ↦ (A₀ + B₀ * K₀) *ᵥ x + G₀ *ᵥ u
    let h : ∀ _ : Fin 2, (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun _ x ↦ C₀ *ᵥ x
    let H := laplacianCouplingMatrix Adj (Fin 1)
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (coupledNetworkDynamics f h H) Set.univ 0 ∧
      (coupledLinearMatrix (fun _ ↦ A₀ + B₀ * K₀) (fun _ ↦ G₀) (fun _ ↦ C₀) H).IsSchurStable := by
  intro Adj A₀ B₀ G₀ C₀ K₀ f h H
  have hAdj_nn : Adj.IsNonnegWeightMatrix := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Adj]
  have hAdj_sym : Adj.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Adj]
  have hAdj_conn : Adj.IsStronglyConnected := fun i j ↦ by
    have h01 : Adj.supportDigraph.Adj 0 1 := by norm_num [Adj]
    have h10 : Adj.supportDigraph.Adj 1 0 := by norm_num [Adj]
    fin_cases i <;> fin_cases j <;> [exact .refl; exact .single h01; exact .single h10; exact .refl]
  have hAdj_d : ∀ i, Adj.outWeight i = (1 / 2 : ℝ) := fun i ↦ by
    fin_cases i <;> norm_num [outWeight_def, Adj]
  let 𝒬₀ : Matrix (Fin 1) (Fin 1) ℝ := (-(1 / 2 : ℝ)) • 1
  let 𝒮₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let ℛ₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100 : ℝ) • 1
  let Q₀ : Matrix (Fin 1) (Fin 1) ℝ := (-(2 / 51 : ℝ)) • 1
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := (100 / 51 : ℝ) • 1
  let R₀ : Matrix (Fin 1) (Fin 1) ℝ := (100 / 51 : ℝ) • 1
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 20, 1 / 400]
  let Z₀ : Matrix (Fin 1) (Fin 2) ℝ := K₀ * P₀
  let Acl₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0.998 : ℝ), 0.1], ![0, 0]]
  have hinv_block : fromBlocks Q₀ S₀ S₀ᵀ R₀ * fromBlocks 𝒬₀ 𝒮₀ 𝒮₀ᵀ ℛ₀ = 1 := by
    rw [← fromBlocks_one]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q₀, S₀, R₀, 𝒬₀, 𝒮₀, ℛ₀, fromBlocks_multiply, Matrix.mul_apply]
  have hP_pos : P₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP_inv : P₀⁻¹ = Matrix.diagonal ![20, 400] := by
    refine inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₀]
  have hZ_Pinv : Z₀ * P₀⁻¹ = K₀ := by
    rw [show Z₀ = K₀ * P₀ from rfl, Matrix.mul_assoc, hP_inv]
    ext i j; fin_cases i; fin_cases j <;> norm_num [P₀, Matrix.mul_apply, Fin.sum_univ_two]
  have h𝒬_neg : (-𝒬₀).PosDef := by
    simpa [𝒬₀] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul (by norm_num)
  have hℛ_pos : ℛ₀.PosDef := (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul (by norm_num)
  have hAcl : A₀ + B₀ * K₀ = Acl₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₀, B₀, K₀, Acl₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hAPBZ : A₀ * P₀ + B₀ * Z₀ = Acl₀ * P₀ := by
    rw [show A₀ * P₀ + B₀ * Z₀ = (A₀ + B₀ * K₀) * P₀ by simp [Z₀, Matrix.add_mul, Matrix.mul_assoc],
      hAcl]
  have hdu_lmi : (dualControlLMI A₀ B₀ G₀ C₀ 𝒬₀ 𝒮₀ ℛ₀ P₀ Z₀).PosDef := by
    rw [dualControlLMI_def, hAPBZ]
    have hPs : P₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [P₀]
    rw [show fromRows (Acl₀ * P₀) (C₀ * P₀) =
        (fromCols ((Acl₀ * P₀)ᵀ) (P₀ * C₀ᵀ))ᵀ by
      rw [transpose_fromCols, transpose_transpose, transpose_mul, hPs.eq, transpose_transpose],
      posDef_fromBlocks₁₁_iff]
    refine ⟨hP_pos, ?_⟩
    let M₁₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal ![1 / 20 - 1 / 10000 - 0.998 ^ 2 / 20 - 1 / 40000, 1 / 400]
    let M₁₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0.05 - 0.998 / 20], ![0]]
    let M₂₂ : Matrix (Fin 1) (Fin 1) ℝ := (9 / 20 : ℝ) • 1
    have hS1 : fromBlocks (P₀ - G₀ * ℛ₀ * G₀ᵀ) (G₀ * 𝒮₀ᵀ) (𝒮₀ * G₀ᵀ) (-𝒬₀) -
        (fromCols ((Acl₀ * P₀)ᵀ) (P₀ * C₀ᵀ))ᵀ * P₀⁻¹ *
          fromCols ((Acl₀ * P₀)ᵀ) (P₀ * C₀ᵀ) =
        fromBlocks M₁₁ M₁₂ M₁₂ᵀ M₂₂ := by
      rw [hP_inv]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [P₀, G₀, 𝒮₀, ℛ₀, 𝒬₀, C₀, Acl₀, M₁₁, M₁₂, M₂₂, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two, Function.swap, Matrix.vecHead, Matrix.vecTail]
      all_goals norm_num
    rw [hS1, posDef_fromBlocks₂₂_iff]
    refine ⟨PosDef.one.smul (by norm_num), ?_⟩
    have hM₂₂_inv : M₂₂⁻¹ = (20 / 9 : ℝ) • 1 := by
      refine inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num [M₂₂]
    rw [hM₂₂_inv, show M₁₁ - M₁₂ * ((20 / 9 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * M₁₂ᵀ =
        Matrix.diagonal ![1 / 20 - 1 / 10000 - 0.998 ^ 2 / 20 - 1 / 40000 -
          (20 / 9 : ℝ) * (0.05 - 0.998 / 20) ^ 2, 1 / 400] by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₁₁, M₁₂, Function.swap, Matrix.vecHead, Matrix.vecTail]; norm_num]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hDet_cl : ∀ _ : Fin 2, Matrix.IsDetectable (A₀ + B₀ * K₀) C₀ := fun _ ↦ by
    refine Matrix.isDetectable_iff.mpr ⟨0, ?_⟩
    rw [Matrix.zero_mul, sub_zero, hAcl]
    have hpow : ∀ k : ℕ, Acl₀ ^ (k + 1) =
        Matrix.of ![![(0.998 : ℝ) ^ (k + 1), (0.998 : ℝ) ^ k * 0.1], ![0, 0]] := fun k ↦ by
      induction k with
      | zero => simp [Acl₀]
      | succ k ih =>
        rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [Acl₀, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim_pow : Tendsto (fun k : ℕ ↦ (0.998 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim1 : Tendsto (fun k : ℕ ↦ (0.998 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      hlim_pow.comp (tendsto_add_atTop_nat 1)
    fin_cases i <;> fin_cases j
    · simpa [hpow] using hlim1
    · simpa [hpow] using hlim_pow.mul_const (0.1 : ℝ)
    · simp [hpow]
    · simp [hpow]
  obtain ⟨_, hQ_pd, hR_pd, hPD, hDiss, _⟩ := dualControlLMI_soundness h𝒬_neg hℛ_pos hP_pos
    hdu_lmi.posSemidef
  have hM_inv : (fromBlocks 𝒬₀ 𝒮₀ 𝒮₀ᵀ ℛ₀)⁻¹ = fromBlocks Q₀ S₀ S₀ᵀ R₀ :=
    inv_eq_left_inv hinv_block
  rw [hZ_Pinv] at hPD hDiss
  rw [hM_inv] at hQ_pd hR_pd hPD hDiss
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₂] at hQ_pd hR_pd hPD hDiss
  obtain ⟨_, _, P, hP_pd, hkyp⟩ := hPD
  have hPs : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP_pd.isHermitian
  have hQs : Q₀.IsSymm := by simpa using (Matrix.isHermitian_iff_isSymm.mp hQ_pd.isHermitian).neg
  have hRs : R₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_pd.isHermitian
  have hquad_le := (quadratic_qsr_iff_posSemidef_neg_linearQSRKYP (A₀ + B₀ * K₀) G₀ C₀ S₀
    hPs hQs hRs).mpr hkyp
  have hSys : ∀ i : Fin 2, IsAdmissibleDTSys (f i) (h i) := fun _ ↦ isAdmissibleDTSys_linear _ _ _
  let V_store : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ x ⬝ᵥ (P *ᵥ x)
  have hV_pd : ∀ i, IsPosDefFun Set.univ (V_store i) := fun _ ↦ posDef_isPosDefFun_quad hP_pd
  have hV_cont : ∀ i, Continuous (V_store i) := fun _ ↦ by dsimp only [V_store]; fun_prop
  have hV_rad : ∀ i, IsRadiallyUnbounded (V_store i) := fun _ ↦
    isRadiallyUnbounded_quad_posDef hP_pd
  have hLMI_net : (-((fromRows (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) H)ᵀ *
      fromBlocks (blockDiagProd (fun _ : Fin 2 ↦ Q₀)) (blockDiagProd (fun _ : Fin 2 ↦ S₀))
        (blockDiagProd (fun _ : Fin 2 ↦ S₀))ᵀ (blockDiagProd (fun _ : Fin 2 ↦ R₀)) *
      fromRows (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) H)).PosDef := by
    have hdual_net := (cor2_branch1 hAdj_nn hAdj_sym hAdj_conn (fun _ ↦ 𝒬₀) (fun _ ↦ 𝒮₀)
      (fun _ ↦ ℛ₀) 1 (fun _ ↦ by simp [𝒮₀])
      (fun i ↦ by
        rw [hAdj_d i, show 𝒬₀ + (2 * (1 / 2 : ℝ))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          (1 / 2 : ℝ) • 1 by ext a b; simp [𝒬₀]; ring]
        exact PosDef.one.smul (by norm_num))
      (fun _ ↦ h𝒬_neg)
      (fun i ↦ by
        rw [hAdj_d i, show ℛ₀ - (2 * (1 / 2 : ℝ) * max (1 - 1) 0) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ) = ℛ₀ by simp]
        exact hℛ_pos)).1
    have hprimal := (prop2_dual_network_lmi_blockDiagProd_iff (Q := fun _ ↦ Q₀)
      (𝒬 := fun _ ↦ 𝒬₀) (S := fun _ ↦ S₀) (𝒮 := fun _ ↦ 𝒮₀) (R := fun _ ↦ R₀)
      (ℛ := fun _ ↦ ℛ₀) H (fun _ ↦ hinv_block)).mpr
        ⟨hdual_net, fun _ ↦ ⟨h𝒬_neg, hℛ_pos⟩⟩
    exact hprimal.1
  have hGAS : Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (coupledNetworkDynamics f h H) Set.univ 0 :=
    cor1_network_globally_asymptotically_stable f h H (fun _ ↦ Q₀) (fun _ ↦ S₀) (fun _ ↦ R₀)
      V_store hSys hV_pd hV_cont hV_rad (fun _ xi ui ↦ hquad_le xi ui) hLMI_net
      fun i ↦ isZeroStateDetectable_linear_of_isDetectable G₀ (hDet_cl i)
  let e : (Fin 2 → Fin 2 → ℝ) ≃ₜ (Fin 2 × Fin 2 → ℝ) :=
    { toFun := Function.uncurry, invFun := Function.curry,
      left_inv := Function.curry_uncurry, right_inv := Function.uncurry_curry,
      continuous_toFun := continuous_pi fun ⟨_, _⟩ ↦ (continuous_apply _).comp (continuous_apply _),
      continuous_invFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _ }
  have hconj : Function.Semiconj e (coupledNetworkDynamics f h H)
      (fun z ↦ coupledLinearMatrix (fun _ ↦ A₀ + B₀ * K₀) (fun _ ↦ G₀) (fun _ ↦ C₀) H *ᵥ z) :=
    fun x ↦ coupledNetworkDynamics_linear_eq (fun _ ↦ A₀ + B₀ * K₀) (fun _ ↦ G₀) (fun _ ↦ C₀) H x
  have hGAS_mat : Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (fun z ↦ coupledLinearMatrix (fun _ ↦ A₀ + B₀ * K₀) (fun _ ↦ G₀) (fun _ ↦ C₀) H *ᵥ z)
      Set.univ 0 := by
    have he0 : e 0 = 0 := by ext ⟨i, a⟩; rfl
    rw [← he0, ← Set.image_univ_of_surjective e.surjective]
    exact (Dynamics.isDiscreteGloballyAsymptoticallyStableIn_homeomorph_iff e hconj).mpr hGAS
  exact ⟨hGAS, (isDiscreteGloballyAsymptoticallyStableIn_univ_and_isSchurStable_of_locallyAS_mulVec
    _ ⟨hGAS_mat.1, Set.univ, Filter.univ_mem, fun x hx _ ↦ hGAS_mat.2 x hx⟩).2⟩

/-- **Separation between general `(Q, S, R)`-dissipativity and PD quadratic storage / dual LMI
feasibility under `Q ≺ 0` and `R ≻ 0` (Lemma 3)**: the `1 × 1` system
`A = 2, B = 0, G = 0, C = 0` with `Q = -1 ≺ 0`, `S = 0`, `R = 1 ≻ 0` is globally
`(Q, S, R)`-dissipative (with `V ≡ 0`) for every gain `K`, yet admits no positive definite
quadratic storage for any `K` and makes `dualControlLMI` infeasible for every `P ≻ 0` and `Z`. -/
theorem isQSRDissipative_posDef_R_not_hasPDQuadraticQSRStorage_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := -1
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M := (fromBlocks Q S Sᵀ R)⁻¹
    (-Q).PosDef ∧ R.PosDef ∧
      (∀ K : Matrix (Fin 1) (Fin 1) ℝ,
        IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
          ¬ HasPDQuadraticQSRStorage (A + B * K) G C Q S R) ∧
      ¬ ∃ (P Z : Matrix (Fin 1) (Fin 1) ℝ), P.PosDef ∧
        (dualControlLMI A B G C M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ P Z).PosSemidef := by
  intro A B G C Q S R M
  have hQ : (-Q).PosDef := by simpa [Q] using (PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have hR : R.PosDef := PosDef.one
  have hnot : ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      IsQSRDissipative (closedLoopDynamics A B K G) (closedLoopOutput C) Q S R ∧
        ¬ HasPDQuadraticQSRStorage (A + B * K) G C Q S R := by
    intro K
    refine ⟨⟨by simp [Q, IsSymm], by simp [R, IsSymm], fun _ ↦ 0,
        ⟨mem_univ 0, rfl, fun _ _ ↦ le_rfl⟩, fun x _ u ↦ ?_⟩, fun hPD ↦ ?_⟩
    · simp only [closedLoopOutput_apply, C, zero_mulVec, qsrSupply_zero_left, R, one_mulVec,
        sub_self]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    · obtain ⟨_, _, P, hP, hkyp⟩ := hPD
      have h11 : (-(A + B * K)ᵀ * P * (A + B * K) + P).PosSemidef := by
        have := hkyp.submatrix (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1)
        rw [linearQSRKYP_def] at this
        convert this using 1
        ext i j; simp [B, C]; ring
      have h11' : (-(3 : ℝ) • P).PosSemidef := by
        convert h11 using 1
        ext i j; fin_cases i; fin_cases j
        simp [A, B]; ring
      have hP00 : 0 < P 0 0 := hP.diag_pos (i := 0)
      have hneg : 0 ≤ (-(3 : ℝ) • P) 0 0 := h11'.diag_nonneg (i := 0)
      simp only [Matrix.smul_apply, smul_eq_mul] at hneg
      linarith
  refine ⟨hQ, hR, hnot, ?_⟩
  rintro ⟨P, Z, hP, hlmi⟩
  have hQs : Q.IsSymm := by simp [Q, IsSymm]
  have hRs : R.IsSymm := isSymm_one
  have hMu : IsUnit (fromBlocks Q S Sᵀ R) := isUnit_fromBlocks_of_neg_posDef_of_posDef hQ hR
  obtain ⟨h𝒬, hℛ⟩ := (neg_posDef_and_posDef_inv_iff hQs hRs hMu).mp ⟨hQ, hR⟩
  obtain ⟨⟨K, hK⟩, _⟩ :=
    (exists_hasPDQuadraticQSRStorage_and_posDef_iff_dualControlLMI A B G C Q S R).mpr
      ⟨hQs, hRs, h𝒬, hℛ, P, Z, hP, hlmi⟩
  exact (hnot K).2 hK

end MicrogridAndWitnesses

end Papers.arxiv_2311_08088
