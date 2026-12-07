module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Qinshuang Wei, Zhenyu Gao, John-Paul Clarke, and Ufuk Topcu,
   "Risk-aware Urban Air Mobility Network Design with Overflow Redundancy",
   arXiv:2306.05581 (v2), https://arxiv.org/abs/2306.05581.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, statements, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2306_05581.VertiportPlanning

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed-Integer Linear Program Reformulation for Optimal Backup Vertiport Planning

Formalization of the Big-$M$ linearization matrices `\Lambda_1, \Lambda_2, \Lambda_3`, the
Mixed-Integer Linear Program (MILP) reformulation, uniform Big-$M$ existence, and exact
MILP-to-bi-level equivalence and attainment theorems from Section 4.2 of
Wei, Gao, Clarke, and Topcu (`arXiv:2306.05581v2`).

## Main declarations

- **Auxiliary linearization matrices**:
  `Papers.arxiv_2306_05581.lambda1Mat`, `Papers.arxiv_2306_05581.lambda2Mat`,
  `Papers.arxiv_2306_05581.lambda3Mat`, `Papers.arxiv_2306_05581.lambda1Mat_nonneg`,
  `Papers.arxiv_2306_05581.lambda2Mat_nonneg`, `Papers.arxiv_2306_05581.lambda3Mat_nonneg`.
- **Linearized dual objectives**:
  `Papers.arxiv_2306_05581.milpLinkDualObj`, `Papers.arxiv_2306_05581.milpNodeDualObj`,
  `Papers.arxiv_2306_05581.milpLinkDualObj_eq_flowLPDualObj`,
  `Papers.arxiv_2306_05581.milpNodeDualObj_eq_flowLPDualObj`.
- **MILP problem and exact equivalence**:
  `Papers.arxiv_2306_05581.MILPLinkSol`, `Papers.arxiv_2306_05581.MILPNodeSol`,
  `Papers.arxiv_2306_05581.MILPSol`, `Papers.arxiv_2306_05581.MILPSol.toBilinearSol`,
  `Papers.arxiv_2306_05581.IsMILPFeasible`, `Papers.arxiv_2306_05581.milpObj`,
  `Papers.arxiv_2306_05581.IsMILPOptimal`,
  `Papers.arxiv_2306_05581.toBilinearSol_isBilinearFeasible`,
  `Papers.arxiv_2306_05581.UniformBigMBound`,
  `Papers.arxiv_2306_05581.exists_uniform_bigM_bound`,
  `Papers.arxiv_2306_05581.exists_milpSol_of_isBilevelFeasible`,
  `Papers.arxiv_2306_05581.isMILPOptimal_iff_isBilevelOptimal`,
  `Papers.arxiv_2306_05581.isBilevelOptimal_iff_exists_isMILPOptimal`,
  `Papers.arxiv_2306_05581.exists_isMILPOptimal`.

## Source correspondence

Corresponds to `main_TRB.tex` (Section 4.2):

- `\label{eq:lambda_e}` and `\label{eq:lambda_v}`:
  `lambda1Mat`, `lambda2Mat`, `lambda3Mat`, `lambda1Mat_nonneg`, `lambda2Mat_nonneg`,
  `lambda3Mat_nonneg`.
- `\label{eq:zero_gap_e}` and `\label{eq:zero_gap_v}`:
  `milpLinkDualObj`, `milpNodeDualObj`, `milpLinkDualObj_eq_flowLPDualObj`,
  `milpNodeDualObj_eq_flowLPDualObj`.
- `\label{eq:obj_milp}`:
  `MILPLinkSol`, `MILPNodeSol`, `MILPSol`, `IsMILPFeasible`, `milpObj`, `IsMILPOptimal`,
  `exists_uniform_bigM_bound`, `isMILPOptimal_iff_isBilevelOptimal`, `exists_isMILPOptimal`.
  Note that `\eqref{eq:obj_milp}` line 1391 writes `\forall v \in \mathcal{E}` for the node
  disruption constraint `\forall v \in \mathcal{V}`, and `\eqref{eq:obj_milp}` writes
  `\mathbf{1}_{N_S}^T (Z \odot F) \mathbf{1}_{K_Z}` where dimension compatibility with
  `Z \odot F \in \mathbb{R}^{N_{\mathcal{V}^b} \times K_Z}` requires
  `\mathbf{1}_{N_{\mathcal{V}^b}}^T (Z \odot F) \mathbf{1}_{K_Z}` (`designConstructionCost`).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped Matrix

namespace Papers.arxiv_2306_05581

/-! ### MILP linearization and exact equivalence -/

section MILPReformulation

/-- Auxiliary matrix `\Lambda_1(e_a, k) = C^{b,all} \odot (E^{b,2}_+ \cdot \vec{h}'_{12}
\mathbf{1}_{K_Z}^T)` for linearizing the backup-link capacity term. -/
def lambda1Mat {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (e_a : Fin N_E)
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S) :
    Matrix (Fin N_Vb) (Fin K_Z) ℝ :=
  C_all ⊙ colBroadcast
    (entryAbs (linkDisruptedBackupBot N.graph B e_a) *ᵥ
      fun l : Fin N_Eb ↦ d.h1 (Fin.natAdd N_E l)) (Fin K_Z)

lemma lambda1Mat_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (e_a : Fin N_E)
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S) :
    lambda1Mat N B C_all e_a d =
      C_all ⊙ colBroadcast
        (entryAbs (linkDisruptedBackupBot N.graph B e_a) *ᵥ
          fun l : Fin N_Eb ↦ d.h1 (Fin.natAdd N_E l)) (Fin K_Z) := rfl

/-- Auxiliary matrix `\Lambda_2(e_a, k) = C^{b,all} \odot (\vec{h}'_{22} \mathbf{1}_{K_Z}^T)`
for linearizing the backup-node capacity term under link disruption. -/
def lambda2Mat {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S) :
    Matrix (Fin N_Vb) (Fin K_Z) ℝ :=
  C_all ⊙ colBroadcast (fun b : Fin N_Vb ↦ d.h2 (Fin.natAdd N_V b)) (Fin K_Z)

lemma lambda2Mat_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S) :
    lambda2Mat C_all d =
      C_all ⊙ colBroadcast (fun b : Fin N_Vb ↦ d.h2 (Fin.natAdd N_V b)) (Fin K_Z) := rfl

/-- Auxiliary matrix `\Lambda_3(v_a, k) = C^{b,all} \odot ((\Delta^{adj})^T
(\vec{e}_{N_{\mathcal{V}}}(v_a) \odot \vec{h}'_2) \mathbf{1}_{K_Z}^T)` for linearizing the
node-disruption backup capacity term. -/
def lambda3Mat {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (v_a : Fin N_V)
    (d : FlowLPDual N_V N_E N_S) :
    Matrix (Fin N_Vb) (Fin K_Z) ℝ :=
  C_all ⊙ colBroadcast
    ((adjBackupMatrix B)ᵀ *ᵥ (fun i : Fin N_V ↦ basisVec v_a i * d.h2 i)) (Fin K_Z)

lemma lambda3Mat_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (v_a : Fin N_V)
    (d : FlowLPDual N_V N_E N_S) :
    lambda3Mat B C_all v_a d =
      C_all ⊙ colBroadcast
        ((adjBackupMatrix B)ᵀ *ᵥ (fun i : Fin N_V ↦ basisVec v_a i * d.h2 i)) (Fin K_Z) := rfl

theorem lambda1Mat_nonneg {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hC : ∀ b m, 0 ≤ C_all b m)
    {e_a : Fin N_E} {d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S}
    (hd : IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B e_a) d)
    (b : Fin N_Vb) (m : Fin K_Z) :
    0 ≤ lambda1Mat N B C_all e_a d b m := by
  rw [lambda1Mat_def, Matrix.hadamard_apply, colBroadcast_apply, Matrix.mulVec, dotProduct]
  exact mul_nonneg (hC b m) (Finset.sum_nonneg fun l _ ↦
    mul_nonneg (entryAbs_nonneg _ b l) (hd.h1_nonneg (Fin.natAdd N_E l)))

theorem lambda2Mat_nonneg {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {E : Matrix (Fin (N_V + N_Vb)) (Fin (N_E + N_Eb)) ℝ}
    {C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hC : ∀ b m, 0 ≤ C_all b m)
    {d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S}
    (hd : IsFlowLPDualFeasible E d) (b : Fin N_Vb) (m : Fin K_Z) :
    0 ≤ lambda2Mat C_all d b m := by
  rw [lambda2Mat_def, Matrix.hadamard_apply, colBroadcast_apply]
  exact mul_nonneg (hC b m) (hd.h2_nonneg (Fin.natAdd N_V b))

theorem lambda3Mat_nonneg {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {E : Matrix (Fin N_V) (Fin N_E) ℝ}
    {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hC : ∀ b m, 0 ≤ C_all b m)
    (v_a : Fin N_V) {d : FlowLPDual N_V N_E N_S}
    (hd : IsFlowLPDualFeasible E d) (b : Fin N_Vb) (m : Fin K_Z) :
    0 ≤ lambda3Mat B C_all v_a d b m := by
  rw [lambda3Mat_def, Matrix.hadamard_apply, colBroadcast_apply, Matrix.mulVec, dotProduct]
  refine mul_nonneg (hC b m) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [Matrix.transpose_apply, basisVec_apply]
  refine mul_nonneg (adjBackupMatrix_nonneg B i b) (mul_nonneg ?_ (hd.h2_nonneg i))
  split_ifs <;> norm_num

/-- Linearized dual objective expression for link disruption. -/
def milpLinkDualObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (e_a : Fin N_E) (k : Fin (N.kE e_a))
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S)
    (lambda1' lambda2' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ) : ℝ :=
  dotProduct (fun j₀ : Fin N_E ↦ d.h1 (Fin.castAdd N_Eb j₀))
      (N.disturbedCapE (.link e_a k)) +
    UnitCommitment.grandSum lambda1' +
    dotProduct (fun i₀ : Fin N_V ↦ d.h2 (Fin.castAdd N_Vb i₀)) N.capV +
    UnitCommitment.grandSum lambda2' +
    (d.u3ᵀ * (M • extDestIndicator N N_Vb)).trace -
    (d.u4ᵀ * (M • extOrigIndicator N N_Vb)).trace

lemma milpLinkDualObj_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (e_a : Fin N_E) (k : Fin (N.kE e_a))
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S)
    (lambda1' lambda2' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ) :
    milpLinkDualObj N e_a k d lambda1' lambda2' M =
      dotProduct (fun j₀ : Fin N_E ↦ d.h1 (Fin.castAdd N_Eb j₀))
          (N.disturbedCapE (.link e_a k)) +
        UnitCommitment.grandSum lambda1' +
        dotProduct (fun i₀ : Fin N_V ↦ d.h2 (Fin.castAdd N_Vb i₀)) N.capV +
        UnitCommitment.grandSum lambda2' +
        (d.u3ᵀ * (M • extDestIndicator N N_Vb)).trace -
        (d.u4ᵀ * (M • extOrigIndicator N N_Vb)).trace := rfl

/-- Linearized dual objective expression for node disruption. -/
def milpNodeDualObj {N_V N_E N_S N_Vb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (v_a : Fin N_V) (k : Fin (N.kV v_a))
    (d : FlowLPDual N_V N_E N_S)
    (lambda3' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ) : ℝ :=
  dotProduct d.h1 N.capE +
    dotProduct d.h2 (N.disturbedCapV (.node v_a k)) +
    UnitCommitment.grandSum lambda3' +
    (d.u3ᵀ * (M • destIndicator N.demands)).trace -
    (d.u4ᵀ * (M • origIndicator N.demands)).trace

lemma milpNodeDualObj_def {N_V N_E N_S N_Vb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (v_a : Fin N_V) (k : Fin (N.kV v_a))
    (d : FlowLPDual N_V N_E N_S)
    (lambda3' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ) :
    milpNodeDualObj N v_a k d lambda3' M =
      dotProduct d.h1 N.capE +
        dotProduct d.h2 (N.disturbedCapV (.node v_a k)) +
        UnitCommitment.grandSum lambda3' +
        (d.u3ᵀ * (M • destIndicator N.demands)).trace -
        (d.u4ᵀ * (M • origIndicator N.demands)).trace := rfl

/-- Exact equality between `milpLinkDualObj` and `flowLPDualObj` whenever `\Lambda'_1 = \Lambda_1
\odot Z` and `\Lambda'_2 = \Lambda_2 \odot Z`. -/
theorem milpLinkDualObj_eq_flowLPDualObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (e_a : Fin N_E) (k : Fin (N.kE e_a))
    (d : FlowLPDual (N_V + N_Vb) (N_E + N_Eb) N_S)
    (lambda1' lambda2' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ)
    (h1' : lambda1' = lambda1Mat N B C_all e_a d ⊙ Z)
    (h2' : lambda2' = lambda2Mat C_all d ⊙ Z) :
    milpLinkDualObj N e_a k d lambda1' lambda2' M =
      flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
        (extCapEOfLink N B (selectedBackupCapV C_all Z) e_a k)
        (extCapVOfLink N (selectedBackupCapV C_all Z)) M d := by
  have hg1 : UnitCommitment.grandSum lambda1' =
      dotProduct (fun l : Fin N_Eb ↦ d.h1 (Fin.natAdd N_E l))
        (backupCapEForLink N.graph B (selectedBackupCapV C_all Z) e_a) :=
    bilinear_backupLink_eq (entryAbs (linkDisruptedBackupBot N.graph B e_a))
      (fun l ↦ d.h1 (Fin.natAdd N_E l)) C_all Z (lambda1Mat N B C_all e_a d) lambda1' rfl h1'
  have hg2 : UnitCommitment.grandSum lambda2' =
      dotProduct (fun b : Fin N_Vb ↦ d.h2 (Fin.natAdd N_V b)) (selectedBackupCapV C_all Z) :=
    bilinear_backupNode_eq (fun b ↦ d.h2 (Fin.natAdd N_V b)) C_all Z (lambda2Mat C_all d)
      lambda2' rfl h2'
  have hdot1 : dotProduct d.h1 (extCapEOfLink N B (selectedBackupCapV C_all Z) e_a k) =
      dotProduct (fun j₀ ↦ d.h1 (Fin.castAdd N_Eb j₀)) (N.disturbedCapE (.link e_a k)) +
        dotProduct (fun l ↦ d.h1 (Fin.natAdd N_E l))
          (backupCapEForLink N.graph B (selectedBackupCapV C_all Z) e_a) := by
    simp only [dotProduct, Fin.sum_univ_add, extCapEOfLink_castAdd, extCapEOfLink_natAdd]
  have hdot2 : dotProduct d.h2 (extCapVOfLink N (selectedBackupCapV C_all Z)) =
      dotProduct (fun i₀ ↦ d.h2 (Fin.castAdd N_Vb i₀)) N.capV +
        dotProduct (fun b ↦ d.h2 (Fin.natAdd N_V b)) (selectedBackupCapV C_all Z) := by
    simp only [dotProduct, Fin.sum_univ_add, extCapVOfLink_castAdd, extCapVOfLink_natAdd]
  rw [milpLinkDualObj_def, flowLPDualObj_def, hg1, hg2, hdot1, hdot2]
  ring

/-- Exact equality between `milpNodeDualObj` and `flowLPDualObj` whenever `\Lambda'_3 = \Lambda_3
\odot Z`. -/
theorem milpNodeDualObj_eq_flowLPDualObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ)
    (v_a : Fin N_V) (k : Fin (N.kV v_a))
    (d : FlowLPDual N_V N_E N_S)
    (lambda3' : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M : ℝ)
    (h3' : lambda3' = lambda3Mat B C_all v_a d ⊙ Z) :
    milpNodeDualObj N v_a k d lambda3' M =
      flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
        N.capE (extCapVOfNode N B (selectedBackupCapV C_all Z) v_a k) M d := by
  have hg3 : UnitCommitment.grandSum lambda3' =
      dotProduct d.h2 (nodeDisruptedAddCapV B (selectedBackupCapV C_all Z) v_a) := by
    simpa [nodeDisruptedAddCapV_def, basisVec_def, selectedBackupCapV_def] using
      bilinear_adjNode_eq (adjBackupMatrix B) v_a d.h2 C_all Z
        (lambda3Mat B C_all v_a d) lambda3' rfl h3'
  have hdot2 : dotProduct d.h2 (extCapVOfNode N B (selectedBackupCapV C_all Z) v_a k) =
      dotProduct d.h2 (N.disturbedCapV (.node v_a k)) +
        dotProduct d.h2 (nodeDisruptedAddCapV B (selectedBackupCapV C_all Z) v_a) := by
    rw [extCapVOfNode_def, dotProduct_add]
  rw [milpNodeDualObj_def, flowLPDualObj_def, hg3, hdot2]
  ring

/-- Scenario MILP solution bundle `\eta(e, k)` for link disruption. -/
@[ext]
structure MILPLinkSol (N_V N_E N_S N_Vb N_Eb K_Z : ℕ) extends
    ExtLinkSol N_V N_E N_S N_Vb N_Eb where
  /-- Big-$M$ linearization variable `\Lambda'_1(e, k)`. -/
  lambda1' : Matrix (Fin N_Vb) (Fin K_Z) ℝ
  /-- Big-$M$ linearization variable `\Lambda'_2(e, k)`. -/
  lambda2' : Matrix (Fin N_Vb) (Fin K_Z) ℝ

/-- Scenario MILP solution bundle `\eta(v, k)` for node disruption. -/
@[ext]
structure MILPNodeSol (N_V N_E N_S N_Vb K_Z : ℕ) extends
    ExtNodeSol N_V N_E N_S where
  /-- Big-$M$ linearization variable `\Lambda'_3(v, k)`. -/
  lambda3' : Matrix (Fin N_Vb) (Fin K_Z) ℝ

/-- Full decision bundle `(Z, \mathcal{H})` for the MILP. -/
@[ext]
structure MILPSol {N_V N_E : ℕ} (kE : Fin N_E → ℕ) (kV : Fin N_V → ℕ)
    (N_S N_Vb N_Eb K_Z : ℕ) where
  /-- Capacity-selecting binary decision matrix `Z`. -/
  design : Matrix (Fin N_Vb) (Fin K_Z) ℝ
  /-- Link-disruption MILP scenario tuples `\eta(e_i, k)`. -/
  linkSol : ∀ i : Fin N_E, Fin (kE i) → MILPLinkSol N_V N_E N_S N_Vb N_Eb K_Z
  /-- Node-disruption MILP scenario tuples `\eta(v_j, k)`. -/
  nodeSol : ∀ j : Fin N_V, Fin (kV j) → MILPNodeSol N_V N_E N_S N_Vb K_Z

/-- Project a MILP solution `(Z, \mathcal{H})` to its underlying bilinear solution
`(Z, \mathcal{U})`. -/
def MILPSol.toBilinearSol {N_V N_E : ℕ} {kE : Fin N_E → ℕ} {kV : Fin N_V → ℕ}
    {N_S N_Vb N_Eb K_Z : ℕ}
    (msol : MILPSol kE kV N_S N_Vb N_Eb K_Z) :
    BilinearSol kE kV N_S N_Vb N_Eb K_Z where
  design := msol.design
  linkSol := fun i k ↦ (msol.linkSol i k).toExtLinkSol
  nodeSol := fun j k ↦ (msol.nodeSol j k).toExtNodeSol

/-- Feasibility predicate for the Mixed-Integer Linear Program. -/
def IsMILPFeasible {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) : Prop :=
  let cVb := selectedBackupCapV C_all msol.design
  IsValidDesignMatrix msol.design ∧
    IsBudgetFeasible msol.design F budget ∧
    (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
      let u := msol.linkSol i k
      IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
        IsBigMLinearized msol.design (lambda1Mat N B C_all i u.dual) u.lambda1' M_Λ ∧
        IsBigMLinearized msol.design (lambda2Mat C_all u.dual) u.lambda2' M_Λ ∧
        flowLPObj u.fulfilled = milpLinkDualObj N i k u.dual u.lambda1' u.lambda2' M) ∧
    (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
      let u := msol.nodeSol j k
      IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
        IsBigMLinearized msol.design (lambda3Mat B C_all j u.dual) u.lambda3' M_Λ ∧
        flowLPObj u.fulfilled = milpNodeDualObj N j k u.dual u.lambda3' M)

lemma isMILPFeasible_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsMILPFeasible N B C_all F budget M M_Λ msol =
      (let cVb := selectedBackupCapV C_all msol.design
      IsValidDesignMatrix msol.design ∧
        IsBudgetFeasible msol.design F budget ∧
        (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
          let u := msol.linkSol i k
          IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
            IsBigMLinearized msol.design (lambda1Mat N B C_all i u.dual) u.lambda1' M_Λ ∧
            IsBigMLinearized msol.design (lambda2Mat C_all u.dual) u.lambda2' M_Λ ∧
            flowLPObj u.fulfilled = milpLinkDualObj N i k u.dual u.lambda1' u.lambda2' M) ∧
        (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
          let u := msol.nodeSol j k
          IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
            IsBigMLinearized msol.design (lambda3Mat B C_all j u.dual) u.lambda3' M_Λ ∧
            flowLPObj u.fulfilled = milpNodeDualObj N j k u.dual u.lambda3' M)) := rfl

lemma isMILPFeasible_iff {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsMILPFeasible N B C_all F budget M M_Λ msol ↔
      let cVb := selectedBackupCapV C_all msol.design
      IsValidDesignMatrix msol.design ∧
        IsBudgetFeasible msol.design F budget ∧
        (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
          let u := msol.linkSol i k
          IsExtLinkLPFeasible N B cVb i k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
            IsBigMLinearized msol.design (lambda1Mat N B C_all i u.dual) u.lambda1' M_Λ ∧
            IsBigMLinearized msol.design (lambda2Mat C_all u.dual) u.lambda2' M_Λ ∧
            flowLPObj u.fulfilled = milpLinkDualObj N i k u.dual u.lambda1' u.lambda2' M) ∧
        (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
          let u := msol.nodeSol j k
          IsExtNodeLPFeasible N B cVb j k M u.flow u.fulfilled u.unfulfilled ∧
            IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
            IsBigMLinearized msol.design (lambda3Mat B C_all j u.dual) u.lambda3' M_Λ ∧
            flowLPObj u.fulfilled = milpNodeDualObj N j k u.dual u.lambda3' M) := Iff.rfl

/-- Objective function of the MILP. -/
noncomputable def milpObj {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S)
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) : ℝ :=
  bilinearObj N F w M msol.toBilinearSol

lemma milpObj_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S)
    (F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w M : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    milpObj N F w M msol = bilinearObj N F w M msol.toBilinearSol := rfl

/-- Optimality predicate for the MILP. -/
def IsMILPOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) : Prop :=
  IsMILPFeasible N B C_all F budget M M_Λ msol ∧
    ∀ msol', IsMILPFeasible N B C_all F budget M M_Λ msol' →
      milpObj N F w M msol' ≤ milpObj N F w M msol

lemma isMILPOptimal_def {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsMILPOptimal N B C_all F w budget M M_Λ msol =
      (IsMILPFeasible N B C_all F budget M M_Λ msol ∧
        ∀ msol', IsMILPFeasible N B C_all F budget M M_Λ msol' →
          milpObj N F w M msol' ≤ milpObj N F w M msol) := rfl

lemma isMILPOptimal_iff {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (w budget M M_Λ : ℝ)
    (msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z) :
    IsMILPOptimal N B C_all F w budget M M_Λ msol ↔
      IsMILPFeasible N B C_all F budget M M_Λ msol ∧
        ∀ msol', IsMILPFeasible N B C_all F budget M M_Λ msol' →
          milpObj N F w M msol' ≤ milpObj N F w M msol := Iff.rfl

/-- Unconditional soundness of the MILP relaxation for any `M_Λ : ℝ`: every MILP-feasible
solution projects to a bilinear-feasible solution with the exact same objective value. -/
theorem toBilinearSol_isBilinearFeasible {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} {budget M M_Λ : ℝ}
    {msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z}
    (h : IsMILPFeasible N B C_all F budget M M_Λ msol) :
    IsBilinearFeasible N B C_all F budget M msol.toBilinearSol := by
  rcases h with ⟨hZ, hbud, hL, hV⟩
  rw [isBilinearFeasible_iff]
  dsimp only [MILPSol.toBilinearSol]
  refine ⟨hZ, hbud, fun i k ↦ ?_, fun j k ↦ ?_⟩
  · obtain ⟨hp, hd, hbm1, hbm2, hgap⟩ := hL i k
    have h1' := (isBigMLinearized_implies_bounds_and_hadamard hZ.isBinary hbm1).2
    have h2' := (isBigMLinearized_implies_bounds_and_hadamard hZ.isBinary hbm2).2
    refine ⟨hp, hd, ?_⟩
    rw [hgap, milpLinkDualObj_eq_flowLPDualObj N B C_all msol.design i k _ _ _ M h1' h2']
  · obtain ⟨hp, hd, hbm3, hgap⟩ := hV j k
    have h3' := (isBigMLinearized_implies_bounds_and_hadamard hZ.isBinary hbm3).2
    refine ⟨hp, hd, ?_⟩
    rw [hgap, milpNodeDualObj_eq_flowLPDualObj N B C_all msol.design j k _ _ M h3']

private lemma entry_le_grandSum_of_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (i : Fin m) (j : Fin n) :
    A i j ≤ UnitCommitment.grandSum A := by
  rw [UnitCommitment.grandSum_def]
  have h1 : A i j ≤ ∑ j' : Fin n, A i j' :=
    Finset.single_le_sum (fun j' _ ↦ hA i j') (Finset.mem_univ j)
  have h2 : ∑ j' : Fin n, A i j' ≤ ∑ i' : Fin m, ∑ j' : Fin n, A i' j' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hA i' j') (Finset.mem_univ i)
  exact h1.trans h2

/-- Uniform Big-$M$ validity predicate: `0 < M_Λ` and every valid design matrix `Z` admits
primal–dual optimal scenario tuples whose auxiliary matrices `\Lambda_1, \Lambda_2, \Lambda_3`
are entrywise bounded by `M_Λ`. -/
def UniformBigMBound {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    (N : OriginalNetwork N_V N_E N_S) (B : BackupInfrastructure N_V N_Vb N_Eb)
    (C_all : Matrix (Fin N_Vb) (Fin K_Z) ℝ) (M M_Λ : ℝ) : Prop :=
  0 < M_Λ ∧ ∀ Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ, IsValidDesignMatrix Z →
    (∀ i : Fin N_E, ∀ k : Fin (N.kE i),
      ∃ u : MILPLinkSol N_V N_E N_S N_Vb N_Eb K_Z,
        IsExtLinkLPFeasible N B (selectedBackupCapV C_all Z) i k M
          u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
        IsBigMLinearized Z (lambda1Mat N B C_all i u.dual) u.lambda1' M_Λ ∧
        IsBigMLinearized Z (lambda2Mat C_all u.dual) u.lambda2' M_Λ ∧
        flowLPObj u.fulfilled = milpLinkDualObj N i k u.dual u.lambda1' u.lambda2' M) ∧
    (∀ j : Fin N_V, ∀ k : Fin (N.kV j),
      ∃ u : MILPNodeSol N_V N_E N_S N_Vb K_Z,
        IsExtNodeLPFeasible N B (selectedBackupCapV C_all Z) j k M
          u.flow u.fulfilled u.unfulfilled ∧
        IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
        IsBigMLinearized Z (lambda3Mat B C_all j u.dual) u.lambda3' M_Λ ∧
        flowLPObj u.fulfilled = milpNodeDualObj N j k u.dual u.lambda3' M)

/-- Existence of a uniform Big-$M$ constant `M_Λ > 0` valid simultaneously for all binary
design matrices `Z`. -/
theorem exists_uniform_bigM_bound {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ M_Λ : ℝ, UniformBigMBound N B C_all M M_Λ := by
  classical
  have hex_Z : ∀ Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ, IsValidDesignMatrix Z →
      ∃ bsol : BilinearSol N.kE N.kV N_S N_Vb N_Eb K_Z,
        (∀ i k,
          let u := bsol.linkSol i k
          IsExtLinkLPFeasible N B (selectedBackupCapV C_all Z) i k M
            u.flow u.fulfilled u.unfulfilled ∧
          IsFlowLPDualFeasible (linkDisruptedIncidence N.graph B i) u.dual ∧
          flowLPObj u.fulfilled = flowLPDualObj (extDestIndicator N N_Vb) (extOrigIndicator N N_Vb)
            (extCapEOfLink N B (selectedBackupCapV C_all Z) i k)
            (extCapVOfLink N (selectedBackupCapV C_all Z)) M u.dual) ∧
        (∀ j k,
          let u := bsol.nodeSol j k
          IsExtNodeLPFeasible N B (selectedBackupCapV C_all Z) j k M
            u.flow u.fulfilled u.unfulfilled ∧
          IsFlowLPDualFeasible (incidenceMatrix N.graph) u.dual ∧
          flowLPObj u.fulfilled = flowLPDualObj (destIndicator N.demands) (origIndicator N.demands)
            N.capE (extCapVOfNode N B (selectedBackupCapV C_all Z) j k) M u.dual) := by
    intro Z hZ
    have hcVb := selectedBackupCapV_nonneg_of_valid hOpt hZ
    choose X_L D1_L D2_L d_L hL using fun i k ↦ exists_extLinkOptimal_and_dual hN B hcVb i k hM
    choose X_V D1_V D2_V d_V hV using fun j k ↦ exists_extNodeOptimal_and_dual hN B hcVb j k hM
    exact ⟨⟨Z, fun i k ↦ ⟨X_L i k, D1_L i k, D2_L i k, d_L i k⟩,
      fun j k ↦ ⟨X_V j k, D1_V j k, D2_V j k, d_V j k⟩⟩,
      fun i k ↦ ⟨(hL i k).1.1, (hL i k).2.1, (hL i k).2.2⟩,
      fun j k ↦ ⟨(hV j k).1.1, (hV j k).2.1, (hV j k).2.2⟩⟩
  let perZBound : Matrix (Fin N_Vb) (Fin K_Z) ℝ → ℝ := fun Z ↦
    if hZ : IsValidDesignMatrix Z then
      let bsol := Classical.choose (hex_Z Z hZ)
      (∑ i : Fin N_E, ∑ k : Fin (N.kE i),
        (UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k).dual) +
         UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k).dual))) +
      (∑ j : Fin N_V, ∑ k : Fin (N.kV j),
        UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k).dual))
    else 0
  have hper_nn : ∀ Z, 0 ≤ perZBound Z := by
    intro Z
    dsimp only [perZBound]
    split_ifs with hZ
    · set bsol := Classical.choose (hex_Z Z hZ)
      obtain ⟨hL, hV⟩ := Classical.choose_spec (hex_Z Z hZ)
      refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_)
        (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
      · exact UnitCommitment.grandSum_nonneg
          (lambda1Mat_nonneg hOpt.cap_nonneg (hL i k).2.1)
      · exact UnitCommitment.grandSum_nonneg
          (lambda2Mat_nonneg hOpt.cap_nonneg (hL i k).2.1)
      · exact UnitCommitment.grandSum_nonneg
          (lambda3Mat_nonneg hOpt.cap_nonneg j (hV j k).2.1)
    · exact le_rfl
  let finZ := (finite_isValidDesignMatrix N_Vb K_Z).toFinset
  let M_Λ : ℝ := 1 + ∑ Z ∈ finZ, perZBound Z
  have hsum_nn : 0 ≤ ∑ Z ∈ finZ, perZBound Z := Finset.sum_nonneg fun Z _ ↦ hper_nn Z
  refine ⟨M_Λ, by linarith, fun Z hZ ↦ ?_⟩
  have hZ_mem : Z ∈ finZ := (finite_isValidDesignMatrix N_Vb K_Z).mem_toFinset.mpr hZ
  have hZ_le_M : perZBound Z ≤ M_Λ := by
    have hle : perZBound Z ≤ ∑ Z' ∈ finZ, perZBound Z' :=
      Finset.single_le_sum (fun Z' _ ↦ hper_nn Z') hZ_mem
    linarith
  set bsol := Classical.choose (hex_Z Z hZ)
  obtain ⟨hL, hV⟩ := Classical.choose_spec (hex_Z Z hZ)
  have hper_eq : perZBound Z =
      (∑ i : Fin N_E, ∑ k : Fin (N.kE i),
        (UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k).dual) +
         UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k).dual))) +
      (∑ j : Fin N_V, ∑ k : Fin (N.kV j),
        UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k).dual)) := by
    simp only [perZBound, hZ, ↓reduceDIte, bsol]
  have hL_sum_nn : 0 ≤ ∑ i : Fin N_E, ∑ k : Fin (N.kE i),
      (UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k).dual) +
       UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k).dual)) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ add_nonneg
      (UnitCommitment.grandSum_nonneg (lambda1Mat_nonneg hOpt.cap_nonneg (hL i k).2.1))
      (UnitCommitment.grandSum_nonneg (lambda2Mat_nonneg hOpt.cap_nonneg (hL i k).2.1))
  have hV_sum_nn : 0 ≤ ∑ j : Fin N_V, ∑ k : Fin (N.kV j),
      UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k).dual) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      UnitCommitment.grandSum_nonneg (lambda3Mat_nonneg hOpt.cap_nonneg j (hV j k).2.1)
  refine ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩
  · obtain ⟨hp, hd, hgap⟩ := hL i k
    have hg1_nn := UnitCommitment.grandSum_nonneg (lambda1Mat_nonneg hOpt.cap_nonneg hd)
    have hg2_nn := UnitCommitment.grandSum_nonneg (lambda2Mat_nonneg hOpt.cap_nonneg hd)
    have hinner : UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k).dual) +
        UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k).dual) ≤ perZBound Z := by
      rw [hper_eq]
      have hk : UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k).dual) +
          UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k).dual) ≤
          ∑ k' : Fin (N.kE i),
            (UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k').dual) +
             UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k').dual)) :=
        Finset.single_le_sum
          (f := fun k' : Fin (N.kE i) ↦
            UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k').dual) +
            UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k').dual))
          (fun k' _ ↦ add_nonneg
            (UnitCommitment.grandSum_nonneg (lambda1Mat_nonneg hOpt.cap_nonneg (hL i k').2.1))
            (UnitCommitment.grandSum_nonneg (lambda2Mat_nonneg hOpt.cap_nonneg (hL i k').2.1)))
          (Finset.mem_univ k)
      have hi : (∑ k' : Fin (N.kE i),
          (UnitCommitment.grandSum (lambda1Mat N B C_all i (bsol.linkSol i k').dual) +
           UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i k').dual))) ≤
          ∑ i' : Fin N_E, ∑ k' : Fin (N.kE i'),
            (UnitCommitment.grandSum (lambda1Mat N B C_all i' (bsol.linkSol i' k').dual) +
             UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i' k').dual)) :=
        Finset.single_le_sum
          (f := fun i' : Fin N_E ↦ ∑ k' : Fin (N.kE i'),
            (UnitCommitment.grandSum (lambda1Mat N B C_all i' (bsol.linkSol i' k').dual) +
             UnitCommitment.grandSum (lambda2Mat C_all (bsol.linkSol i' k').dual)))
          (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ add_nonneg
            (UnitCommitment.grandSum_nonneg (lambda1Mat_nonneg hOpt.cap_nonneg (hL i' k').2.1))
            (UnitCommitment.grandSum_nonneg (lambda2Mat_nonneg hOpt.cap_nonneg (hL i' k').2.1)))
          (Finset.mem_univ i)
      linarith
    have hb1 : ∀ b m, lambda1Mat N B C_all i (bsol.linkSol i k).dual b m ≤ M_Λ := fun b m ↦
      (entry_le_grandSum_of_nonneg (lambda1Mat_nonneg hOpt.cap_nonneg hd) b m).trans
        (by linarith)
    have hb2 : ∀ b m, lambda2Mat C_all (bsol.linkSol i k).dual b m ≤ M_Λ := fun b m ↦
      (entry_le_grandSum_of_nonneg (lambda2Mat_nonneg hOpt.cap_nonneg hd) b m).trans
        (by linarith)
    refine ⟨⟨bsol.linkSol i k, lambda1Mat N B C_all i (bsol.linkSol i k).dual ⊙ Z,
      lambda2Mat C_all (bsol.linkSol i k).dual ⊙ Z⟩, hp, hd, ?_, ?_, ?_⟩
    · exact (bigM_hadamard_iff hZ.isBinary (lambda1Mat_nonneg hOpt.cap_nonneg hd) hb1).mpr rfl
    · exact (bigM_hadamard_iff hZ.isBinary (lambda2Mat_nonneg hOpt.cap_nonneg hd) hb2).mpr rfl
    · rw [hgap, milpLinkDualObj_eq_flowLPDualObj N B C_all Z i k _ _ _ M rfl rfl]
  · obtain ⟨hp, hd, hgap⟩ := hV j k
    have hinner : UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k).dual) ≤
        perZBound Z := by
      rw [hper_eq]
      have hk : UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k).dual) ≤
          ∑ k' : Fin (N.kV j),
            UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k').dual) :=
        Finset.single_le_sum
          (f := fun k' : Fin (N.kV j) ↦
            UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k').dual))
          (fun k' _ ↦
            UnitCommitment.grandSum_nonneg (lambda3Mat_nonneg hOpt.cap_nonneg j (hV j k').2.1))
          (Finset.mem_univ k)
      have hj : (∑ k' : Fin (N.kV j),
          UnitCommitment.grandSum (lambda3Mat B C_all j (bsol.nodeSol j k').dual)) ≤
          ∑ j' : Fin N_V, ∑ k' : Fin (N.kV j'),
            UnitCommitment.grandSum (lambda3Mat B C_all j' (bsol.nodeSol j' k').dual) :=
        Finset.single_le_sum
          (f := fun j' : Fin N_V ↦ ∑ k' : Fin (N.kV j'),
            UnitCommitment.grandSum (lambda3Mat B C_all j' (bsol.nodeSol j' k').dual))
          (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦
            UnitCommitment.grandSum_nonneg (lambda3Mat_nonneg hOpt.cap_nonneg j' (hV j' k').2.1))
          (Finset.mem_univ j)
      linarith
    have hb3 : ∀ b m, lambda3Mat B C_all j (bsol.nodeSol j k).dual b m ≤ M_Λ := fun b m ↦
      (entry_le_grandSum_of_nonneg (lambda3Mat_nonneg hOpt.cap_nonneg j hd) b m).trans
        (by linarith)
    refine ⟨⟨bsol.nodeSol j k, lambda3Mat B C_all j (bsol.nodeSol j k).dual ⊙ Z⟩, hp, hd, ?_, ?_⟩
    · exact (bigM_hadamard_iff hZ.isBinary (lambda3Mat_nonneg hOpt.cap_nonneg j hd) hb3).mpr rfl
    · rw [hgap, milpNodeDualObj_eq_flowLPDualObj N B C_all Z j k _ _ M rfl]

/-- Lifting any bi-level feasible design `Z` to a MILP-feasible solution under a uniform Big-$M$
bound. -/
theorem exists_milpSol_of_isBilevelFeasible {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} {budget M M_Λ : ℝ}
    (hU : UniformBigMBound N B C_all M M_Λ)
    {Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hZ : IsBilevelFeasible F budget Z) :
    ∃ msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z,
      msol.design = Z ∧ IsMILPFeasible N B C_all F budget M M_Λ msol := by
  obtain ⟨hL, hV⟩ := hU.2 Z hZ.1
  choose uL huL using hL
  choose uV huV using hV
  refine ⟨⟨Z, uL, uV⟩, rfl, ?_⟩
  rw [isMILPFeasible_iff]
  exact ⟨hZ.1, hZ.2, huL, huV⟩

/-- Exact equivalence between MILP optimality and bi-level optimality under any uniform
Big-$M$ bound. -/
theorem isMILPOptimal_iff_isBilevelOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} {w budget M M_Λ : ℝ}
    (hU : UniformBigMBound N B C_all M M_Λ)
    {msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z}
    (hfeas : IsMILPFeasible N B C_all F budget M M_Λ msol) :
    IsMILPOptimal N B C_all F w budget M M_Λ msol ↔
      IsBilevelOptimal N B C_all F w budget M msol.design := by
  have hbfeas : IsBilinearFeasible N B C_all F budget M msol.toBilinearSol :=
    toBilinearSol_isBilinearFeasible hfeas
  have hobj : milpObj N F w M msol = bilevelObj N B C_all F w M msol.design :=
    bilinearObj_eq_bilevelObj hbfeas w
  constructor
  · intro ⟨_, hmax⟩
    refine ⟨⟨hfeas.1, hfeas.2.1⟩, fun Z' hZ' ↦ ?_⟩
    obtain ⟨msol', rfl, hfeas'⟩ := exists_milpSol_of_isBilevelFeasible hU hZ'
    have hobj' : milpObj N F w M msol' = bilevelObj N B C_all F w M msol'.design :=
      bilinearObj_eq_bilevelObj (toBilinearSol_isBilinearFeasible hfeas') w
    rw [← hobj', ← hobj]
    exact hmax msol' hfeas'
  · intro ⟨_, hmax⟩
    refine ⟨hfeas, fun msol' hfeas' ↦ ?_⟩
    have hobj' : milpObj N F w M msol' = bilevelObj N B C_all F w M msol'.design :=
      bilinearObj_eq_bilevelObj (toBilinearSol_isBilinearFeasible hfeas') w
    rw [hobj', hobj]
    exact hmax msol'.design ⟨hfeas'.1, hfeas'.2.1⟩

/-- A design matrix `Z` is optimal for the bi-level problem if and only if it extends to an
optimal MILP solution under any uniform Big-$M$ bound. -/
theorem isBilevelOptimal_iff_exists_isMILPOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} {B : BackupInfrastructure N_V N_Vb N_Eb}
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} {w budget M M_Λ : ℝ}
    (hU : UniformBigMBound N B C_all M M_Λ)
    (Z : Matrix (Fin N_Vb) (Fin K_Z) ℝ) :
    IsBilevelOptimal N B C_all F w budget M Z ↔
      ∃ msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z,
        msol.design = Z ∧ IsMILPOptimal N B C_all F w budget M M_Λ msol := by
  constructor
  · intro hopt
    obtain ⟨msol, hdes, hfeas⟩ := exists_milpSol_of_isBilevelFeasible hU hopt.1
    refine ⟨msol, hdes, (isMILPOptimal_iff_isBilevelOptimal hU hfeas).mpr ?_⟩
    rwa [hdes]
  · rintro ⟨msol, rfl, hopt⟩
    exact (isMILPOptimal_iff_isBilevelOptimal hU hopt.1).mp hopt

/-- Joint existence of a uniform Big-$M$ bound `M_Λ > 0` and an optimal MILP solution `msol^*`
simultaneously solving the MILP, bilinear, and bi-level backup vertiport planning problems. -/
theorem exists_isMILPOptimal {N_V N_E N_S N_Vb N_Eb K_Z : ℕ}
    {N : OriginalNetwork N_V N_E N_S} (hN : IsValidDisturbedNetwork N)
    (B : BackupInfrastructure N_V N_Vb N_Eb)
    {C_all F : Matrix (Fin N_Vb) (Fin K_Z) ℝ} (hOpt : IsValidVertiportOptions C_all F)
    (w : ℝ) {budget M : ℝ} (hbudget : 0 ≤ budget) (hM : 0 ≤ M) :
    ∃ M_Λ > 0, ∃ msol : MILPSol N.kE N.kV N_S N_Vb N_Eb K_Z,
      IsMILPOptimal N B C_all F w budget M M_Λ msol ∧
      IsBilinearOptimal N B C_all F w budget M msol.toBilinearSol ∧
      IsBilevelOptimal N B C_all F w budget M msol.design := by
  obtain ⟨M_Λ, hU⟩ := exists_uniform_bigM_bound hN B hOpt hM
  obtain ⟨Z, hZopt⟩ := exists_isBilevelOptimal N B hOpt w hbudget M
  obtain ⟨msol, rfl, hmilp⟩ := (isBilevelOptimal_iff_exists_isMILPOptimal hU Z).mp hZopt
  have hbfeas := toBilinearSol_isBilinearFeasible hmilp.1
  have hbilin := (isBilinearOptimal_iff_isBilevelOptimal hN B hOpt w budget hM hbfeas).mpr hZopt
  exact ⟨M_Λ, hU.1, msol, hmilp, hbilin, hZopt⟩

end MILPReformulation

end Papers.arxiv_2306_05581
