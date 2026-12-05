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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Conic.SProcedure
public import Papers.arxiv_2307_04966.NehariReduction
public import Papers.arxiv_2307_04966.QuadraticDuality
public import Papers.arxiv_2307_04966.QuadraticDualityExtensions

import Mathlib.Tactic.Abel

/-!
# Tractable SDP Formulation of DR-RO-MF (`sec::cvx`, `eq::finalpb`)

Formalizes the complete Schur-complement reformulation chain (`newpb` → `newpb2` → `eq::getX` →
`eq. (394)` → `case::1` → `eq::finalpb`) and Theorem IV.3 (*Tractable Formulation of DR-RO-MF*,
`main.tex:430–453`) of `arXiv:2307.04966v1`. In `eq::finalpb` (`main.tex:435`), the Nehari factor
$M_\gamma = (\gamma^{-1} I + \gamma^{-2} P^T P)^{1/2}$ requires $\gamma > 0$, so
`IsTractableSdpFeasible` imposes the natural domain guard `0 < γ` (which preserves the exact
infimum value even when $Z(K) = 0$ by letting $\gamma \to 0^+$).

## Main declarations

- `drRoMfDualNominalObj`, `drRoMfEpigraphObj`, `drRoMfEpigraphLmi4`, `drRoMfLmi5`,
  `tractableSdpLmi`, `IsTractableSdpFeasible`, `tractableSdpValue`,
  `drRoMfWorstCase_ge_neg_benchmark`
- `posDef_gamma_sub_transformedRegretMat_iff_regretMat`,
  `trace_inv_gamma_sub_transformedRegretMat_eq`, `drRoMfDualNominalObj_eq_transformed` (`newpb` ↔
  `newpb2`)
- `posSemidef_epigraph_iff_schur`, `isLeast_trace_epigraph` (`newpb2` ↔ `eq::getX`)
- `posSemidef_drRoMfLmi5_iff_epigraph` (`eq. (394)` ↔ `case::1`)
- `drRoMfValue_eq_tractableSdp`, `tractableSdp_controller_recovery_le` (Theorem IV.3,
  `eq::finalpb`)

## Source correspondence

- `main.tex:284–338` (`newpb`, `newpb2`, `eq::getX`): `drRoMfDualNominalObj`,
  `drRoMfDualNominalObj_eq_transformed`, `posSemidef_epigraph_iff_schur`,
  `isLeast_trace_epigraph`.
- `main.tex:391–428` (`eq. (394)`, `case::1`): `drRoMfEpigraphLmi4`, `drRoMfLmi5`,
  `posSemidef_drRoMfLmi5_iff_epigraph`.
- `main.tex:430–453` (Theorem IV.3, `eq::finalpb`): `tractableSdpLmi`, `IsTractableSdpFeasible`,
  `tractableSdpValue`, `tractableSdp_controller_recovery_le`, `drRoMfValue_eq_tractableSdp`.

## Formalization notes

Theorem IV.3 inherits the finite second-moment assumption `TauCeti.HasFiniteMoment 2 P₀`
from Theorem IV.1 `thm::SDQO` (`main.tex:236`), and the strict contraction LMI in `main.tex:447`
matches the repaired strict `< 1` bound in Lemma IV.2 `thm::ROMF`.
-/

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Unitary Trace Invariance and Epigraph Schur Complement (`newpb` ↔ `newpb2` ↔ `eq::getX`) -/

section EpigraphAndFiveBlockSchur

variable {N n m p : ℕ}

/-- Nominal-identity dual objective
$\gamma (r^2 - N(n+p)) + \gamma^2 \mathrm{Tr}((\gamma I - C)^{-1})$ (`newpb`, `newpb2`). -/
def drRoMfDualNominalObj (C : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) (r γ : ℝ) : ℝ :=
  γ * (r ^ 2 - (N * (n + p) : ℝ)) +
    γ ^ 2 * ((γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - C)⁻¹).trace

/-- Linearized epigraph SDP objective $\gamma (r^2 - N(n+p)) + \mathrm{Tr}(X)$ (`eq::getX`,
`eq::finalpb`). -/
def drRoMfEpigraphObj (N n p : ℕ) (r γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) : ℝ :=
  γ * (r ^ 2 - (N * (n + p) : ℝ)) + X.trace

/-- Index type for the $5 \times 5$ block LMI (`case::1`, `eq::finalpb`), realized cleanly as
`(JointIdx N n p ⊕ JointIdx N n p) ⊕ (Fin N × Fin m)`. -/
abbrev FiveBlockIdx (N n m p : ℕ) : Type :=
  (JointIdx N n p ⊕ JointIdx N n p) ⊕ (Fin N × Fin m)

/-- $4 \times 4$ epigraph block matrix (`eq. (398)`):
$\begin{bmatrix} X & \gamma I \\ \gamma I & \mathrm{diag}(\gamma I, \gamma I) -
\begin{bmatrix} 0 & PZ \\ Z^T P^T & Z^T Z \end{bmatrix} \end{bmatrix}$. -/
def drRoMfEpigraphLmi4 (P : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (Z : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    Matrix (JointIdx N n p ⊕ JointIdx N n p) (JointIdx N n p ⊕ JointIdx N n p) ℝ :=
  Matrix.fromBlocks X (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
    (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
    (Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
      (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - Zᵀ * Z))

theorem drRoMfEpigraphLmi4_def (P : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (Z : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    drRoMfEpigraphLmi4 P Z γ X =
      Matrix.fromBlocks X (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
        (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
        (Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
          (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - Zᵀ * Z)) := rfl

/-- $5 \times 5$ linearized Schur block matrix (`case::1`, `eq. (414)`):
$\begin{bmatrix} X & \gamma I & 0 \\ \gamma I & \begin{bmatrix} \gamma I & -PZ \\ -Z^T P^T &
\gamma I \end{bmatrix} & \begin{bmatrix} 0 \\ Z^T \end{bmatrix} \\ 0 & \begin{bmatrix} 0 & Z
\end{bmatrix} & I \end{bmatrix}$. -/
def drRoMfLmi5 (P : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (Z : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    Matrix (FiveBlockIdx N n m p) (FiveBlockIdx N n m p) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks X (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
      (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
      (Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
        (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ))))
    (Matrix.of fun idx k ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr j) => Zᵀ j k)
    (Matrix.of fun k idx ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr j) => Z k j)
    (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)

theorem drRoMfLmi5_def (P : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (Z : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    drRoMfLmi5 P Z γ X =
      Matrix.fromBlocks
        (Matrix.fromBlocks X (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
          (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
          (Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
            (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ))))
        (Matrix.of fun idx k ↦ match idx with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr j) => Zᵀ j k)
        (Matrix.of fun k idx ↦ match idx with
          | Sum.inl _ => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr j) => Z k j)
        (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) := rfl

/-- Substituted $5 \times 5$ LMI matrix in `eq::finalpb` (`main.tex:438–445`), where
$(*) = M_\gamma^{-1} Y + H_\gamma$. -/
def tractableSdpLmi (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    Matrix (FiveBlockIdx N n m p) (FiveBlockIdx N n m p) ℝ :=
  drRoMfLmi5 (nehariP F G L)
    ((nehariFactorM F G L hγ)⁻¹ * Y + nehariH F G L hγ) γ X

theorem tractableSdpLmi_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    tractableSdpLmi F G L hγ Y X =
      drRoMfLmi5 (nehariP F G L)
        ((nehariFactorM F G L hγ)⁻¹ * Y + nehariH F G L hγ) γ X := rfl

/-- Feasibility predicate of the tractable SDP formulation (`eq::finalpb`, `main.tex:435–450`). -/
def IsTractableSdpFeasible (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) : Prop :=
  ∃ hγ : 0 < γ,
    IsCausalController Y ∧
    X.PosSemidef ∧
    (tractableSdpLmi F G L hγ Y X).PosSemidef ∧
    (nehariContractionLmi F G L hγ Y).PosDef

theorem isTractableSdpFeasible_iff (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    IsTractableSdpFeasible F G L Y γ X ↔
      ∃ hγ : 0 < γ,
        IsCausalController Y ∧
        X.PosSemidef ∧
        (tractableSdpLmi F G L hγ Y X).PosSemidef ∧
        (nehariContractionLmi F G L hγ Y).PosDef := Iff.rfl

/-- Optimal value of the tractable SDP formulation (`eq::finalpb`). -/
def tractableSdpValue (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) (r : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ),
    IsTractableSdpFeasible F G L Y γ X ∧ val = drRoMfEpigraphObj N n p r γ X }

theorem drRoMfDualNominalObj_def (C : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) (r γ : ℝ) :
    drRoMfDualNominalObj C r γ =
      γ * (r ^ 2 - (N * (n + p) : ℝ)) +
        γ ^ 2 * ((γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - C)⁻¹).trace := rfl

theorem drRoMfEpigraphObj_def (N n p : ℕ) (r γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    drRoMfEpigraphObj N n p r γ X = γ * (r ^ 2 - (N * (n + p) : ℝ)) + X.trace := rfl

theorem tractableSdpValue_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) (r : ℝ) :
    tractableSdpValue F G L r =
      sInf { val : ℝ | ∃ (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
        (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ),
        IsTractableSdpFeasible F G L Y γ X ∧ val = drRoMfEpigraphObj N n p r γ X } := rfl

/-- When $M_0 = I_{N(n+p)}$, `drRoMfDualNominalObj C r γ` coincides with `sdqoDualObj C 1 r γ`. -/
theorem drRoMfDualNominalObj_eq_sdqoDualObj
    (C : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) (r γ : ℝ) :
    drRoMfDualNominalObj C r γ =
      sdqoDualObj C (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) r γ := by
  have hcard_nat : Fintype.card (JointIdx N n p) = N * n + N * p := by
    change Fintype.card ((Fin N × Fin n) ⊕ (Fin N × Fin p)) = N * n + N * p
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hcard : ((Fintype.card (JointIdx N n p) : ℕ) : ℝ) = (N * (n + p) : ℝ) := by
    rw [hcard_nat]
    push_cast
    ring
  rw [drRoMfDualNominalObj_def, sdqoDualObj_def, Matrix.one_mul, Matrix.trace_one, hcard]

/-- Unitary congruence preserves $\gamma I - \bar{\mathcal{C}}_K \succ 0 \iff
\gamma I - \mathcal{C}_K \succ 0$. -/
theorem posDef_gamma_sub_transformedRegretMat_iff_regretMat
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ) :
    (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K).PosDef ↔
    (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K).PosDef := by
  set Ψ := unitaryPsi L
  have hΨTΨ : Ψᵀ * Ψ = 1 := unitaryPsi_transpose_mul L
  have hΨΨT : Ψ * Ψᵀ = 1 := unitaryPsi_mul_transpose L
  have hunitΨ : IsUnit Ψ := ⟨⟨Ψ, Ψᵀ, hΨΨT, hΨTΨ⟩, rfl⟩
  have hunitΨT : IsUnit Ψᵀ := ⟨⟨Ψᵀ, Ψ, hΨTΨ, hΨΨT⟩, rfl⟩
  have hconj : γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K =
      Ψᵀ * (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L K) * Ψ := by
    rw [transformedRegretMat_eq_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hΨTΨ]
  have hconj_inv : γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L K =
      (Ψᵀ)ᵀ * (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
        transformedRegretMat F G J L K) * Ψᵀ := by
    rw [Matrix.transpose_transpose, hconj]
    symm
    calc Ψ * (Ψᵀ * (γ • 1 - regretMat F G J L K) * Ψ) * Ψᵀ
        = (Ψ * Ψᵀ) * (γ • 1 - regretMat F G J L K) * (Ψ * Ψᵀ) := by simp only [Matrix.mul_assoc]
      _ = γ • 1 - regretMat F G J L K := by rw [hΨΨT, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    rw [hconj_inv]
    have h1 : (Ψᵀ)ᵀ = (Ψᵀ)ᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
    rw [h1]
    exact h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hunitΨT)
  · intro h
    rw [hconj]
    have h1 : Ψᵀ = Ψᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
    rw [h1]
    exact h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hunitΨ)

/-- Unitary trace invariance (`main.tex:322`):
$\mathrm{Tr}((\gamma I - \bar{\mathcal{C}}_K)^{-1}) =
\mathrm{Tr}((\gamma I - \mathcal{C}_K)^{-1})$. -/
theorem trace_inv_gamma_sub_transformedRegretMat_eq
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (hA : IsUnit (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K)) :
    ((γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K)⁻¹).trace =
    ((γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K)⁻¹).trace := by
  set Ψ := unitaryPsi L
  set A := γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - regretMat F G J L K
  have hΨTΨ : Ψᵀ * Ψ = 1 := unitaryPsi_transpose_mul L
  have hΨΨT : Ψ * Ψᵀ = 1 := unitaryPsi_mul_transpose L
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hconj : γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K = Ψᵀ * A * Ψ := by
    rw [transformedRegretMat_eq_conj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hΨTΨ]
  have hinv : (Ψᵀ * A * Ψ)⁻¹ = Ψᵀ * A⁻¹ * Ψ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Ψᵀ * A * Ψ) * (Ψᵀ * A⁻¹ * Ψ)
        = Ψᵀ * A * (Ψ * Ψᵀ) * A⁻¹ * Ψ := by simp only [Matrix.mul_assoc]
      _ = Ψᵀ * (A * A⁻¹) * Ψ := by rw [hΨΨT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one, hΨTΨ]
  rw [hconj, hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΨΨT, Matrix.one_mul]

/-- Equivalence of `newpb` and `newpb2` (`main.tex:284–322`). -/
theorem drRoMfDualNominalObj_eq_transformed
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (r γ : ℝ)
    (hA : IsUnit (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K)) :
    drRoMfDualNominalObj (transformedRegretMat F G J L K) r γ =
      drRoMfDualNominalObj (regretMat F G J L K) r γ := by
  rw [drRoMfDualNominalObj_def, drRoMfDualNominalObj_def,
    trace_inv_gamma_sub_transformedRegretMat_eq F G J L K γ hA]

/-- Epigraph Schur complement equivalence (`newpb2` ↔ `eq::getX`, `main.tex:323–338`):
for $D = \gamma I - \bar{\mathcal{C}}_K \succ 0$,
$\begin{bmatrix} X & \gamma I \\ \gamma I & D \end{bmatrix} \succeq 0 \iff
X - \gamma^2 D^{-1} \succeq 0$. -/
theorem posSemidef_epigraph_iff_schur {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) {D : Matrix ι ι ℝ} (hD : D.PosDef) (γ : ℝ) :
    (Matrix.fromBlocks X (γ • (1 : Matrix ι ι ℝ)) (γ • (1 : Matrix ι ι ℝ)) D).PosSemidef ↔
      (X - γ ^ 2 • D⁻¹).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  have hB : γ • (1 : Matrix ι ι ℝ) = (γ • (1 : Matrix ι ι ℝ))ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_one]
  have h := hD.fromBlocks₂₂ X (γ • (1 : Matrix ι ι ℝ))
  rw [← hB] at h
  have hprod : (γ • (1 : Matrix ι ι ℝ)) * D⁻¹ * (γ • (1 : Matrix ι ι ℝ)) = γ ^ 2 • D⁻¹ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]
  rwa [hprod] at h

/-- Minimizing $\mathrm{Tr}(X)$ over $X \succeq 0$ subject to the epigraph LMI recovers
$\gamma^2 \mathrm{Tr}(D^{-1})$ (`newpb2` ↔ `eq::getX`). -/
theorem isLeast_trace_epigraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosDef) (γ : ℝ) :
    IsLeast { t : ℝ | ∃ X : Matrix ι ι ℝ, X.PosSemidef ∧
      (Matrix.fromBlocks X (γ • (1 : Matrix ι ι ℝ)) (γ • (1 : Matrix ι ι ℝ)) D).PosSemidef ∧
      t = X.trace } (γ ^ 2 * (D⁻¹).trace) := by
  set X₀ : Matrix ι ι ℝ := γ ^ 2 • D⁻¹
  have hX₀_psd : X₀.PosSemidef := hD.inv.posSemidef.smul (sq_nonneg γ)
  have hX₀_lmi : (Matrix.fromBlocks X₀ (γ • 1) (γ • 1) D).PosSemidef := by
    rw [posSemidef_epigraph_iff_schur X₀ hD γ]
    simpa [X₀] using Matrix.PosSemidef.zero
  have hX₀_tr : X₀.trace = γ ^ 2 * (D⁻¹).trace := by
    simp [X₀, Matrix.trace_smul]
  refine ⟨⟨X₀, hX₀_psd, hX₀_lmi, hX₀_tr.symm⟩, ?_⟩
  rintro t ⟨X, _, hlmi, rfl⟩
  have hdiff : (X - X₀).PosSemidef := (posSemidef_epigraph_iff_schur X hD γ).mp hlmi
  have htr_nonneg : 0 ≤ (X - X₀).trace := hdiff.trace_nonneg
  rw [Matrix.trace_sub, hX₀_tr] at htr_nonneg
  linarith

/-- $5 \times 5$ block Schur complement equivalence (`eq. (394)` ↔ `case::1`, `main.tex:398–425`):
`drRoMfLmi5 P Z γ X` is positive semidefinite if and only if `drRoMfEpigraphLmi4 P Z γ X` is
positive semidefinite. -/
theorem posSemidef_drRoMfLmi5_iff_epigraph
    (P : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (Z : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) :
    (drRoMfLmi5 P Z γ X).PosSemidef ↔ (drRoMfEpigraphLmi4 P Z γ X).PosSemidef := by
  let B : Matrix (JointIdx N n p ⊕ JointIdx N n p) (Fin N × Fin m) ℝ :=
    Matrix.of fun idx k ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr j) => Zᵀ j k
  have hBH : Bᴴ = Matrix.of fun k idx ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr j) => Z k j := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext k (i | (i | j)) <;> simp [B]
  let A₄ : Matrix (JointIdx N n p ⊕ JointIdx N n p) (JointIdx N n p ⊕ JointIdx N n p) ℝ :=
    Matrix.fromBlocks X (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
      (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))
      (Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
        (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)))
  have hlmi5 : drRoMfLmi5 P Z γ X =
      Matrix.fromBlocks A₄ B Bᴴ (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) := by
    rw [drRoMfLmi5_def, hBH]
  have hBB : B * (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)⁻¹ * Bᴴ =
      Matrix.fromBlocks (0 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) 0 0
        (Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) 0 0 (Zᵀ * Z)) := by
    rw [inv_one, Matrix.mul_one, hBH]
    ext (i₁ | (i₂ | j₂)) (k₁ | (k₂ | l₂)) <;> simp [B, Matrix.mul_apply]
  have hsub : A₄ - B * (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)⁻¹ * Bᴴ =
      drRoMfEpigraphLmi4 P Z γ X := by
    rw [hBB]
    ext (i₁ | (i₂ | j₂)) (k₁ | (k₂ | l₂)) <;> simp [A₄, drRoMfEpigraphLmi4]
  have : Invertible (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) := invertibleOne
  rw [hlmi5, Matrix.PosDef.fromBlocks₂₂ A₄ B Matrix.PosDef.one, hsub]

end EpigraphAndFiveBlockSchur

/-! ### Theorem IV.3 (`eq::finalpb`): Tractable Formulation of DR-RO-MF -/

section MainTheorem

variable {N n m p : ℕ}

private lemma regret_ge_neg_benchmark_sq
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (z : DistSpace N n p) :
    -‖(benchmarkTransferOp F G L).toEuclideanLin z‖ ^ 2 ≤
      regret F G J L K (jointFst z) (jointSnd z) := by
  rw [regret_def, closedLoopCost_def, jointVec_jointFst_jointSnd]
  linarith [sq_nonneg ‖(transferOp F G J L K).toEuclideanLin z‖]

/-- Uniform lower bound on worst-case expected regret over any nonnegative-radius Wasserstein-2
ball: `drRoMfWorstCase F G J L P₀ r K` is bounded below by `-Tr(T_{K₀}ᵀ T_{K₀} M₀)`. -/
theorem drRoMfWorstCase_ge_neg_benchmark
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀) {r : ℝ} (hr : 0 ≤ r)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    -(((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
      secondMomentMatrix P₀ id).trace ≤ drRoMfWorstCase F G J L P₀ r K := by
  set B₀ := (benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L
  have hP₀_mem : P₀ ∈ wassersteinBall P₀ r := by
    rw [mem_wassersteinBall_iff]
    exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
  have hint_reg : Integrable (fun z : DistSpace N n p ↦
      z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp) P₀ :=
    integrable_quadForm_of_memLp hfin.memLp_id (regretMat F G J L K)
  have hint_b : Integrable (fun z : DistSpace N n p ↦ -(z.ofLp ⬝ᵥ B₀ *ᵥ z.ofLp)) P₀ :=
    (integrable_quadForm_of_memLp hfin.memLp_id B₀).neg
  have hpt : ∀ z : DistSpace N n p, -(z.ofLp ⬝ᵥ B₀ *ᵥ z.ofLp) ≤
      z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp := fun z ↦ by
    have h1 : z.ofLp ⬝ᵥ B₀ *ᵥ z.ofLp = ‖(benchmarkTransferOp F G L).toEuclideanLin z‖ ^ 2 := by
      rw [← Matrix.inner_toEuclideanLin_eq_dotProduct,
        Matrix.inner_transpose_mul_self_toEuclideanLin]
    have h2 : z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp =
        regret F G J L K (jointFst z) (jointSnd z) := by
      rw [regret_eq_quadForm, jointVec_jointFst_jointSnd]
    rw [h1, h2]
    exact regret_ge_neg_benchmark_sq F G J L K z
  have hint_le : -(B₀ * secondMomentMatrix P₀ id).trace ≤
      ∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P₀ := by
    have htr := integral_quadForm_eq_trace_secondMoment hfin.memLp_id B₀
    rw [← htr, ← integral_neg]
    exact integral_mono hint_b hint_reg hpt
  have hbdd : BddAbove { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
      val = ∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P } := by
    by_cases hne : Nonempty (JointIdx N n p)
    · let γ₀ := max 0 (isHermitian_regretMat F G J L K).maxEigenvalue + 1
      have hγ₀_nn : 0 ≤ γ₀ := by positivity
      have hγ₀_gt : (isHermitian_regretMat F G J L K).maxEigenvalue < γ₀ := by
        have := le_max_right 0 (isHermitian_regretMat F G J L K).maxEigenvalue
        linarith
      have hD : (γ₀ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
          regretMat F G J L K).PosDef :=
        (posDef_gamma_smul_one_sub_iff (isHermitian_regretMat F G J L K)).mpr hγ₀_gt
      refine ⟨sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ₀, ?_⟩
      rintro val ⟨P, hP, rfl⟩
      rw [wassersteinBall_def] at hP
      exact quadForm_integral_le_sdqoDualObj hr hfin hP
        (isHermitian_regretMat F G J L K) hγ₀_nn hD
    · have : IsEmpty (JointIdx N n p) := not_nonempty_iff.mp hne
      refine ⟨0, ?_⟩
      rintro val ⟨P, _, rfl⟩
      simp
  rw [drRoMfWorstCase_eq_quadForm]
  exact hint_le.trans (le_csSup hbdd ⟨P₀, hP₀_mem, rfl⟩)

/-- Every feasible point `(Y, γ, X)` of the tractable SDP (`eq::finalpb`) yields an explicit causal
controller `K = youlaK J (youlaOfNehari F G L hγ Y)` whose worst-case expected regret over the
2-Wasserstein ball of radius `r ≥ 0` around any nominal distribution `P₀` with second moment `I`
is upper-bounded by the SDP objective `drRoMfEpigraphObj N n p r γ X`. -/
theorem tractableSdp_controller_recovery_le
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ} (hJ : J.IsStrictBlockLowerTriangular)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    (hmom : secondMomentMatrix P₀ id = 1) {r : ℝ} (hr : 0 ≤ r)
    {Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ} {γ : ℝ}
    {X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ}
    (hfeas : IsTractableSdpFeasible F G L Y γ X) :
    ∃ (hγ : 0 < γ),
      let K := youlaK J (youlaOfNehari F G L hγ Y)
      IsCausalController K ∧
      drRoMfWorstCase F G J L P₀ r K ≤ drRoMfEpigraphObj N n p r γ X := by
  obtain ⟨hγ, hY, _, hlmi5, hcontr⟩ := hfeas
  refine ⟨hγ, ?_⟩
  set E := youlaOfNehari F G L hγ Y
  set K := youlaK J E
  have hE_causal : IsCausalController E :=
    (isCausalController_youlaOfNehari_iff F G L hγ Y).mpr hY
  have hK_causal : IsCausalController K := isCausalController_youlaK hJ hE_causal
  have hyoula : youlaE J K = E := youlaE_youlaK hJ hE_causal
  have hY_eq : nehariY F G L hγ (youlaE J K) = Y := by
    rw [hyoula, nehariY_youlaOfNehari]
  have hZ_eq : nehariZ F G L (youlaE J K) = (nehariFactorM F G L hγ)⁻¹ * Y + nehariH F G L hγ := by
    rw [hyoula, nehariZ_youlaOfNehari_eq]
  have hnorm_lt := (posDef_nehariContractionLmi_iff F G L hγ Y).mp hcontr
  rw [← hY_eq] at hnorm_lt
  have hDbar_pd : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K).PosDef :=
    (posDef_gamma_sub_transformedRegretMat_iff F G J L K hγ).mpr hnorm_lt
  have hD_pd : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K).PosDef :=
    (posDef_gamma_sub_transformedRegretMat_iff_regretMat F G J L K γ).mp hDbar_pd
  have hlmi4 :
      (drRoMfEpigraphLmi4 (nehariP F G L) (nehariZ F G L (youlaE J K)) γ X).PosSemidef := by
    rw [hZ_eq, ← posSemidef_drRoMfLmi5_iff_epigraph]
    exact hlmi5
  have hlmi4_eq : drRoMfEpigraphLmi4 (nehariP F G L) (nehariZ F G L (youlaE J K)) γ X =
      Matrix.fromBlocks X (γ • 1) (γ • 1)
        (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
          transformedRegretMat F G J L K) := by
    rw [drRoMfEpigraphLmi4_def, gamma_sub_transformedRegretMat_eq_fromBlocks]
  rw [hlmi4_eq] at hlmi4
  have hschur := (posSemidef_epigraph_iff_schur X hDbar_pd γ).mp hlmi4
  have htr_ge : γ ^ 2 * ((γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K)⁻¹).trace ≤ X.trace := by
    have h0 := hschur.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h0
    linarith
  have hobj_ge : sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ ≤
      drRoMfEpigraphObj N n p r γ X := by
    rw [hmom, ← drRoMfDualNominalObj_eq_sdqoDualObj,
      ← drRoMfDualNominalObj_eq_transformed F G J L K r γ hD_pd.isUnit,
      drRoMfDualNominalObj_def, drRoMfEpigraphObj_def]
    linarith
  refine ⟨hK_causal, ?_⟩
  rw [drRoMfWorstCase_eq_quadForm]
  have hS_ne : { val : ℝ | ∃ P ∈ wassersteinBall P₀ r,
      val = ∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P }.Nonempty := by
    refine ⟨∫ z, z.ofLp ⬝ᵥ regretMat F G J L K *ᵥ z.ofLp ∂P₀, P₀, ?_, rfl⟩
    rw [mem_wassersteinBall_iff]
    exact ⟨inferInstance, by simp [TauCeti.wassersteinEDist_self]⟩
  refine csSup_le hS_ne ?_
  rintro val ⟨P, hP, rfl⟩
  rw [wassersteinBall_def] at hP
  exact (quadForm_integral_le_sdqoDualObj hr hfin hP (isHermitian_regretMat F G J L K)
    hγ.le hD_pd).trans hobj_ge

private lemma exists_tractableSdpFeasible_of_posDef
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ} (hJ : J.IsStrictBlockLowerTriangular)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hmom : secondMomentMatrix P₀ id = 1) (r : ℝ)
    {K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ} (hK : IsCausalController K)
    {γ : ℝ} (hγ : 0 < γ)
    (hD_pd : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      regretMat F G J L K).PosDef) :
    ∃ Y X, IsTractableSdpFeasible F G L Y γ X ∧
      drRoMfEpigraphObj N n p r γ X =
        sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ := by
  have hDbar_pd : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K).PosDef :=
    (posDef_gamma_sub_transformedRegretMat_iff_regretMat F G J L K γ).mpr hD_pd
  set E := youlaE J K
  set Y := nehariY F G L hγ E
  set X := γ ^ 2 • (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
    transformedRegretMat F G J L K)⁻¹
  have hE_causal : IsCausalController E := isCausalController_youlaE hJ hK
  have hY_causal : IsCausalController Y :=
    (isCausalController_nehariY_iff F G L hγ E).mpr hE_causal
  have hX_psd : X.PosSemidef := hDbar_pd.inv.posSemidef.smul (sq_nonneg γ)
  have hnorm_lt := (posDef_gamma_sub_transformedRegretMat_iff F G J L K hγ).mp hDbar_pd
  have hcontr : (nehariContractionLmi F G L hγ Y).PosDef :=
    (posDef_nehariContractionLmi_iff F G L hγ Y).mpr hnorm_lt
  have hZ_sub : (nehariFactorM F G L hγ)⁻¹ * Y + nehariH F G L hγ = nehariZ F G L E := by
    rw [← nehariZ_youlaOfNehari_eq F G L hγ Y, youlaOfNehari_nehariY]
  have hlmi5 : (tractableSdpLmi F G L hγ Y X).PosSemidef := by
    rw [tractableSdpLmi_def, hZ_sub, posSemidef_drRoMfLmi5_iff_epigraph, drRoMfEpigraphLmi4_def,
      ← gamma_sub_transformedRegretMat_eq_fromBlocks F G J L K γ,
      posSemidef_epigraph_iff_schur X hDbar_pd γ]
    simpa [X] using Matrix.PosSemidef.zero
  have hobj : drRoMfEpigraphObj N n p r γ X =
      sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ := by
    rw [hmom, ← drRoMfDualNominalObj_eq_sdqoDualObj,
      ← drRoMfDualNominalObj_eq_transformed F G J L K r γ hD_pd.isUnit,
      drRoMfDualNominalObj_def, drRoMfEpigraphObj_def]
    simp [X, Matrix.trace_smul]
  exact ⟨Y, X, ⟨hγ, hY_causal, hX_psd, hlmi5, hcontr⟩, hobj⟩

/-- **Tractable Formulation of DR-RO-MF (`eq::finalpb`)**:
for any strictly causal measurement-input operator $J$, nominal distribution $P_0 \ll \mathrm{vol}$
with finite second moment and unit second-moment matrix $M_0 = I$, and radius $r > 0$, the optimal
DR-RO-MF value `drRoMfValue F G J L P₀ r` equals the tractable SDP value
`tractableSdpValue F G L r`. -/
theorem drRoMfValue_eq_tractableSdp [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    {J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ} (hJ : J.IsStrictBlockLowerTriangular)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {P₀ : Measure (DistSpace N n p)} (hac : P₀ ≪ volume) [IsProbabilityMeasure P₀]
    (hfin : TauCeti.HasFiniteMoment 2 P₀)
    (hmom : secondMomentMatrix P₀ id = 1) {r : ℝ} (hr : 0 < r) :
    drRoMfValue F G J L P₀ r = tractableSdpValue F G L r := by
  let S_primal : Set ℝ := { val : ℝ | ∃ K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
    IsCausalController K ∧ val = drRoMfWorstCase F G J L P₀ r K }
  let S_sdp : Set ℝ := { val : ℝ | ∃ (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ)
    (X : Matrix (JointIdx N n p) (JointIdx N n p) ℝ),
    IsTractableSdpFeasible F G L Y γ X ∧ val = drRoMfEpigraphObj N n p r γ X }
  set lb := -(((benchmarkTransferOp F G L)ᵀ * benchmarkTransferOp F G L) *
    secondMomentMatrix P₀ id).trace
  have hprimal_bdd : BddBelow S_primal := by
    refine ⟨lb, ?_⟩
    rintro val ⟨K, _, rfl⟩
    exact drRoMfWorstCase_ge_neg_benchmark F G J L hfin hr.le K
  have hprimal_ne : S_primal.Nonempty :=
    ⟨drRoMfWorstCase F G J L P₀ r 0, 0, Matrix.isBlockLowerTriangular_zero, rfl⟩
  have hsdp_ge_primal : ∀ v ∈ S_sdp, sInf S_primal ≤ v := by
    rintro v ⟨Y, γ, X, hfeas, rfl⟩
    obtain ⟨hγ, hK_c, hK_le⟩ :=
      tractableSdp_controller_recovery_le F G hJ L hfin hmom hr.le hfeas
    exact (csInf_le hprimal_bdd ⟨_, hK_c, rfl⟩).trans hK_le
  have hsdp_bdd : BddBelow S_sdp := ⟨sInf S_primal, hsdp_ge_primal⟩
  have hsdp_ne : S_sdp.Nonempty := by
    let γ₀ := (isHermitian_regretMat F G J L 0).maxEigenvalue + 1
    have hγ₀_pos : 0 < γ₀ := by
      linarith [maxEigenvalue_regretMat_nonneg F G J L 0]
    have hD₀ : (γ₀ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
        regretMat F G J L 0).PosDef :=
      (posDef_gamma_smul_one_sub_iff (isHermitian_regretMat F G J L 0)).mpr (by linarith)
    obtain ⟨Y, X, hfeas, _⟩ :=
      exists_tractableSdpFeasible_of_posDef F G hJ L hmom r Matrix.isBlockLowerTriangular_zero
        hγ₀_pos hD₀
    exact ⟨_, Y, γ₀, X, hfeas, rfl⟩
  rw [drRoMfValue_def, tractableSdpValue_def]
  change sInf S_primal = sInf S_sdp
  refine le_antisymm (le_csInf hsdp_ne hsdp_ge_primal) ?_
  refine le_csInf hprimal_ne ?_
  rintro w ⟨K, hK, rfl⟩
  by_cases hpos : 0 < (isHermitian_regretMat F G J L K).maxEigenvalue
  · have hmain := sdqo_duality_of_maxEigenvalue_pos hac hfin
      (isHermitian_regretMat F G J L K) hpos hr
    dsimp only at hmain
    set γStar := sdqoOptimalGamma (isHermitian_regretMat F G J L K) hpos
      (secondMomentMatrix_posDef_of_ac_volume hac hfin) hr
    obtain ⟨Y, X, hfeas, hobj⟩ :=
      exists_tractableSdpFeasible_of_posDef F G hJ L hmom r hK hmain.1 hmain.2.1
    have hmem : drRoMfEpigraphObj N n p r γStar X ∈ S_sdp := ⟨Y, γStar, X, hfeas, rfl⟩
    have hworst_eq : drRoMfWorstCase F G J L P₀ r K =
        sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γStar := by
      rw [drRoMfWorstCase_eq_quadForm, wassersteinBall_def]
      exact hmain.2.2.2.2.2.1.csSup_eq
    rw [hworst_eq, ← hobj]
    exact csInf_le hsdp_bdd hmem
  · have hZ0 : nehariZ F G L (youlaE J K) = 0 := by
      by_contra hne
      exact hpos ((maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero F G J L K).mpr hne)
    have hC0 : regretMat F G J L K = 0 := regretMat_eq_zero_of_nehariZ_eq_zero F G J L K hZ0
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
    rw [hworst0]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let γ := ε / (2 * r ^ 2)
    have hγ : 0 < γ := div_pos hε (by positivity)
    have hD : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
        regretMat F G J L K).PosDef := by
      rw [hC0, sub_zero]
      exact Matrix.PosDef.one.smul hγ
    obtain ⟨Y, X, hfeas, hobj⟩ :=
      exists_tractableSdpFeasible_of_posDef F G hJ L hmom r hK hγ hD
    have hdual : sdqoDualObj (regretMat F G J L K) (secondMomentMatrix P₀ id) r γ =
        γ * r ^ 2 := by
      have hinv : (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ))⁻¹ =
          γ⁻¹ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ.ne', one_smul, Matrix.mul_one]
      rw [sdqoDualObj_def, hmom, hC0, sub_zero, Matrix.one_mul, hinv, Matrix.trace_smul,
        Matrix.trace_one, smul_eq_mul]
      have hneγ := hγ.ne'
      field_simp
      ring
    have hle_sdp : sInf S_sdp ≤ γ * r ^ 2 := by
      rw [← hdual, ← hobj]
      exact csInf_le hsdp_bdd ⟨Y, γ, X, hfeas, rfl⟩
    have hγr : γ * r ^ 2 = ε / 2 := by
      have hr0 := hr.ne'
      simp only [γ]
      field_simp
    linarith

end MainTheorem

end

end Papers.arxiv_2307_04966
