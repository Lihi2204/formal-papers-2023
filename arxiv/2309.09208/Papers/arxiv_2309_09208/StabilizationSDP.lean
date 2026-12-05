module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Dai, Claudio De Persis, Nima
   Monshizadeh, Pietro Tesi, "Data-driven control of nonlinear systems from input-output data",
   arXiv:2309.09208 (v1), https://arxiv.org/abs/2309.09208v1, DOI:
   https://doi.org/10.1109/CDC49753.2023.10384071. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09208.DataRepresentation
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Data-Driven Semidefinite Program, Local Stabilization, and Region of Attraction

This module formalizes Section III.C (`\label{prop:approx}`, lines 844–946) and Section III.D
(`\label{corol1}`, lines 949–1009) of `arXiv:2309.09208v1`:

1. **Data-dependent Semidefinite Program**:
   feasibility predicate `IsSDPFeasible` for decision variables
   $\mathcal{P}_1 \in \mathbb{S}^{2N \times 2N}$, $\mathcal{Y}_1 \in \mathbb{R}^{T \times 2N}$,
   $G_2 \in \mathbb{R}^{T \times (S - 2N)}$ satisfying `(18b)`–`(18d)`, auxiliary matrix
   $G_1 = \mathcal{Y}_1 \mathcal{P}_1^{-1}$, and feedback gain `sdpGain` ($\kappa$ in equation
   `(22)` `\label{eq:kappa_SDP}`).
2. **Schur complement, Stein Lyapunov inequality, and rich-data factorization**:
   positive definiteness of $\mathcal{P}_1$ and $\mathcal{P}_1^{-1}$, rich-data factorization
   `IsSDPFeasible.isRichDataFactorization` (lines 907–922), Schur complement positivity
   `IsSDPFeasible.posDef_schurComplement` (lines 923–926), Stein Lyapunov positivity
   `IsSDPFeasible.posDef_steinLinearMap` (lines 927–931), and Schur stability
   `IsSDPFeasible.isSchurStable_closedLoopMatrixM`.
3. **Quadratic Lyapunov function, Lyapunov difference, and Proposition 1**:
   Lyapunov function `sdpLyapunovV`
   ($V(w, \xi) = [w^\top \;\; \xi^\top] \mathcal{P}_1^{-1} [w; \xi]$),
   Lyapunov difference `sdpLyapunovDiff` ($\mathcal{W}(w, \xi) = V(w^+, \xi^+) - V(w, \xi)$),
   exact quadratic expansion `IsSDPFeasible.sdpLyapunovDiff_eq_expansion` (lines 934–943),
   vanishing nonlinearity condition `HasVanishingNonlinearityAtOrigin` (equation `(19)`
   `\label{eq:limitQx}`), punctured-neighborhood negativity
   `IsSDPFeasible.eventually_sdpLyapunovDiff_lt_zero`, and local asymptotic stability
   (`prop_approx_dictClosedLoop_asymptoticallyStable`,
   `prop_approx_actualClosedLoop_asymptoticallyStableIn`).
4. **Region of Attraction and Corollary 1**:
   Definition 1 (`regionOfAttraction`), Definition 2 (`Dynamics.IsPositiveInvariantSet` and
   multi-step image characterization `isPositiveInvariantSet_univ_iff_mapsTo_iterate`), decrease
   region `lyapunovDecreaseSet` ($\mathcal{V}$), sublevel sets `lyapunovSublevelSet`
   ($\mathcal{R}_\gamma$), compactness `IsSDPFeasible.isCompact_lyapunovSublevelSet`, and
   Corollary 1 (`corol1_dictClosedLoop_positiveInvariant_and_roa`,
   `corol1_actualClosedLoop_positiveInvariant_and_roa`).

## Main declarations

- `Papers.arxiv_2309_09208.IsSDPFeasible`,
  `Papers.arxiv_2309_09208.sdpG1`,
  `Papers.arxiv_2309_09208.sdpGain`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.isRichDataFactorization`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.posDef_schurComplement`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.posDef_steinLinearMap`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.isSchurStable_closedLoopMatrixM`.
- `Papers.arxiv_2309_09208.sdpLyapunovV`,
  `Papers.arxiv_2309_09208.sdpLyapunovDiff`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.sdpLyapunovDiff_eq_expansion`,
  `Papers.arxiv_2309_09208.HasVanishingNonlinearityAtOrigin`,
  `Papers.arxiv_2309_09208.IsSDPFeasible.eventually_sdpLyapunovDiff_lt_zero`,
  `Papers.arxiv_2309_09208.prop_approx_dictClosedLoop_asymptoticallyStable`,
  `Papers.arxiv_2309_09208.prop_approx_actualClosedLoop_asymptoticallyStableIn`.
- `Papers.arxiv_2309_09208.regionOfAttraction`,
  `Papers.arxiv_2309_09208.isPositiveInvariantSet_univ_iff_mapsTo_iterate`,
  `Papers.arxiv_2309_09208.lyapunovDecreaseSet`,
  `Papers.arxiv_2309_09208.lyapunovSublevelSet`,
  `Papers.arxiv_2309_09208.corol1_dictClosedLoop_positiveInvariant_and_roa`,
  `Papers.arxiv_2309_09208.corol1_actualClosedLoop_positiveInvariant_and_roa`.

## Source correspondence

- `root_31-03-2023.tex` (`arXiv:2309.09208v1`, Section III.C–III.D):
  - `\label{prop:approx}`,
    `\label{nonl-eq-extended-actual-closed-loop}` (lines 846–945):
    `IsSDPFeasible`, `sdpG1`, `sdpGain`, `IsSDPFeasible.isRichDataFactorization`,
    `IsSDPFeasible.posDef_schurComplement`, `IsSDPFeasible.posDef_steinLinearMap`,
    `sdpLyapunovV`, `sdpLyapunovDiff`, `IsSDPFeasible.sdpLyapunovDiff_eq_expansion`,
    `HasVanishingNonlinearityAtOrigin`, `IsSDPFeasible.eventually_sdpLyapunovDiff_lt_zero`,
    `prop_approx_dictClosedLoop_asymptoticallyStable`,
    `prop_approx_actualClosedLoop_asymptoticallyStableIn`.
  - Definition 1 (lines 952–962): `regionOfAttraction`.
  - Definition 2 (lines 964–967): `Dynamics.IsPositiveInvariantSet`,
    `isPositiveInvariantSet_univ_iff_mapsTo_iterate`.
  - `\label{corol1}` (lines 970–1005): `lyapunovDecreaseSet`, `lyapunovSublevelSet`,
    `corol1_dictClosedLoop_positiveInvariant_and_roa`,
    `corol1_actualClosedLoop_positiveInvariant_and_roa`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_09208

open Filter Matrix
open scoped Topology

/-! ### 1. SDP Feasibility, Schur Complement, and Stein Lyapunov Inequality -/

/-- Vertical block stack $\begin{bmatrix} A \\ B \end{bmatrix}$ of two matrices sharing a common
column index type. -/
def stackBlocksCol {α₁ α₂ β : Type*} (A : Matrix α₁ β ℝ) (B : Matrix α₂ β ℝ) :
    Matrix (α₁ ⊕ α₂) β ℝ :=
  of (Sum.elim A B)

@[simp, grind =]
lemma stackBlocksCol_inl {α₁ α₂ β : Type*} (A : Matrix α₁ β ℝ) (B : Matrix α₂ β ℝ)
    (i : α₁) (j : β) :
    stackBlocksCol A B (Sum.inl i) j = A i j := rfl

@[simp, grind =]
lemma stackBlocksCol_inr {α₁ α₂ β : Type*} (A : Matrix α₁ β ℝ) (B : Matrix α₂ β ℝ)
    (i : α₂) (j : β) :
    stackBlocksCol A B (Sum.inr i) j = B i j := rfl

/-- Feasibility of the data-dependent SDP `(18)` (`\label{eq:2SDP}`, lines 848–875) in decision
variables $\mathcal{P}_1 \in \mathbb{S}^{2N \times 2N}$,
$\mathcal{Y}_1 \in \mathbb{R}^{T \times 2N}$, and $G_2 \in \mathbb{R}^{T \times m}$:
- $\mathcal{P}_1$ is symmetric,
- `(18b)`: $[Y_0; V_0; Q_0] \mathcal{Y}_1 = [\mathcal{P}_1; 0]$,
- `(18c)`:
  $\begin{bmatrix} \mathcal{P}_1 & (\mathcal{X}_1 \mathcal{Y}_1)^\top \\
  \mathcal{X}_1 \mathcal{Y}_1 & \mathcal{P}_1 \end{bmatrix} \succ 0$,
- `(18d)`: $[Y_0; V_0; Q_0] G_2 = [0; I_{S - 2N}]$. -/
def IsSDPFeasible {N m T : ℕ}
    (Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ) (Q₀ : Matrix (Fin m) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) : Prop :=
  P₁.IsSymm ∧
    stackZ0 Y₀ V₀ Q₀ * Y_sdp = stackBlocksCol P₁ 0 ∧
    (fromBlocks P₁ (stackXY Y₁ V₁ * Y_sdp)ᵀ (stackXY Y₁ V₁ * Y_sdp) P₁).PosDef ∧
    stackZ0 Y₀ V₀ Q₀ * G₂ = stackBlocksCol 0 1

/-- Definitional unfolding of `IsSDPFeasible`. -/
theorem isSDPFeasible_def {N m T : ℕ}
    (Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ) (Q₀ : Matrix (Fin m) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂ =
      (P₁.IsSymm ∧
        stackZ0 Y₀ V₀ Q₀ * Y_sdp = stackBlocksCol P₁ 0 ∧
        (fromBlocks P₁ (stackXY Y₁ V₁ * Y_sdp)ᵀ (stackXY Y₁ V₁ * Y_sdp) P₁).PosDef ∧
        stackZ0 Y₀ V₀ Q₀ * G₂ = stackBlocksCol 0 1) := rfl

@[simp, grind =]
lemma isSDPFeasible_iff {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ} :
    IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂ ↔
      P₁.IsSymm ∧
        stackZ0 Y₀ V₀ Q₀ * Y_sdp = stackBlocksCol P₁ 0 ∧
        (fromBlocks P₁ (stackXY Y₁ V₁ * Y_sdp)ᵀ (stackXY Y₁ V₁ * Y_sdp) P₁).PosDef ∧
        stackZ0 Y₀ V₀ Q₀ * G₂ = stackBlocksCol 0 1 := Iff.rfl

/-- Auxiliary matrix $G_1 := \mathcal{Y}_1 \mathcal{P}_1^{-1} \in \mathbb{R}^{T \times 2N}$
defined in the proof of Proposition 1 (line 907). -/
noncomputable def sdpG1 {N T : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin T) (Fin N ⊕ Fin N) ℝ :=
  Y_sdp * P₁⁻¹

/-- Definitional unfolding of `sdpG1`. -/
theorem sdpG1_def {N T : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ) :
    sdpG1 P₁ Y_sdp = Y_sdp * P₁⁻¹ := rfl

/-- Feedback gain
$\kappa = U_0 [\mathcal{Y}_1 \;\; G_2] \mathrm{diag}(\mathcal{P}_1^{-1}, I_{S - 2N})$
defined in equation `(22)` (`\label{eq:kappa_SDP}`, lines 889–895), represented as a column vector
in $\mathbb{R}^{2N + m}$. -/
noncomputable def sdpGain {N m T : ℕ}
    (U₀ : Fin T → ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    (Fin N ⊕ Fin N) ⊕ Fin m → ℝ :=
  (partitionMatrixG Y_sdp G₂ * fromBlocks P₁⁻¹ 0 0 1)ᵀ *ᵥ U₀

/-- Definitional unfolding of `sdpGain`. -/
theorem sdpGain_def {N m T : ℕ}
    (U₀ : Fin T → ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    sdpGain U₀ P₁ Y_sdp G₂ =
      (partitionMatrixG Y_sdp G₂ * fromBlocks P₁⁻¹ 0 0 1)ᵀ *ᵥ U₀ := rfl

/-- Block multiplication identity $[\mathcal{Y}_1 \;\; G_2] \mathrm{diag}(\mathcal{P}_1^{-1}, I) =
[G_1 \;\; G_2]$ with $G_1 = \mathcal{Y}_1 \mathcal{P}_1^{-1}$ (line 922). -/
theorem partitionMatrixG_mul_fromBlocks_inv {N m T : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    partitionMatrixG Y_sdp G₂ * fromBlocks P₁⁻¹ 0 0 1 =
      partitionMatrixG (sdpG1 P₁ Y_sdp) G₂ := by
  ext t idx
  rcases idx with i | j
  · simp [sdpG1, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]

/-- Equivalent factored form $\kappa = U_0 [G_1 \;\; G_2]$ used in the proof of Proposition 1
(line 922). -/
theorem sdpGain_eq_partitionMatrixG {N m T : ℕ}
    (U₀ : Fin T → ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ) :
    sdpGain U₀ P₁ Y_sdp G₂ =
      (partitionMatrixG (sdpG1 P₁ Y_sdp) G₂)ᵀ *ᵥ U₀ := by
  rw [sdpGain_def, partitionMatrixG_mul_fromBlocks_inv]

/-- From the LMI constraint `(18c)`, $\mathcal{P}_1 \succ 0$. -/
theorem IsSDPFeasible.posDef_P1 {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    P₁.PosDef := by
  have hsub : (fromBlocks P₁ (stackXY Y₁ V₁ * Y_sdp)ᵀ (stackXY Y₁ V₁ * Y_sdp) P₁).submatrix
      Sum.inl Sum.inl = P₁ := by
    ext i j; rfl
  have hpos := hsdp.2.2.1.submatrix Sum.inl_injective
  rwa [hsub] at hpos

/-- For any feasible SDP solution, $\det \mathcal{P}_1$ is a unit ($\det \mathcal{P}_1 \ne 0$). -/
theorem IsSDPFeasible.isUnit_det_P1 {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    IsUnit P₁.det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt hsdp.posDef_P1.det_pos)

/-- From the LMI constraint `(18c)`, $\mathcal{P}_1^{-1} \succ 0$. -/
theorem IsSDPFeasible.posDef_inv_P1 {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    P₁⁻¹.PosDef := by
  have hP1 := hsdp.posDef_P1
  have hdet := hsdp.isUnit_det_P1
  have hinj : Function.Injective P₁⁻¹.mulVec := by
    intro u v huv
    have hmul : P₁ *ᵥ (P₁⁻¹ *ᵥ u) = P₁ *ᵥ (P₁⁻¹ *ᵥ v) := congr_arg P₁.mulVec huv
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec,
      one_mulVec] at hmul
  have hconj := hP1.conjTranspose_mul_mul_same hinj
  have hsymm_inv : P₁⁻¹ᴴ = P₁⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, hsdp.1.eq]
  rwa [hsymm_inv, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one] at hconj

/-- Symmetry of $\mathcal{P}_1^{-1}$ for any feasible SDP solution. -/
theorem IsSDPFeasible.isSymm_inv_P1 {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    P₁⁻¹.IsSymm :=
  hsdp.posDef_inv_P1.isHermitian

/-- In the proof of Proposition 1 (lines 907–922), setting $G_1 = \mathcal{Y}_1 \mathcal{P}_1^{-1}$
and $\kappa = \text{sdpGain}$ satisfies the rich-data relation `(16)`
(`IsRichDataFactorization`). -/
theorem IsSDPFeasible.isRichDataFactorization {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    (U₀ : Fin T → ℝ)
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    IsRichDataFactorization Y₀ V₀ Q₀ U₀ (sdpGain U₀ P₁ Y_sdp G₂)
      (partitionMatrixG (sdpG1 P₁ Y_sdp) G₂) := by
  refine ⟨sdpGain_eq_partitionMatrixG U₀ P₁ Y_sdp G₂, ?_⟩
  have hP1_inv : P₁ * P₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hsdp.isUnit_det_P1
  have hY : stackZ0 Y₀ V₀ Q₀ * sdpG1 P₁ Y_sdp = stackBlocksCol 1 0 := by
    rw [sdpG1_def, ← Matrix.mul_assoc, hsdp.2.1]
    ext idx j
    rcases idx with i | r
    · have hmul := congr_arg (fun M : Matrix _ _ ℝ ↦ M i j) hP1_inv
      simpa [Matrix.mul_apply] using hmul
    · simp [Matrix.mul_apply]
  ext idx col
  rcases col with j | j
  · have hcol := congr_arg
      (fun M : Matrix ((Fin N ⊕ Fin N) ⊕ Fin m) (Fin N ⊕ Fin N) ℝ ↦ M idx j) hY
    rcases idx with i | r <;> simpa [Matrix.mul_apply, Matrix.one_apply] using hcol
  · have hcol := congr_arg
      (fun M : Matrix ((Fin N ⊕ Fin N) ⊕ Fin m) (Fin m) ℝ ↦ M idx j) hsdp.2.2.2
    rcases idx with i | r <;> simpa [Matrix.mul_apply, Matrix.one_apply] using hcol

private lemma sumElim_dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ u₂ : α → ℝ) (v₁ v₂ : β → ℝ) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma transpose_mulVec_dotProduct' {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Schur complement of the LMI `(18c)`** (Proposition 1 proof, lines 923–926):
$\mathcal{P}_1 - (\mathcal{X}_1 \mathcal{Y}_1)^\top \mathcal{P}_1^{-1} (\mathcal{X}_1 \mathcal{Y}_1)
\succ 0$. -/
theorem IsSDPFeasible.posDef_schurComplement {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    (P₁ - (stackXY Y₁ V₁ * Y_sdp)ᵀ * P₁⁻¹ * (stackXY Y₁ V₁ * Y_sdp)).PosDef := by
  have hLMI := hsdp.2.2.1
  have hP1 := hsdp.posDef_P1
  have hP1_inv : P₁ * P₁⁻¹ = 1 := Matrix.mul_nonsing_inv _ hsdp.isUnit_det_P1
  have hsymm_inv : P₁⁻¹ᵀ = P₁⁻¹ := hsdp.isSymm_inv_P1
  generalize stackXY Y₁ V₁ * Y_sdp = B at hLMI ⊢
  have hsymm : (P₁ - Bᵀ * P₁⁻¹ * B).IsHermitian := by
    change (P₁ - Bᵀ * P₁⁻¹ * B)ᵀ = P₁ - Bᵀ * P₁⁻¹ * B
    rw [transpose_sub, hsdp.1.eq, transpose_mul, transpose_mul, transpose_transpose, hsymm_inv,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun u hu ↦ ?_
  let v : Fin N ⊕ Fin N → ℝ := -(P₁⁻¹ *ᵥ (B *ᵥ u))
  have huv_ne : Sum.elim u v ≠ 0 := by
    intro hzero
    apply hu
    ext i
    exact congr_fun hzero (Sum.inl i)
  have hpos := hLMI.dotProduct_mulVec_pos huv_ne
  have hPv : P₁ *ᵥ v = -(B *ᵥ u) := by
    dsimp [v]
    rw [mulVec_neg, mulVec_mulVec, hP1_inv, one_mulVec]
  have hquad : star (Sum.elim u v) ⬝ᵥ
      (fromBlocks P₁ Bᵀ B P₁ *ᵥ Sum.elim u v) =
      star u ⬝ᵥ ((P₁ - Bᵀ * P₁⁻¹ * B) *ᵥ u) := by
    change Sum.elim u v ⬝ᵥ (fromBlocks P₁ Bᵀ B P₁ *ᵥ Sum.elim u v) =
      u ⬝ᵥ ((P₁ - Bᵀ * P₁⁻¹ * B) *ᵥ u)
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim,
      dotProduct_add, dotProduct_add, hPv, dotProduct_neg, sub_mulVec, dotProduct_sub,
      ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : u ⬝ᵥ (Bᵀ *ᵥ v) = -(u ⬝ᵥ (Bᵀ *ᵥ (P₁⁻¹ *ᵥ (B *ᵥ u)))) := by
      dsimp [v]; rw [mulVec_neg, dotProduct_neg]
    have h2 : v ⬝ᵥ (B *ᵥ u) = -(u ⬝ᵥ (Bᵀ *ᵥ (P₁⁻¹ *ᵥ (B *ᵥ u)))) := by
      rw [← transpose_mulVec_dotProduct' B v u, dotProduct_comm, h1]
    rw [h1, h2]
    ring
  rwa [← hquad]

/-- **Stein Lyapunov matrix inequality** (Proposition 1 proof, lines 927–931):
pre- and post-multiplying the Schur complement by $\mathcal{P}_1^{-1}$ with
$M = \mathcal{X}_1 G_1$ and $G_1 = \mathcal{Y}_1 \mathcal{P}_1^{-1}$ yields
$\mathcal{P}_1^{-1} - M^\top \mathcal{P}_1^{-1} M \succ 0$. -/
theorem IsSDPFeasible.posDef_steinLinearMap {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    (steinLinearMap (closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp)) P₁⁻¹).PosDef := by
  have hschur := hsdp.posDef_schurComplement
  have hP1_inv := hsdp.posDef_inv_P1
  have hdet := hsdp.isUnit_det_P1
  have hconj := hschur.conjTranspose_mul_mul_same hP1_inv.mulVec_injective
  have hsymm_inv : P₁⁻¹ᴴ = P₁⁻¹ := hsdp.isSymm_inv_P1
  have hsymm_tr : P₁⁻¹ᵀ = P₁⁻¹ := hsdp.isSymm_inv_P1
  have hM : closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp) =
      (stackXY Y₁ V₁ * Y_sdp) * P₁⁻¹ := by
    rw [closedLoopMatrixM_def, sdpG1_def, Matrix.mul_assoc]
  rw [hM]
  generalize stackXY Y₁ V₁ * Y_sdp = B at hconj ⊢
  have hid : P₁⁻¹ᴴ * (P₁ - Bᵀ * P₁⁻¹ * B) * P₁⁻¹ =
      steinLinearMap (B * P₁⁻¹) P₁⁻¹ := by
    rw [hsymm_inv, steinLinearMap_apply, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, transpose_mul, hsymm_tr]
    simp only [Matrix.mul_assoc]
  rwa [← hid]

/-- For any feasible SDP solution, the linear closed-loop matrix
$M = \mathcal{X}_1 G_1 = \mathcal{X}_1 \mathcal{Y}_1 \mathcal{P}_1^{-1}$ is Schur stable. -/
theorem IsSDPFeasible.isSchurStable_closedLoopMatrixM {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) :
    (closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp)).IsSchurStable := by
  rw [isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨P₁⁻¹, steinLinearMap (closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp)) P₁⁻¹,
    hsdp.posDef_inv_P1, hsdp.posDef_steinLinearMap, rfl⟩

/-! ### 2. Quadratic Lyapunov Function, Lyapunov Difference, and Proposition 1 -/

/-- Quadratic Lyapunov function
$V(w, \xi) = \begin{bmatrix} w^\top & \xi^\top \end{bmatrix} \mathcal{P}_1^{-1}
\begin{bmatrix} w \\ \xi \end{bmatrix}$ defined in the proof of Proposition 1 (lines 932–933). -/
noncomputable def sdpLyapunovV {N : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (z : Fin N ⊕ Fin N → ℝ) : ℝ :=
  z ⬝ᵥ (P₁⁻¹ *ᵥ z)

/-- Definitional unfolding of `sdpLyapunovV`. -/
theorem sdpLyapunovV_def {N : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (z : Fin N ⊕ Fin N → ℝ) :
    sdpLyapunovV P₁ z = z ⬝ᵥ (P₁⁻¹ *ᵥ z) := rfl

@[simp]
theorem sdpLyapunovV_zero {N : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    sdpLyapunovV P₁ 0 = 0 := by
  simp [sdpLyapunovV]

/-- Continuity of `sdpLyapunovV P₁`. -/
theorem continuous_sdpLyapunovV {N : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Continuous (sdpLyapunovV P₁) := by
  unfold sdpLyapunovV
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-- Under SDP feasibility, $V(z) > 0$ for every $z \ne 0$. -/
theorem IsSDPFeasible.sdpLyapunovV_pos {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    {z : Fin N ⊕ Fin N → ℝ} (hz : z ≠ 0) :
    0 < sdpLyapunovV P₁ z :=
  hsdp.posDef_inv_P1.dotProduct_mulVec_pos hz

/-- Under SDP feasibility, $V(z) \ge 0$ for all $z$, and $V(z) = 0 \iff z = 0$. -/
theorem IsSDPFeasible.sdpLyapunovV_nonneg {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    (z : Fin N ⊕ Fin N → ℝ) :
    0 ≤ sdpLyapunovV P₁ z :=
  hsdp.posDef_inv_P1.posSemidef.dotProduct_mulVec_nonneg z

theorem IsSDPFeasible.sdpLyapunovV_eq_zero_iff {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    {z : Fin N ⊕ Fin N → ℝ} :
    sdpLyapunovV P₁ z = 0 ↔ z = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact ne_of_gt (hsdp.sdpLyapunovV_pos hne) h0
  · rintro rfl
    exact sdpLyapunovV_zero P₁

/-- Data-dependent closed-loop step map
$z^+ = M z + N Q(z_1, z_2)$ where $M = \mathcal{X}_1 G_1$, $N = \mathcal{X}_1 G_2$, and
$G_1 = \mathcal{Y}_1 \mathcal{P}_1^{-1}$ (Lemma 2 and Proposition 1). -/
noncomputable def dataDrivenClosedLoopStep {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (z : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ :=
  closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp) *ᵥ z +
    closedLoopMatrixN Y₁ V₁ G₂ *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr)

/-- Lyapunov difference
$\mathcal{W}(w, \xi) := V(w^+, \xi^+) - V(w, \xi) =
(M z + N Q(z))^\top \mathcal{P}_1^{-1} (M z + N Q(z)) - z^\top \mathcal{P}_1^{-1} z$
defined in Proposition 1 (lines 935–942) and Section III.D (lines 971–996). -/
noncomputable def sdpLyapunovDiff {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (z : Fin N ⊕ Fin N → ℝ) : ℝ :=
  sdpLyapunovV P₁ (dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q z) - sdpLyapunovV P₁ z

/-- Definitional unfolding of `sdpLyapunovDiff`. -/
theorem sdpLyapunovDiff_def {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (z : Fin N ⊕ Fin N → ℝ) :
    sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q z =
      sdpLyapunovV P₁ (dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q z) -
        sdpLyapunovV P₁ z := rfl

/-- Continuity of $\mathcal{W}(w, \xi)$ whenever $Q$ is continuous. -/
theorem continuous_sdpLyapunovDiff {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Q p.1 p.2)) :
    Continuous (sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q) := by
  have hproj : Continuous (fun z : Fin N ⊕ Fin N → ℝ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) :=
    continuous_prodMk.mpr ⟨continuous_pi fun i ↦ continuous_apply (Sum.inl i),
      continuous_pi fun i ↦ continuous_apply (Sum.inr i)⟩
  have hQ_comp : Continuous (fun z : Fin N ⊕ Fin N → ℝ ↦ Q (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    hQ.comp hproj
  have hstep : Continuous (dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q) :=
    (continuous_const.matrix_mulVec continuous_id).add
      (continuous_const.matrix_mulVec hQ_comp)
  exact ((continuous_sdpLyapunovV P₁).comp hstep).sub (continuous_sdpLyapunovV P₁)

private lemma mulVec_dotProduct_mulVec_mulVec {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (P : Matrix α α ℝ) (B : Matrix α γ ℝ)
    (x : β → ℝ) (y : γ → ℝ) :
    (A *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ y)) = x ⬝ᵥ ((Aᵀ * P * B) *ᵥ y) := by
  nth_rw 1 [← transpose_transpose A]
  rw [transpose_mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- **Exact quadratic expansion of the Lyapunov difference $\mathcal{W}(w, \xi)$** (Proposition 1
proof, lines 934–942):
$V(w^+, \xi^+) - V(w, \xi) = z^\top (M^\top \mathcal{P}_1^{-1} M - \mathcal{P}_1^{-1}) z
+ 2 z^\top M^\top \mathcal{P}_1^{-1} N Q(z) + Q(z)^\top N^\top \mathcal{P}_1^{-1} N Q(z)$. -/
theorem IsSDPFeasible.sdpLyapunovDiff_eq_expansion {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ))
    (z : Fin N ⊕ Fin N → ℝ) :
    let M := closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp)
    let N_mat := closedLoopMatrixN Y₁ V₁ G₂
    let q := Q (z ∘ Sum.inl) (z ∘ Sum.inr)
    sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q z =
      z ⬝ᵥ ((Mᵀ * P₁⁻¹ * M - P₁⁻¹) *ᵥ z) +
        2 * (z ⬝ᵥ ((Mᵀ * P₁⁻¹ * N_mat) *ᵥ q)) +
        q ⬝ᵥ ((N_matᵀ * P₁⁻¹ * N_mat) *ᵥ q) := by
  intro M N_mat q
  have hsymm : P₁⁻¹ᵀ = P₁⁻¹ := hsdp.isSymm_inv_P1
  dsimp [sdpLyapunovDiff, sdpLyapunovV, dataDrivenClosedLoopStep, M, N_mat, q]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, sub_mulVec, dotProduct_sub]
  have h1 := mulVec_dotProduct_mulVec_mulVec M P₁⁻¹ M z z
  have h2 := mulVec_dotProduct_mulVec_mulVec M P₁⁻¹ N_mat z q
  have h3 : (N_mat *ᵥ q) ⬝ᵥ (P₁⁻¹ *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * P₁⁻¹ * N_mat) *ᵥ q) := by
    have hsymm_dot : (N_mat *ᵥ q) ⬝ᵥ (P₁⁻¹ *ᵥ (M *ᵥ z)) =
        (M *ᵥ z) ⬝ᵥ (P₁⁻¹ *ᵥ (N_mat *ᵥ q)) := by
      rw [dotProduct_comm, ← hsymm, transpose_mulVec_dotProduct', hsymm]
    rw [hsymm_dot, h2]
  have h4 := mulVec_dotProduct_mulVec_mulVec N_mat P₁⁻¹ N_mat q q
  rw [h1, h2, h3, h4]
  ring

private lemma exists_pos_mul_norm_sq_le_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ z : ι → ℝ, c * ‖z‖ ^ 2 ≤ z ⬝ᵥ (A *ᵥ z) := by
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    have hsphere_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (fun z : ι → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hsphere_ne hcont.continuousOn
    have hz₀_norm : ‖z₀‖ = 1 := by simpa using hz₀_mem
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz₀_norm
      exact zero_ne_one hz₀_norm
    refine ⟨z₀ ⬝ᵥ (A *ᵥ z₀), hA.dotProduct_mulVec_pos hz₀_ne, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hw_mem : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
      have hle : z₀ ⬝ᵥ (A *ᵥ z₀) ≤ (‖z‖⁻¹ • z) ⬝ᵥ (A *ᵥ (‖z‖⁻¹ • z)) := hz₀_min hw_mem
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at hle
      have hpos_sq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
      have hmul := (mul_le_mul_iff_left₀ hpos_sq).mpr hle
      have hcancel : ‖z‖⁻¹ * ‖z‖⁻¹ * (z ⬝ᵥ (A *ᵥ z)) * ‖z‖ ^ 2 = z ⬝ᵥ (A *ᵥ z) := by
        field_simp [ne_of_gt hnorm_pos]
      rwa [hcancel] at hmul
  · refine ⟨1, zero_lt_one, fun z ↦ ?_⟩
    have hz : z = 0 := by
      ext i
      exact False.elim (hι ⟨i⟩)
    simp [hz]

private lemma exists_dotProduct_mulVec_le_mul_norm_mul_norm
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    ∃ C ≥ 0, ∀ (x : α → ℝ) (y : β → ℝ), |x ⬝ᵥ (A *ᵥ y)| ≤ C * ‖x‖ * ‖y‖ := by
  let C : ℝ := ∑ i : α, ∑ j : β, |A i j|
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _,
    fun x y ↦ ?_⟩
  have h1 : |x ⬝ᵥ (A *ᵥ y)| ≤ ∑ i : α, ∑ j : β, |A i j| * ‖x‖ * ‖y‖ := by
    have hEq : x ⬝ᵥ (A *ᵥ y) = ∑ i : α, ∑ j : β, x i * (A i j * y j) := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [hEq]
    have hstep1 : |∑ i : α, ∑ j : β, x i * (A i j * y j)| ≤
        ∑ i : α, |∑ j : β, x i * (A i j * y j)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hstep2 : (∑ i : α, |∑ j : β, x i * (A i j * y j)|) ≤
        ∑ i : α, ∑ j : β, |A i j| * ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hstep2a : |∑ j : β, x i * (A i j * y j)| ≤
          ∑ j : β, |x i * (A i j * y j)| :=
        Finset.abs_sum_le_sum_abs _ _
      have hstep2b : (∑ j : β, |x i * (A i j * y j)|) ≤
          ∑ j : β, |A i j| * ‖x‖ * ‖y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hxy : |x i| * |y j| ≤ ‖x‖ * ‖y‖ :=
          mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y j) (abs_nonneg _) (norm_nonneg _)
        have hmul := mul_le_mul_of_nonneg_left hxy (abs_nonneg (A i j))
        simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
      exact hstep2a.trans hstep2b
    exact hstep1.trans hstep2
  simpa [C, Finset.sum_mul] using h1

/-- Vanishing nonlinearity ratio condition `(19)` (`\label{eq:limitQx}`, line 878):
$Q(0, 0) = 0$ and $\lim_{|(w, \xi)| \to 0} \frac{|Q(w, \xi)|}{|(w, \xi)|} = 0$. -/
def HasVanishingNonlinearityAtOrigin {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)) : Prop :=
  Q 0 0 = 0 ∧
    Tendsto (fun z : Fin N ⊕ Fin N → ℝ ↦ ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ / ‖z‖)
      (𝓝[≠] 0) (𝓝 0)

/-- Definitional unfolding of `HasVanishingNonlinearityAtOrigin`. -/
theorem hasVanishingNonlinearityAtOrigin_def {N m : ℕ}
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)) :
    HasVanishingNonlinearityAtOrigin Q =
      (Q 0 0 = 0 ∧
        Tendsto (fun z : Fin N ⊕ Fin N → ℝ ↦ ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ / ‖z‖)
          (𝓝[≠] 0) (𝓝 0)) := rfl

@[simp, grind =]
lemma hasVanishingNonlinearityAtOrigin_iff {N m : ℕ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)} :
    HasVanishingNonlinearityAtOrigin Q ↔
      Q 0 0 = 0 ∧
        Tendsto (fun z : Fin N ⊕ Fin N → ℝ ↦ ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ / ‖z‖)
          (𝓝[≠] 0) (𝓝 0) := Iff.rfl

/-- Under `HasVanishingNonlinearityAtOrigin Q`, the nonlinear dictionary map
$z \mapsto Q(z_1, z_2)$ has Fréchet derivative $0$ at the origin. -/
theorem HasVanishingNonlinearityAtOrigin.hasFDerivAt_zero {N m : ℕ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ : HasVanishingNonlinearityAtOrigin Q) :
    HasFDerivAt (fun z : Fin N ⊕ Fin N → ℝ ↦ Q (z ∘ Sum.inl) (z ∘ Sum.inr))
      (0 : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin m → ℝ)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hzero : Q ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inl)
      ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inr) = 0 := hQ.1
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev := hQ.2.eventually (Metric.ball_mem_nhds 0 hc)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with z hz
  simp only [zero_add, hzero, sub_zero, zero_apply]
  by_cases hz0 : z = 0
  · rw [hz0, hzero, norm_zero]
    positivity
  · have hlt := hz hz0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact le_of_lt ((div_lt_iff₀ (norm_pos_iff.mpr hz0)).mp hlt)

/-- Under `HasVanishingNonlinearityAtOrigin Q`, the data-driven closed-loop map
$z \mapsto M z + N Q(z)$ fixes the origin and has Fréchet derivative $M$ at $0$. -/
theorem HasVanishingNonlinearityAtOrigin.hasFDerivAt_dataDrivenClosedLoopStep {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ : HasVanishingNonlinearityAtOrigin Q) :
    dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q 0 = 0 ∧
      HasFDerivAt (dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q)
        (mulVecLin (closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp))).toContinuousLinearMap 0 := by
  have hzero : Q ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inl)
      ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inr) = 0 := hQ.1
  refine ⟨by rw [dataDrivenClosedLoopStep, hzero, mulVec_zero, mulVec_zero, add_zero], ?_⟩
  let LM := (mulVecLin (closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp))).toContinuousLinearMap
  let LN := (mulVecLin (closedLoopMatrixN Y₁ V₁ G₂)).toContinuousLinearMap
  have h1 : HasFDerivAt (fun z : Fin N ⊕ Fin N → ℝ ↦
      closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp) *ᵥ z) LM 0 :=
    LM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : Fin N ⊕ Fin N → ℝ ↦
      closedLoopMatrixN Y₁ V₁ G₂ *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr))
      (LN.comp (0 : (Fin N ⊕ Fin N → ℝ) →L[ℝ] (Fin m → ℝ))) 0 :=
    LN.hasFDerivAt.comp 0 hQ.hasFDerivAt_zero
  have hsum := h1.add h2
  simpa [LM, LN, dataDrivenClosedLoopStep] using hsum

/-- **Local negativity of the Lyapunov difference $\mathcal{W}(w, \xi) < 0$** (Proposition 1 proof,
line 944): under SDP feasibility and condition `(19)` (`HasVanishingNonlinearityAtOrigin Q`),
$\mathcal{W}(z) = V(z^+) - V(z) < 0$ for all $z \ne 0$ in a neighborhood of the origin. -/
theorem IsSDPFeasible.eventually_sdpLyapunovDiff_lt_zero {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ : HasVanishingNonlinearityAtOrigin Q) :
    ∀ᶠ z in 𝓝[≠] (0 : Fin N ⊕ Fin N → ℝ),
      sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q z < 0 := by
  let M := closedLoopMatrixM Y₁ V₁ (sdpG1 P₁ Y_sdp)
  let N_mat := closedLoopMatrixN Y₁ V₁ G₂
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_mul_norm_sq_le_dotProduct_mulVec hsdp.posDef_steinLinearMap
  obtain ⟨C₁, hC₁_nonneg, hC₁_le⟩ :=
    exists_dotProduct_mulVec_le_mul_norm_mul_norm (Mᵀ * P₁⁻¹ * N_mat)
  obtain ⟨C₂, hC₂_nonneg, hC₂_le⟩ :=
    exists_dotProduct_mulVec_le_mul_norm_mul_norm (N_matᵀ * P₁⁻¹ * N_mat)
  have hε_pos : 0 < min (1 : ℝ) (c / (2 * (2 * C₁ + C₂ + 1))) := by
    refine lt_min zero_lt_one (div_pos hc_pos ?_)
    positivity
  have hev := hQ.2.eventually (Metric.ball_mem_nhds 0 hε_pos)
  filter_upwards [hev, self_mem_nhdsWithin] with z hz_ball hz_ne
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hratio_lt : ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ / ‖z‖ <
      min (1 : ℝ) (c / (2 * (2 * C₁ + C₂ + 1))) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hz_ball
    exact hz_ball
  have hq_le1 : ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ ≤ ‖z‖ := by
    have hlt1 : ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ / ‖z‖ < 1 :=
      hratio_lt.trans_le (min_le_left _ _)
    exact le_of_lt ((div_lt_one hnorm_pos).mp hlt1)
  have hq_le2 : ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ <
      (c / (2 * (2 * C₁ + C₂ + 1))) * ‖z‖ :=
    (div_lt_iff₀ hnorm_pos).mp (hratio_lt.trans_le (min_le_right _ _))
  rw [hsdp.sdpLyapunovDiff_eq_expansion Q z]
  have hlin : z ⬝ᵥ ((Mᵀ * P₁⁻¹ * M - P₁⁻¹) *ᵥ z) ≤ -(c * ‖z‖ ^ 2) := by
    have hstein : (Mᵀ * P₁⁻¹ * M - P₁⁻¹) *ᵥ z = -(steinLinearMap M P₁⁻¹ *ᵥ z) := by
      rw [steinLinearMap_apply, ← neg_sub, neg_mulVec]
    rw [hstein, dotProduct_neg, neg_le_neg_iff]
    exact hc_le z
  have hcross : 2 * (z ⬝ᵥ ((Mᵀ * P₁⁻¹ * N_mat) *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr))) ≤
      2 * C₁ * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ := by
    have h := (le_abs_self _).trans (hC₁_le z (Q (z ∘ Sum.inl) (z ∘ Sum.inr)))
    linarith
  have hquad : Q (z ∘ Sum.inl) (z ∘ Sum.inr) ⬝ᵥ
      ((N_matᵀ * P₁⁻¹ * N_mat) *ᵥ Q (z ∘ Sum.inl) (z ∘ Sum.inr)) ≤
      C₂ * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ := by
    have h := (le_abs_self _).trans
      (hC₂_le (Q (z ∘ Sum.inl) (z ∘ Sum.inr)) (Q (z ∘ Sum.inl) (z ∘ Sum.inr)))
    have hmul : C₂ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ ≤
        C₂ * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hq_le1 hC₂_nonneg
    exact h.trans hmul
  have hcomb : (2 * C₁ + C₂) * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ <
      (c / 2) * ‖z‖ ^ 2 := by
    have hle : (2 * C₁ + C₂) * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ ≤
        (2 * C₁ + C₂ + 1) * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ := by
      have hpos : 0 ≤ ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ := by positivity
      nlinarith
    have hlt : (2 * C₁ + C₂ + 1) * ‖z‖ * ‖Q (z ∘ Sum.inl) (z ∘ Sum.inr)‖ <
        (2 * C₁ + C₂ + 1) * ‖z‖ * ((c / (2 * (2 * C₁ + C₂ + 1))) * ‖z‖) := by
      refine mul_lt_mul_of_pos_left hq_le2 ?_
      positivity
    have heq : (2 * C₁ + C₂ + 1) * ‖z‖ * ((c / (2 * (2 * C₁ + C₂ + 1))) * ‖z‖) =
        (c / 2) * ‖z‖ ^ 2 := by
      have hden : 2 * C₁ + C₂ + 1 ≠ 0 := by positivity
      field_simp [hden]
    exact (hle.trans_lt hlt).trans_eq heq
  have hpos_c : 0 < (c / 2) * ‖z‖ ^ 2 := by positivity
  linarith

/-- **Proposition 1 (`\label{prop:approx}`, lines 846–905, dictionary closed-loop form `(13)`)**:
under the dataset matrix identity `(15)`, SDP feasibility `(18)`, and the vanishing nonlinearity
condition `(19)`, the feedback gain $\kappa$ in `(22)` renders the origin $(0, 0)$ a locally
asymptotically stable equilibrium of the closed-loop system `(13)`. -/
theorem prop_approx_dictClosedLoop_asymptoticallyStable {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    (U₀ : Fin T → ℝ)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hid : stackXY Y₁ V₁ =
      extendedA N * stackXY Y₀ V₀ + vecMulVec (extendedB1 N) U₀ +
        vecMulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α))
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    (hQ : HasVanishingNonlinearityAtOrigin Q) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (dictExtendedClosedLoopStep Q α (sdpGain U₀ P₁ Y_sdp G₂)) 0 := by
  have hfun : dictExtendedClosedLoopStep Q α (sdpGain U₀ P₁ Y_sdp G₂) =
      dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q := by
    ext z i
    rw [dataDependent_closedLoop_repr hid (hsdp.isRichDataFactorization U₀)]
    rfl
  rw [hfun]
  obtain ⟨hfix, hfderiv⟩ := hQ.hasFDerivAt_dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    hfix hfderiv hsdp.isSchurStable_closedLoopMatrixM

/-- **Proposition 1 (`\label{prop:approx}`, lines 846–905, actual closed-loop form `(19)`)**:
under Assumptions 1, 2, 3, SDP feasibility `(18)`, and condition `(19)`, on any subset
$S \subseteq \mathbb{R}^{2N}$ whose forward trajectories under the actual extended closed-loop
system `(19)` remain in `InExtendedDomain`, the origin $(0, 0)$ is locally asymptotically stable
relative to $S$. -/
theorem prop_approx_actualClosedLoop_asymptoticallyStableIn {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    (hx_mem : ∀ j : Fin T, x (j.1 : ℤ) ∈ 𝒳)
    (hu_mem : ∀ j : Fin T, ∀ i : Fin N, windowVec u (j.1 : ℤ) N i ∈ 𝒰)
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible (datasetY0 N T y) (datasetV0 N T u)
      (datasetY1 N T y) (datasetV1 N T u) (datasetQ0 T Q u y) P₁ Y_sdp G₂)
    (hQ : HasVanishingNonlinearityAtOrigin Q)
    {S : Set (Fin N ⊕ Fin N → ℝ)}
    (hS_dom : ∀ z ∈ S, ∀ k : ℕ,
      let zk := (actualExtendedClosedLoopStep f h 𝒳 Q
        (sdpGain (datasetU0 N T u) P₁ Y_sdp G₂))^[k] z
      InExtendedDomain f h 𝒳 𝒰 N (zk ∘ Sum.inl) (zk ∘ Sum.inr)) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (actualExtendedClosedLoopStep f h 𝒳 Q (sdpGain (datasetU0 N T u) P₁ Y_sdp G₂)) S 0 := by
  let κ := sdpGain (datasetU0 N T u) P₁ Y_sdp G₂
  let g_act := actualExtendedClosedLoopStep f h 𝒳 Q κ
  let g_dict := dictExtendedClosedLoopStep Q α κ
  have hid := datasetMatrices_identity huo hdict htraj hx_mem hu_mem
  have hstab := prop_approx_dictClosedLoop_asymptoticallyStable (datasetU0 N T u) hid hsdp hQ
  have hiter_eq : ∀ z ∈ S, ∀ k : ℕ, g_act^[k] z = g_dict^[k] z := by
    intro z hz k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep hdict (hS_dom z hz k)
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff] at hstab
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStableIn_iff]
  refine ⟨fun U hU ↦ ?_, ?_⟩
  · obtain ⟨V, hV, hVU⟩ := hstab.1 U hU
    exact ⟨V, hV, fun z hzS hzV k ↦ by rw [hiter_eq z hzS k]; exact hVU z hzV k⟩
  · obtain ⟨W, hW, hW_attr⟩ := hstab.2
    refine ⟨W, hW, fun z hzS hzW ↦ ?_⟩
    exact (hW_attr z hzW).congr fun n ↦ (hiter_eq z hzS n).symm

/-! ### 3. Region of Attraction and Corollary 1 (Section III.D) -/

/-- **Definition 1 (Region of Attraction, lines 952–962)**:
$\mathcal{A}_0 = \{x_0 \colon \lim_{k \to \infty} s_k(x_0) = 0\}$ where $s_k(x_0) = g^{[k]}(x_0)$
is the solution to $x^+ = g(x)$ at step $k \in \mathbb{N}$ from initial condition $x_0$. -/
def regionOfAttraction {X : Type*} [TopologicalSpace X] [Zero X] (g : X → X) : Set X :=
  {x₀ : X | Tendsto (fun k : ℕ ↦ g^[k] x₀) atTop (𝓝 0)}

/-- Definitional unfolding of `regionOfAttraction`. -/
theorem regionOfAttraction_def {X : Type*} [TopologicalSpace X] [Zero X] (g : X → X) :
    regionOfAttraction g = {x₀ : X | Tendsto (fun k : ℕ ↦ g^[k] x₀) atTop (𝓝 0)} := rfl

@[simp, grind =]
lemma mem_regionOfAttraction_iff {X : Type*} [TopologicalSpace X] [Zero X]
    {g : X → X} {x₀ : X} :
    x₀ ∈ regionOfAttraction g ↔ Tendsto (fun k : ℕ ↦ g^[k] x₀) atTop (𝓝 0) := Iff.rfl

/-- **Definition 2 (Positively Invariant Set, lines 964–967)**:
equivalence between one-step positive invariance `Dynamics.IsPositiveInvariantSet g Set.univ ℳ`
and multi-step trajectory invariance $s_k(\mathcal{M}) \subseteq \mathcal{M}$ for all $k \ge 0$. -/
theorem isPositiveInvariantSet_univ_iff_mapsTo_iterate {X : Type*}
    (g : X → X) (ℳ : Set X) :
    Dynamics.IsPositiveInvariantSet g Set.univ ℳ ↔
      ∀ k : ℕ, g^[k] '' ℳ ⊆ ℳ := by
  rw [Dynamics.isPositiveInvariantSet_iff]
  simp only [Set.subset_univ, true_and, Set.image_subset_iff]
  constructor
  · intro h1 k x hx
    induction k with
    | zero => exact hx
    | succ k ih =>
      change g^[k + 1] x ∈ ℳ
      rw [Function.iterate_succ_apply']
      exact h1 _ ih
  · intro hk x hx
    simpa using hk 1 hx

/-- Strict Lyapunov decrease region
$\mathcal{V} := \{(w, \xi) \colon \mathcal{W}(w, \xi) < 0\}$ defined in Corollary 1 (line 1001). -/
def lyapunovDecreaseSet {N m T : ℕ}
    (Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ)
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ)
    (G₂ : Matrix (Fin T) (Fin m) ℝ)
    (Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)) :
    Set (Fin N ⊕ Fin N → ℝ) :=
  {z | sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q z < 0}

@[simp, grind =]
lemma mem_lyapunovDecreaseSet_iff {N m T : ℕ}
    {Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {z : Fin N ⊕ Fin N → ℝ} :
    z ∈ lyapunovDecreaseSet Y₁ V₁ P₁ Y_sdp G₂ Q ↔
      sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q z < 0 := Iff.rfl

/-- Lyapunov sublevel set
$\mathcal{R}_\gamma := \{(w, \xi) \colon V(w, \xi) \le \gamma\}$ defined in Corollary 1
(line 1001). -/
def lyapunovSublevelSet {N : ℕ}
    (P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (γ : ℝ) :
    Set (Fin N ⊕ Fin N → ℝ) :=
  {z | sdpLyapunovV P₁ z ≤ γ}

@[simp, grind =]
lemma mem_lyapunovSublevelSet_iff {N : ℕ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} {γ : ℝ}
    {z : Fin N ⊕ Fin N → ℝ} :
    z ∈ lyapunovSublevelSet P₁ γ ↔ sdpLyapunovV P₁ z ≤ γ := Iff.rfl

/-- Under SDP feasibility, every Lyapunov sublevel set $\mathcal{R}_\gamma$ is compact. -/
theorem IsSDPFeasible.isCompact_lyapunovSublevelSet {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂) (γ : ℝ) :
    IsCompact (lyapunovSublevelSet P₁ γ) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_dotProduct_mulVec hsdp.posDef_inv_P1
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_sdpLyapunovV P₁) continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (max γ 0 / c), fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖z‖ ^ 2 ≤ max γ 0 / c := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (hc_le z).trans (hz.trans (le_max_left γ 0))
  rw [← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt hsq

/-- Under SDP feasibility and condition `(19)` (`HasVanishingNonlinearityAtOrigin Q`), there exists
$\gamma > 0$ such that $\mathcal{R}_\gamma \in \mathcal{N}(0)$ and
$\mathcal{R}_\gamma \subseteq \mathcal{V} \cup \{0\}$. -/
theorem IsSDPFeasible.exists_pos_lyapunovSublevelSet_subset_decreaseSet {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    (hQ : HasVanishingNonlinearityAtOrigin Q) :
    ∃ γ > 0,
      lyapunovSublevelSet P₁ γ ∈ 𝓝 (0 : Fin N ⊕ Fin N → ℝ) ∧
        lyapunovSublevelSet P₁ γ ⊆
          lyapunovDecreaseSet Y₁ V₁ P₁ Y_sdp G₂ Q ∪ {0} := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_dotProduct_mulVec hsdp.posDef_inv_P1
  have hev := hsdp.eventually_sdpLyapunovDiff_lt_zero hQ
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let γ := (c / 2) * r ^ 2
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, ?_, fun z hz ↦ ?_⟩
  · have hcont := (continuous_sdpLyapunovV P₁).tendsto 0
    rw [sdpLyapunovV_zero] at hcont
    exact hcont (Iic_mem_nhds hγ_pos)
  · by_cases hz0 : z = 0
    · exact Or.inr hz0
    · refine Or.inl (hr_ball z ?_ hz0)
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖z‖ ^ 2 < r ^ 2 := by
        have h1 : c * ‖z‖ ^ 2 ≤ (c / 2) * r ^ 2 := (hc_le z).trans hz
        have h2 : (c / 2) * r ^ 2 < c * r ^ 2 := by
          have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
          nlinarith
        exact (mul_lt_mul_iff_right₀ hc_pos).mp (h1.trans_lt h2)
      exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hr_pos) hsq

/-- **Corollary 1 (`\label{corol1}`, lines 998–1005, dictionary closed-loop system `(13)`)**:
in the setting of Proposition 1, any sublevel set
$\mathcal{R}_\gamma = \{(w, \xi) \colon V(w, \xi) \le \gamma\}$ contained in
$\mathcal{V} \cup \{0\}$ is positively invariant for the closed-loop system `(13)` and is
contained in its Region of Attraction $\mathcal{A}_0$. -/
theorem corol1_dictClosedLoop_positiveInvariant_and_roa {N m T : ℕ}
    {Y₀ V₀ Y₁ V₁ : Matrix (Fin N) (Fin T) ℝ} {Q₀ : Matrix (Fin m) (Fin T) ℝ}
    (U₀ : Fin T → ℝ)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hQ_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ Q p.1 p.2))
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hid : stackXY Y₁ V₁ =
      extendedA N * stackXY Y₀ V₀ + vecMulVec (extendedB1 N) U₀ +
        vecMulVec (extendedB2 N) ((stackZ0 Y₀ V₀ Q₀)ᵀ *ᵥ α))
    (hsdp : IsSDPFeasible Y₀ V₀ Y₁ V₁ Q₀ P₁ Y_sdp G₂)
    (hQ0 : Q 0 0 = 0)
    {γ : ℝ}
    (hsub : lyapunovSublevelSet P₁ γ ⊆
      lyapunovDecreaseSet Y₁ V₁ P₁ Y_sdp G₂ Q ∪ {0}) :
    let g := dictExtendedClosedLoopStep Q α (sdpGain U₀ P₁ Y_sdp G₂)
    Dynamics.IsPositiveInvariantSet g Set.univ (lyapunovSublevelSet P₁ γ) ∧
      lyapunovSublevelSet P₁ γ ⊆ regionOfAttraction g := by
  intro g
  have hg_eq : g = dataDrivenClosedLoopStep Y₁ V₁ P₁ Y_sdp G₂ Q := by
    ext z i
    dsimp [g]
    rw [dataDependent_closedLoop_repr hid (hsdp.isRichDataFactorization U₀)]
    rfl
  have hg0 : g 0 = 0 := by
    have hzero : Q ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inl)
        ((0 : Fin N ⊕ Fin N → ℝ) ∘ Sum.inr) = 0 := hQ0
    rw [hg_eq, dataDrivenClosedLoopStep, hzero, mulVec_zero, mulVec_zero, add_zero]
  have hstep_le : ∀ z ∈ lyapunovSublevelSet P₁ γ, sdpLyapunovV P₁ (g z) ≤ sdpLyapunovV P₁ z := by
    intro z hz
    rcases hsub hz with hlt | rfl
    · rw [hg_eq]
      exact le_of_lt (sub_neg.mp hlt)
    · rw [hg0]
  have hinv : Dynamics.IsPositiveInvariantSet g Set.univ (lyapunovSublevelSet P₁ γ) := by
    rw [Dynamics.isPositiveInvariantSet_iff]
    refine ⟨Set.subset_univ _, fun z hz ↦ (hstep_le z hz).trans hz⟩
  refine ⟨hinv, fun z₀ hz₀ ↦ ?_⟩
  rw [mem_regionOfAttraction_iff]
  have horb_mem : ∀ k : ℕ, g^[k] z₀ ∈ lyapunovSublevelSet P₁ γ := by
    intro k
    induction k with
    | zero => exact hz₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hinv.2 _ ih
  have hV_anti : Antitone (fun k : ℕ ↦ sdpLyapunovV P₁ (g^[k] z₀)) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [Function.iterate_succ_apply']
      exact hstep_le _ (horb_mem k)
  have hV_bdd : BddBelow (Set.range fun k : ℕ ↦ sdpLyapunovV P₁ (g^[k] z₀)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hsdp.sdpLyapunovV_nonneg _⟩
  have hV_tendsto := tendsto_atTop_ciInf hV_anti hV_bdd
  have hW_tendsto : Tendsto
      (fun k : ℕ ↦ sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q (g^[k] z₀)) atTop (𝓝 0) := by
    have hsucc : Tendsto (fun k : ℕ ↦ sdpLyapunovV P₁ (g^[k + 1] z₀)) atTop
        (𝓝 (⨅ k, sdpLyapunovV P₁ (g^[k] z₀))) :=
      (tendsto_add_atTop_iff_nat 1).mpr hV_tendsto
    have hsub_lim := hsucc.sub hV_tendsto
    rw [sub_self] at hsub_lim
    refine hsub_lim.congr fun k ↦ ?_
    rw [Function.iterate_succ_apply', hg_eq, sdpLyapunovDiff_def]
  have hcompact := hsdp.isCompact_lyapunovSublevelSet γ
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall horb_mem) fun zstar hzstar hcl ↦ ?_
  have hcl_W : MapClusterPt (sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q zstar) atTop
      (fun k : ℕ ↦ sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q (g^[k] z₀)) :=
    hcl.continuousAt_comp (continuous_sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ hQ_cont).continuousAt
  have hcl_zero : ClusterPt (sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q zstar) (𝓝 0) :=
    hcl_W.clusterPt.mono hW_tendsto
  have hW_zero : sdpLyapunovDiff Y₁ V₁ P₁ Y_sdp G₂ Q zstar = 0 := by
    by_contra hne
    exact clusterPt_iff_not_disjoint.mp hcl_zero (disjoint_nhds_nhds.mpr hne)
  rcases hsub hzstar with hlt | hz0
  · exact False.elim ((ne_of_lt hlt) hW_zero)
  · exact hz0

/-- **Corollary 1 (`\label{corol1}`, lines 998–1005, actual extended closed-loop system `(19)`)**:
under Assumptions 1, 2, 3 and SDP feasibility, any sublevel set
$\mathcal{R}_\gamma \subseteq \mathcal{V} \cup \{0\}$ lying in the extended domain
`InExtendedDomain` (Footnote 1, line 999) is positively invariant for the actual extended
closed-loop system `(19)` and is contained in its Region of Attraction $\mathcal{A}_0$. -/
theorem corol1_actualClosedLoop_positiveInvariant_and_roa {n N m T : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {h : (Fin n → ℝ) → ℝ}
    {𝒳 : Set (Fin n → ℝ)} {𝒰 : Set ℝ}
    (huo : IsUniformlyObservableOn f h 𝒳 𝒰 N)
    {Q : (Fin N → ℝ) → (Fin N → ℝ) → (Fin m → ℝ)}
    {α : (Fin N ⊕ Fin N) ⊕ Fin m → ℝ}
    (hdict : IsDictionarySpanOn f h 𝒳 𝒰 Q α)
    {x : ℤ → (Fin n → ℝ)} {u y : ℤ → ℝ}
    (htraj : IsSystemTrajectory f h x u y)
    (hx_mem : ∀ j : Fin T, x (j.1 : ℤ) ∈ 𝒳)
    (hu_mem : ∀ j : Fin T, ∀ i : Fin N, windowVec u (j.1 : ℤ) N i ∈ 𝒰)
    {P₁ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    {Y_sdp : Matrix (Fin T) (Fin N ⊕ Fin N) ℝ}
    {G₂ : Matrix (Fin T) (Fin m) ℝ}
    (hsdp : IsSDPFeasible (datasetY0 N T y) (datasetV0 N T u)
      (datasetY1 N T y) (datasetV1 N T u) (datasetQ0 T Q u y) P₁ Y_sdp G₂)
    (hQ0 : Q 0 0 = 0)
    {γ : ℝ}
    (hsub : lyapunovSublevelSet P₁ γ ⊆
      lyapunovDecreaseSet (datasetY1 N T y) (datasetV1 N T u) P₁ Y_sdp G₂ Q ∪ {0})
    (hdom : ∀ z ∈ lyapunovSublevelSet P₁ γ,
      InExtendedDomain f h 𝒳 𝒰 N (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    let g_act := actualExtendedClosedLoopStep f h 𝒳 Q (sdpGain (datasetU0 N T u) P₁ Y_sdp G₂)
    Dynamics.IsPositiveInvariantSet g_act Set.univ (lyapunovSublevelSet P₁ γ) ∧
      lyapunovSublevelSet P₁ γ ⊆ regionOfAttraction g_act := by
  intro g_act
  let κ := sdpGain (datasetU0 N T u) P₁ Y_sdp G₂
  let g_dict := dictExtendedClosedLoopStep Q α κ
  have hid := datasetMatrices_identity huo hdict htraj hx_mem hu_mem
  obtain ⟨hinv_dict, hroa_dict⟩ :=
    corol1_dictClosedLoop_positiveInvariant_and_roa (datasetU0 N T u) hdict.1 hid hsdp hQ0 hsub
  have hact_eq : ∀ z ∈ lyapunovSublevelSet P₁ γ, g_act z = g_dict z := fun z hz ↦
    actualExtendedClosedLoopStep_eq_dictExtendedClosedLoopStep hdict (hdom z hz)
  have hinv_act : Dynamics.IsPositiveInvariantSet g_act Set.univ (lyapunovSublevelSet P₁ γ) := by
    rw [Dynamics.isPositiveInvariantSet_iff]
    refine ⟨Set.subset_univ _, fun z hz ↦ ?_⟩
    rw [hact_eq z hz]
    exact hinv_dict.2 z hz
  refine ⟨hinv_act, fun z₀ hz₀ ↦ ?_⟩
  rw [mem_regionOfAttraction_iff]
  have hiter_eq : ∀ k : ℕ, g_act^[k] z₀ = g_dict^[k] z₀ ∧
      g_dict^[k] z₀ ∈ lyapunovSublevelSet P₁ γ := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hz₀⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hact_eq _ ih.2]
      · rw [Function.iterate_succ_apply']
        exact hinv_dict.2 _ ih.2
  have hlim := mem_regionOfAttraction_iff.mp (hroa_dict hz₀)
  exact hlim.congr fun k ↦ (hiter_eq k).1.symm

end Papers.arxiv_2309_09208
