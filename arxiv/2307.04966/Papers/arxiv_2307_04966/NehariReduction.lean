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
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Optimization.Conic.SProcedure
public import Papers.arxiv_2307_04966.RegretSpectralNorm
public import Papers.arxiv_2307_04966.UnitaryReduction

import Mathlib.Tactic.Abel

/-!
# Level-1 Suboptimal Nehari Reduction (`thm::ROMF`, Parts 2–4)

Formalizes Lemma IV.2 (`thm::ROMF`, Parts 2–4, `main.tex:362–384`) and the Nehari auxiliary matrix
$H_\gamma$ (`main.tex:427`) of `arXiv:2307.04966v1`:
- `nehariGramM` ($\gamma^{-1} I + \gamma^{-2} P^T P$), `nehariFactorM` ($M_\gamma$, block
  lower-triangular inner Cholesky factor), `causalPart`, `strictAnticausalPart`
- `nehariWGamma` ($W_\gamma = M_\gamma W$), `nehariWPlus` ($W_{+,\gamma}$), `nehariWMinus`
  ($W_{-,\gamma}$), `nehariH` ($H_\gamma = M_\gamma^{-1} W_{+,\gamma} - W$), `nehariY` ($Y$), and
  `youlaOfNehari` ($E = T^{-1/2} M_\gamma^{-1} (Y + W_{+,\gamma}) U^{-1/2}$, `eq::Enew`).
- Causality bijection `isCausalController_nehariY_iff` and `isCausalController_youlaOfNehari_iff`
  (`thm::ROMF` Part 3).
- Exact strict Nehari characterization `posDef_gamma_sub_transformedRegretMat_iff` (`thm::ROMF`
  Part 2, `eq::nehari`) and strict LMI equivalence `posDef_nehariContractionLmi_iff` (`eq. (447)`).
- Boundary counterexample `nehari_boundary_norm_eq_one_counterexample` documenting the strict vs.
  non-strict inequality discrepancy between `eq::nehari` (`main.tex:365, 404, 421`) and `eq. (447)`
  (`main.tex:447`).

## Main declarations

- `nehariGramM`, `nehariGramM_posDef`, `nehariFactorM`, `causalPart`, `strictAnticausalPart`
- `nehariWGamma`, `nehariWPlus`, `nehariWMinus`, `nehariH`, `nehariY`, `youlaOfNehari`,
  `nehariContractionLmi`
- `youlaOfNehari_nehariY`, `nehariY_youlaOfNehari`, `nehariZ_youlaOfNehari_eq`,
  `isCausalController_nehariY_iff`, `isCausalController_youlaOfNehari_iff`
- `posDef_gamma_sub_transformedRegretMat_iff`, `posDef_nehariContractionLmi_iff`,
  `nehari_boundary_norm_eq_one_counterexample`

## Source correspondence

- `main.tex:362–384` (Lemma IV.2, `thm::ROMF`, Parts 2–4, `eq::nehari`, `eq::Mgamma`, `eq::Enew`):
  `nehariGramM`, `nehariFactorM`, `nehariWGamma`, `nehariWPlus`, `nehariWMinus`, `nehariY`,
  `youlaOfNehari`, `youlaOfNehari_nehariY`, `nehariY_youlaOfNehari`,
  `isCausalController_nehariY_iff`, `isCausalController_youlaOfNehari_iff`,
  `strictAnticausalPart_apply_of_le`, `posDef_gamma_sub_transformedRegretMat_iff`.
- `main.tex:427, 445, 447`: `nehariH`, `nehariZ_youlaOfNehari_eq`, `nehariContractionLmi`,
  `posDef_nehariContractionLmi_iff`.

## Formalization notes

- `main.tex:365, 404, 421`: `eq::nehari` writes $\gamma I - \bar{\mathcal{C}}_K \succ 0
  \Leftrightarrow \|Y - W_{-,\gamma}\|_2 \le 1$, whereas strict positive definiteness requires
  strict contraction $\|Y - W_{-,\gamma}\|_2 < 1$ (matching the strict LMI
  $\begin{bmatrix} I & (Y - W_{-,\gamma})^T \\ Y - W_{-,\gamma} & I \end{bmatrix} \succ 0$ in
  Theorem IV.3 `eq::finalpb`, `main.tex:447`). `nehari_boundary_norm_eq_one_counterexample` proves
  that at $\|Y - W_{-,\gamma}\|_2 = 1$, $\gamma I - \bar{\mathcal{C}}_K$ is singular and fails
  $\succ 0$.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Causal / Strictly Anticausal Decomposition and $M_\gamma$ (`eq::Mgamma`–`eq::Enew`) -/

section NehariDefinitions

variable {N n m p : ℕ}

/-- Causal (block lower-triangular, $\tau \le t$) part of a block matrix. -/
def causalPart (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ ≤ t then A (t, i) (τ, j) else 0

/-- Strictly anticausal (strictly block upper-triangular, $t < \tau$) part of a block matrix. -/
def strictAnticausalPart (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t < τ then A (t, i) (τ, j) else 0

theorem causalPart_def (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    causalPart A = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if τ ≤ t then A (t, i) (τ, j) else 0 := rfl

theorem strictAnticausalPart_def (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    strictAnticausalPart A = Matrix.of fun ⟨t, i⟩ ⟨τ, j⟩ ↦ if t < τ then A (t, i) (τ, j) else 0 :=
  rfl

@[simp]
theorem causalPart_zero :
    causalPart (0 : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) = 0 := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  simp [causalPart]

@[simp]
theorem strictAnticausalPart_zero :
    strictAnticausalPart (0 : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) = 0 := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  simp [strictAnticausalPart]

/-- Every block matrix decomposes into the sum of its causal and strictly anticausal parts. -/
theorem causalPart_add_strictAnticausalPart
    (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    causalPart A + strictAnticausalPart A = A := by
  ext ⟨t, i⟩ ⟨τ, j⟩
  simp only [causalPart, strictAnticausalPart, Matrix.add_apply, Matrix.of_apply]
  by_cases h : τ ≤ t
  · have hnot : ¬ t < τ := not_lt.mpr h
    simp [h, hnot]
  · have hlt : t < τ := lt_of_not_ge h
    simp [h, hlt]

/-- The causal projection `causalPart A` is block lower-triangular. -/
theorem isBlockLowerTriangular_causalPart
    (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (causalPart A).IsBlockLowerTriangular := by
  intro t τ i j hlt
  have hnot : ¬ τ ≤ t := not_le.mpr hlt
  simp [causalPart, hnot]

/-- The causal projection `causalPart A` satisfies `IsCausalController`. -/
theorem isCausalController_causalPart
    (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    IsCausalController (causalPart A) :=
  isBlockLowerTriangular_causalPart A

/-- The strictly anticausal projection `strictAnticausalPart A` vanishes on all causal blocks
$\tau \le t$. -/
theorem strictAnticausalPart_apply_of_le
    (A : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) {t τ : Fin N} (i : Fin m) (j : Fin p)
    (hle : τ ≤ t) :
    strictAnticausalPart A (t, i) (τ, j) = 0 := by
  have hnot : ¬ t < τ := not_lt.mpr hle
  simp [strictAnticausalPart, hnot]

/-- Gram matrix $\gamma^{-1} I + \gamma^{-2} P^T P$ (`eq. (369)`). -/
def nehariGramM (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) (γ : ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  γ⁻¹ • (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) +
    (γ ^ 2)⁻¹ • ((nehariP F G L)ᵀ * nehariP F G L)

theorem nehariGramM_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) (γ : ℝ) :
    nehariGramM F G L γ =
      γ⁻¹ • (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) +
        (γ ^ 2)⁻¹ • ((nehariP F G L)ᵀ * nehariP F G L) := rfl

/-- For $\gamma > 0$, the Gram matrix $\gamma^{-1} I + \gamma^{-2} P^T P$ is positive definite. -/
theorem nehariGramM_posDef (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (nehariGramM F G L γ).PosDef := by
  have h1 : (γ⁻¹ • (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hγ)
  have hpsd : ((nehariP F G L)ᵀ * nehariP F G L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (nehariP F G L)
  exact h1.add_posSemidef (hpsd.smul (inv_nonneg.mpr (sq_nonneg γ)))

/-- Block lower-triangular inner Cholesky factor
$M_\gamma = (\gamma^{-1} I + \gamma^{-2} P^T P)^{1/2}$ satisfying
$M_\gamma^T M_\gamma = \gamma^{-1} I + \gamma^{-2} P^T P$ (`eq::Mgamma`). -/
def nehariFactorM (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  blockInnerFactor (nehariGramM_posDef F G L hγ)

theorem nehariFactorM_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nehariFactorM F G L hγ = blockInnerFactor (nehariGramM_posDef F G L hγ) := rfl

/-- Cholesky factorization identity $M_\gamma^T M_\gamma = \gamma^{-1} I + \gamma^{-2} P^T P$. -/
theorem nehariFactorM_transpose_mul (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (nehariFactorM F G L hγ)ᵀ * nehariFactorM F G L hγ = nehariGramM F G L γ :=
  blockInnerFactor_transpose_mul (nehariGramM_posDef F G L hγ)

/-- The inner Cholesky factor $M_\gamma$ is invertible (`IsUnit`). -/
theorem isUnit_nehariFactorM (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (nehariFactorM F G L hγ) :=
  blockInnerFactor_isUnit (nehariGramM_posDef F G L hγ)

/-- The inner Cholesky factor $M_\gamma$ is block lower-triangular. -/
theorem nehariFactorM_isBlockLowerTriangular (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (nehariFactorM F G L hγ).IsBlockLowerTriangular :=
  blockInnerFactor_isBlockLowerTriangular (nehariGramM_posDef F G L hγ)

/-- The inverse $M_\gamma^{-1}$ is block lower-triangular. -/
theorem nehariFactorM_inv_isBlockLowerTriangular (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (nehariFactorM F G L hγ)⁻¹.IsBlockLowerTriangular :=
  blockInnerFactor_inv_isBlockLowerTriangular (nehariGramM_posDef F G L hγ)

/-- Scaled matrix $W_\gamma = M_\gamma W$ (`eq. (371)`). -/
def nehariWGamma (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  nehariFactorM F G L hγ * nehariW F G L

/-- Causal part $W_{+,\gamma}$ of $W_\gamma$ (`main.tex:374`). -/
def nehariWPlus (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  causalPart (nehariWGamma F G L hγ)

/-- Strictly anticausal part $W_{-,\gamma}$ of $W_\gamma$ (`main.tex:374`). -/
def nehariWMinus (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  strictAnticausalPart (nehariWGamma F G L hγ)

/-- Auxiliary matrix $H_\gamma = M_\gamma^{-1} W_{+,\gamma} - W$ (`eq. (427)`). -/
def nehariH (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  (nehariFactorM F G L hγ)⁻¹ * nehariWPlus F G L hγ - nehariW F G L

/-- Transformed Nehari variable $Y = M_\gamma T^{1/2} E U^{1/2} - W_{+,\gamma}$ (`eq. (372)`). -/
def nehariY (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  nehariFactorM F G L hγ * factorT F * E * factorU L - nehariWPlus F G L hγ

/-- Recovery of Youla parameter $E = T^{-1/2} M_\gamma^{-1} (Y + W_{+,\gamma}) U^{-1/2}$
(`eq::Enew`, `eq. (379)`). -/
def youlaOfNehari (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  (factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) * (factorU L)⁻¹

/-- Strict contraction LMI block matrix $\begin{bmatrix} I & (Y - W_{-,\gamma})^T \\
Y - W_{-,\gamma} & I \end{bmatrix}$ appearing in `eq::finalpb` (`main.tex:447`). -/
def nehariContractionLmi (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix ((Fin N × Fin p) ⊕ (Fin N × Fin m)) ((Fin N × Fin p) ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)
    (Y - nehariWMinus F G L hγ)ᵀ (Y - nehariWMinus F G L hγ)
    (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)

theorem nehariWGamma_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nehariWGamma F G L hγ = nehariFactorM F G L hγ * nehariW F G L := rfl

theorem nehariWPlus_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nehariWPlus F G L hγ = causalPart (nehariWGamma F G L hγ) := rfl

theorem nehariWMinus_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nehariWMinus F G L hγ = strictAnticausalPart (nehariWGamma F G L hγ) := rfl

theorem nehariH_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    nehariH F G L hγ = (nehariFactorM F G L hγ)⁻¹ * nehariWPlus F G L hγ - nehariW F G L := rfl

theorem nehariY_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariY F G L hγ E =
      nehariFactorM F G L hγ * factorT F * E * factorU L - nehariWPlus F G L hγ := rfl

theorem youlaOfNehari_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    youlaOfNehari F G L hγ Y =
      (factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) * (factorU L)⁻¹ :=
  rfl

theorem nehariContractionLmi_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariContractionLmi F G L hγ Y =
      Matrix.fromBlocks (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)
        (Y - nehariWMinus F G L hγ)ᵀ (Y - nehariWMinus F G L hγ)
        (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) := rfl

end NehariDefinitions

/-! ### Lemma IV.2 (`thm::ROMF`) Part 3: Causality Bijection and Residual Substitution -/

section NehariBijection

variable {N n m p : ℕ}

/-- Key algebraic identity: $M_\gamma Z(E) = Y(E) - W_{-,\gamma}$. -/
theorem nehariFactorM_mul_nehariZ (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariFactorM F G L hγ * nehariZ F G L E =
      nehariY F G L hγ E - nehariWMinus F G L hγ := by
  have hsplit : nehariWGamma F G L hγ = nehariWPlus F G L hγ + nehariWMinus F G L hγ :=
    (causalPart_add_strictAnticausalPart (nehariWGamma F G L hγ)).symm
  rw [nehariZ_def, Matrix.mul_sub, ← nehariWGamma_def F G L hγ, hsplit, nehariY_def]
  simp only [Matrix.mul_assoc]
  abel

/-- Left inverse `youlaOfNehari (nehariY E) = E` (`eq::Enew`). -/
theorem youlaOfNehari_nehariY (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    youlaOfNehari F G L hγ (nehariY F G L hγ E) = E := by
  have hdetT : IsUnit (factorT F).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT F)
  have hdetM : IsUnit (nehariFactorM F G L hγ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nehariFactorM F G L hγ)
  have hdetU : IsUnit (factorU L).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU L)
  rw [youlaOfNehari_def, nehariY_def, sub_add_cancel]
  calc (factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ *
        (nehariFactorM F G L hγ * factorT F * E * factorU L) * (factorU L)⁻¹
      = (factorT F)⁻¹ * ((nehariFactorM F G L hγ)⁻¹ * nehariFactorM F G L hγ) *
          factorT F * E * (factorU L * (factorU L)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = ((factorT F)⁻¹ * factorT F) * E := by
          rw [Matrix.nonsing_inv_mul _ hdetM, Matrix.mul_nonsing_inv _ hdetU,
            Matrix.mul_one, Matrix.mul_one]
    _ = E := by rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]

/-- Right inverse `nehariY (youlaOfNehari Y) = Y`. -/
theorem nehariY_youlaOfNehari (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariY F G L hγ (youlaOfNehari F G L hγ Y) = Y := by
  have hdetT : IsUnit (factorT F).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT F)
  have hdetM : IsUnit (nehariFactorM F G L hγ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nehariFactorM F G L hγ)
  have hdetU : IsUnit (factorU L).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU L)
  rw [nehariY_def, youlaOfNehari_def]
  have hcancel : nehariFactorM F G L hγ * factorT F *
      ((factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) * (factorU L)⁻¹) *
      factorU L = Y + nehariWPlus F G L hγ := by
    calc nehariFactorM F G L hγ * factorT F *
          ((factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) *
            (factorU L)⁻¹) * factorU L
        = nehariFactorM F G L hγ * (factorT F * (factorT F)⁻¹) * (nehariFactorM F G L hγ)⁻¹ *
            (Y + nehariWPlus F G L hγ) * ((factorU L)⁻¹ * factorU L) := by
            simp only [Matrix.mul_assoc]
      _ = (nehariFactorM F G L hγ * (nehariFactorM F G L hγ)⁻¹) *
            (Y + nehariWPlus F G L hγ) := by
            rw [Matrix.mul_nonsing_inv _ hdetT, Matrix.nonsing_inv_mul _ hdetU,
              Matrix.mul_one, Matrix.mul_one]
      _ = Y + nehariWPlus F G L hγ := by
            rw [Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mul]
  rw [hcancel, add_sub_cancel_right]

/-- Substitution identity (`eq. (445)`): $Z(E(Y)) = M_\gamma^{-1} Y + H_\gamma$. -/
theorem nehariZ_youlaOfNehari_eq (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariZ F G L (youlaOfNehari F G L hγ Y) =
      (nehariFactorM F G L hγ)⁻¹ * Y + nehariH F G L hγ := by
  have hdetT : IsUnit (factorT F).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT F)
  have hdetU : IsUnit (factorU L).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU L)
  rw [nehariZ_def, youlaOfNehari_def, nehariH_def]
  have hcancel : factorT F *
      ((factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) * (factorU L)⁻¹) *
      factorU L = (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) := by
    calc factorT F *
          ((factorT F)⁻¹ * (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) *
            (factorU L)⁻¹) * factorU L
        = (factorT F * (factorT F)⁻¹) * (nehariFactorM F G L hγ)⁻¹ *
            (Y + nehariWPlus F G L hγ) * ((factorU L)⁻¹ * factorU L) := by
            simp only [Matrix.mul_assoc]
      _ = (nehariFactorM F G L hγ)⁻¹ * (Y + nehariWPlus F G L hγ) := by
            rw [Matrix.mul_nonsing_inv _ hdetT, Matrix.nonsing_inv_mul _ hdetU,
              Matrix.one_mul, Matrix.mul_one]
  rw [hcancel, Matrix.mul_add]
  abel

/-- Causality equivalence between $Y$ and $E$: `nehariY F G L hγ E` is causal iff `E` is causal. -/
theorem isCausalController_nehariY_iff (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    IsCausalController (nehariY F G L hγ E) ↔ IsCausalController E := by
  have hWplus : (nehariWPlus F G L hγ).IsBlockLowerTriangular :=
    isBlockLowerTriangular_causalPart (nehariWGamma F G L hγ)
  constructor
  · intro hY
    rw [← youlaOfNehari_nehariY F G L hγ E, youlaOfNehari_def, isCausalController_iff]
    exact (((factorT_inv_isBlockLowerTriangular F).mul
      (nehariFactorM_inv_isBlockLowerTriangular F G L hγ)).mul (hY.add hWplus)).mul
      (factorU_inv_isBlockLowerTriangular L)
  · intro hE
    rw [nehariY_def, isCausalController_iff, sub_eq_add_neg]
    exact ((((nehariFactorM_isBlockLowerTriangular F G L hγ).mul
      (factorT_isBlockLowerTriangular F)).mul hE).mul
      (factorU_isBlockLowerTriangular L)).add hWplus.neg

/-- Inverse causality equivalence: `youlaOfNehari F G L hγ Y` is causal iff `Y` is causal. -/
theorem isCausalController_youlaOfNehari_iff (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    IsCausalController (youlaOfNehari F G L hγ Y) ↔ IsCausalController Y := by
  rw [← isCausalController_nehariY_iff F G L hγ (youlaOfNehari F G L hγ Y),
    nehariY_youlaOfNehari]

end NehariBijection

/-! ### Lemma IV.2 (`thm::ROMF`) Part 2: Strict Nehari Contraction Equivalence & Counterexample -/

section NehariContraction

variable {N n m p : ℕ}

open scoped Matrix.Norms.L2Operator in
private lemma posDef_one_sub_transpose_mul_self_iff_l2_opNorm_lt_one
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) :
    (1 - Aᵀ * A).PosDef ↔ ‖A‖ < 1 := by
  have hherm : (1 - Aᵀ * A).IsHermitian := by
    have hAt : Aᵀ * A = Aᴴ * A := by simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hAt]
    exact Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self A)
  have hquad (v : b → ℝ) :
      v ⬝ᵥ (1 - Aᵀ * A) *ᵥ v =
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ b)‖ ^ 2 -
          ‖A.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 := by
    let x : EuclideanSpace ℝ b := WithLp.toLp 2 v
    have h1 : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [dotProduct, sq]
    have h2 : x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp = ‖A.toEuclideanLin x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
      simp [Matrix.toLpLin_apply, dotProduct, sq]
    change x.ofLp ⬝ᵥ (1 - Aᵀ * A) *ᵥ x.ofLp = ‖x‖ ^ 2 - ‖A.toEuclideanLin x‖ ^ 2
    rw [sub_mulVec, one_mulVec, dotProduct_sub, h1, h2]
  by_cases hne : Nonempty b
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hlt ↦ ⟨hherm, fun v hv ↦ ?_⟩⟩
    · have hS_compact : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ b) 1) :=
        isCompact_sphere 0 1
      have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ b) 1).Nonempty := by
        obtain ⟨j₀⟩ := hne
        refine ⟨EuclideanSpace.single j₀ 1, ?_⟩
        simp [PiLp.norm_single]
      have hcont : Continuous fun x : EuclideanSpace ℝ b ↦ ‖A.toEuclideanLin x‖ :=
        continuous_norm.comp (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous
      obtain ⟨x₀, hx₀S, hx₀max⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
      have hx₀_norm : ‖x₀‖ = 1 := by simpa using hx₀S
      have hx₀_ne : x₀.ofLp ≠ 0 := by
        intro h0
        have : x₀ = 0 := by ext j; exact congrFun h0 j
        rw [this, norm_zero] at hx₀_norm
        norm_num at hx₀_norm
      have hqpos : 0 < x₀.ofLp ⬝ᵥ (1 - Aᵀ * A) *ᵥ x₀.ofLp := by
        simpa only [star_trivial] using hpos hx₀_ne
      rw [hquad x₀.ofLp] at hqpos
      have hx₀_lt : ‖A.toEuclideanLin x₀‖ < 1 := by
        have hsq : ‖A.toEuclideanLin x₀‖ ^ 2 < 1 ^ 2 := by
          change ‖A.toEuclideanLin (WithLp.toLp 2 x₀.ofLp)‖ ^ 2 < 1 ^ 2
          have hnorm_eq : ‖(WithLp.toLp 2 x₀.ofLp : EuclideanSpace ℝ b)‖ = 1 := hx₀_norm
          rw [hnorm_eq] at hqpos
          linarith
        exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      set c := max (1 / 2 : ℝ) ‖A.toEuclideanLin x₀‖
      have hc_nonneg : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
      have hc_lt_one : c < 1 := max_lt (by norm_num) hx₀_lt
      have hle_c : ‖A‖ ≤ c := by
        rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
          ContinuousLinearMap.opNorm_le_iff hc_nonneg]
        intro x
        change ‖A.toEuclideanLin x‖ ≤ c * ‖x‖
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : EuclideanSpace ℝ b := (‖x‖⁻¹ : ℝ) • x
          have huS : u ∈ Metric.sphere (0 : EuclideanSpace ℝ b) 1 := by
            simp [u, norm_smul, inv_mul_cancel₀ (ne_of_gt hxn)]
          have hu_le : ‖A.toEuclideanLin u‖ ≤ c :=
            (hx₀max huS).trans (le_max_right _ _)
          have hscale : A.toEuclideanLin x = ‖x‖ • A.toEuclideanLin u := by
            simp [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hxn)]
          rw [hscale, norm_smul, Real.norm_of_nonneg (le_of_lt hxn), mul_comm]
          exact mul_le_mul_of_nonneg_right hu_le (le_of_lt hxn)
      exact hle_c.trans_lt hc_lt_one
    · simp only [star_trivial]
      rw [hquad v]
      let x : EuclideanSpace ℝ b := WithLp.toLp 2 v
      have hx_ne : x ≠ 0 := by
        intro h0
        exact hv (funext fun j ↦ congrArg (fun y : EuclideanSpace ℝ b ↦ y.ofLp j) h0)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hle_op : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
        have hclm := ContinuousLinearMap.le_opNorm
          (LinearMap.toContinuousLinearMap A.toEuclideanLin) x
        rwa [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
      have hstrict : ‖A.toEuclideanLin x‖ < ‖x‖ :=
        hle_op.trans_lt ((mul_lt_iff_lt_one_left hx_pos).mpr hlt)
      have hsq : ‖A.toEuclideanLin x‖ ^ 2 < ‖x‖ ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hx_pos)).mpr hstrict
      linarith
  · have : IsEmpty b := not_nonempty_iff.mp hne
    have hpd : (1 - Aᵀ * A).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨hherm, fun v hv ↦ False.elim (hv (Subsingleton.elim _ _))⟩
    have hnorm0 : ‖A‖ = 0 := by
      rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
      have hzero : LinearMap.toContinuousLinearMap A.toEuclideanLin = 0 := by
        ext x i
        have hx : x = 0 := Subsingleton.elim _ _
        simp [hx]
      rw [hzero, norm_zero]
    simp [hpd, hnorm0]

private lemma posDef_fromBlocks_iff_of_posDef₁₁ {a b : Type*} [Fintype a] [DecidableEq a]
    [Finite b] {A : Matrix a a ℝ} (hA : A.PosDef) (B : Matrix a b ℝ) (D : Matrix b b ℝ) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have h := Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hA (-B) (-D)
  have hL : -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) = Matrix.fromBlocks A B Bᵀ D := by
    rw [Matrix.fromBlocks_neg, Matrix.transpose_neg]
    simp
  have hR : -(-D + (-B)ᵀ * A⁻¹ * (-B)) = D - Bᵀ * A⁻¹ * B := by
    simp [Matrix.transpose_neg, sub_eq_add_neg, add_comm]
  rwa [hL, hR] at h

private lemma posDef_fromBlocks_iff_of_posDef₂₂ {a b : Type*} [Finite a] [Fintype b]
    [DecidableEq b] (A : Matrix a a ℝ) (B : Matrix a b ℝ) {D : Matrix b b ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have h := Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD
  have hL : -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) = Matrix.fromBlocks A B Bᵀ D := by
    rw [Matrix.fromBlocks_neg, Matrix.transpose_neg]
    simp
  have hR : -(-A + (-B) * D⁻¹ * (-B)ᵀ) = A - B * D⁻¹ * Bᵀ := by
    simp [Matrix.transpose_neg, sub_eq_add_neg, add_comm]
  rwa [hL, hR] at h

open scoped Matrix.Norms.L2Operator in
/-- **Strict Nehari LMI equivalence (`eq. (447)`)**:
$\begin{bmatrix} I & (Y - W_{-,\gamma})^T \\ Y - W_{-,\gamma} & I \end{bmatrix} \succ 0
\iff \|Y - W_{-,\gamma}\|_2 < 1$. -/
theorem posDef_nehariContractionLmi_iff (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Y : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (nehariContractionLmi F G L hγ Y).PosDef ↔ ‖Y - nehariWMinus F G L hγ‖ < 1 := by
  set Δ := Y - nehariWMinus F G L hγ
  rw [nehariContractionLmi_def]
  have h := posDef_fromBlocks_iff_of_posDef₂₂
    (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) Δᵀ
    (Matrix.PosDef.one : (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ).PosDef)
  rw [Matrix.transpose_transpose, inv_one, Matrix.mul_one] at h
  change (Matrix.fromBlocks 1 Δᵀ Δ 1).PosDef ↔ ‖Δ‖ < 1
  rw [h]
  exact posDef_one_sub_transpose_mul_self_iff_l2_opNorm_lt_one Δ

open scoped Matrix.Norms.L2Operator in
/-- **Strict Nehari contraction equivalence (`eq::nehari`, repaired strict bound)**: for
$\gamma > 0$, $\gamma I - \bar{\mathcal{C}}_K \succ 0 \iff \|Y - W_{-,\gamma}\|_2 < 1$ where
$Y = \mathrm{nehariY}\,(E)$ and $E = \mathrm{youlaE}\,(J, K)$. -/
theorem posDef_gamma_sub_transformedRegretMat_iff
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) -
      transformedRegretMat F G J L K).PosDef ↔
      ‖nehariY F G L hγ (youlaE J K) - nehariWMinus F G L hγ‖ < 1 := by
  set E := youlaE J K
  set Z := nehariZ F G L E
  set P := nehariP F G L
  set Mγ := nehariFactorM F G L hγ
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hblock := gamma_sub_transformedRegretMat_eq_fromBlocks F G J L K γ
  dsimp only at hblock
  rw [hblock]
  have hA : (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have hBT : (-(Zᵀ * Pᵀ)) = (-(P * Z))ᵀ := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul]
  rw [hBT, posDef_fromBlocks_iff_of_posDef₁₁ hA (-(P * Z))
    (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - Zᵀ * Z)]
  have hinvA : (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ_ne, one_smul, Matrix.mul_one]
  have hschur : (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - Zᵀ * Z) -
      (-(P * Z))ᵀ * (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))⁻¹ * (-(P * Z)) =
      γ • ((1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) -
        (Mγ * Z)ᵀ * (Mγ * Z)) := by
    have hneg_prod : (-(P * Z))ᵀ * (γ⁻¹ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) *
        (-(P * Z)) = γ⁻¹ • (Zᵀ * (Pᵀ * P) * Z) := by
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg,
        Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hinvA, hneg_prod]
    have hMZ : (Mγ * Z)ᵀ * (Mγ * Z) =
        γ⁻¹ • (Zᵀ * Z) + (γ ^ 2)⁻¹ • (Zᵀ * (Pᵀ * P) * Z) := by
      calc (Mγ * Z)ᵀ * (Mγ * Z) = Zᵀ * (Mγᵀ * Mγ) * Z := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Zᵀ * (γ⁻¹ • 1 + (γ ^ 2)⁻¹ • (Pᵀ * P)) * Z := by
            rw [nehariFactorM_transpose_mul F G L hγ, nehariGramM_def]
        _ = γ⁻¹ • (Zᵀ * Z) + (γ ^ 2)⁻¹ • (Zᵀ * (Pᵀ * P) * Z) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
    have hγsq : γ * (γ ^ 2)⁻¹ = γ⁻¹ := by field_simp [hγ_ne]
    rw [hMZ, smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hγ_ne, hγsq, one_smul]
    abel
  rw [hschur]
  have hsmul_pd : (γ • ((1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) -
      (Mγ * Z)ᵀ * (Mγ * Z))).PosDef ↔
      ((1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - (Mγ * Z)ᵀ * (Mγ * Z)).PosDef := by
    constructor
    · intro h
      have h' := h.smul (inv_pos.mpr hγ)
      rwa [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul] at h'
    · exact fun h ↦ h.smul hγ
  rw [hsmul_pd, posDef_one_sub_transpose_mul_self_iff_l2_opNorm_lt_one,
    nehariFactorM_mul_nehariZ F G L hγ E]

open scoped Matrix.Norms.L2Operator in
/-- **Erratum counterexample (`main.tex:365, 404, 421`)**: on $N = 1, n = m = p = 1$ with
$F = G = J = L = 0$, $\gamma = 1$, and $K = 1$, $\|Y - W_{-,\gamma}\|_2 = 1$ holds with equality,
yet $\gamma I - \bar{\mathcal{C}}_K$ is singular and NOT positive definite. -/
theorem nehari_boundary_norm_eq_one_counterexample :
    let F : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let G : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let J : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let L : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let K : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    IsCausalController K ∧
      ‖nehariY F G L one_pos (youlaE J K) - nehariWMinus F G L one_pos‖ = 1 ∧
      ¬ ((1 : ℝ) • (1 : Matrix (JointIdx 1 1 1) (JointIdx 1 1 1) ℝ) -
          transformedRegretMat F G J L K).PosDef := by
  intro F G J L K
  have hK : IsCausalController K := Matrix.isBlockLowerTriangular_one
  have hE : youlaE J K = 1 := by
    simp [youlaE_def, J, K]
  have hT1 : factorT F = 1 := by
    have hgT : gramT F = 1 := by simp [gramT_def, F]
    have hcongr : factorT F = blockInnerFactor
        (Matrix.PosDef.one : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).PosDef) := by
      rw [factorT_def]
      generalize_proofs h1 h2
      revert h1 h2
      rw [hgT]
      intro _ _
      rfl
    exact hcongr.trans blockInnerFactor_one
  have hU1 : factorU L = 1 := by
    have hgU : gramU L = 1 := by simp [gramU_def, L]
    have hcongr : factorU L = blockOuterFactor
        (Matrix.PosDef.one : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).PosDef) := by
      rw [factorU_def]
      generalize_proofs h1 h2
      revert h1 h2
      rw [hgU]
      intro _ _
      rfl
    exact hcongr.trans blockOuterFactor_one
  have hM1 : nehariFactorM F G L one_pos = 1 := by
    have hP0 : nehariP F G L = 0 := by simp [nehariP_def, F]
    have hgM : nehariGramM F G L 1 = 1 := by simp [nehariGramM_def, hP0]
    have hcongr : nehariFactorM F G L one_pos = blockInnerFactor
        (Matrix.PosDef.one : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ).PosDef) := by
      rw [nehariFactorM]
      generalize_proofs h1 h2
      revert h1 h2
      rw [hgM]
      intro _ _
      rfl
    exact hcongr.trans blockInnerFactor_one
  have hW0 : nehariW F G L = 0 := by simp [nehariW_def, F]
  have hWG0 : nehariWGamma F G L one_pos = 0 := by simp [nehariWGamma_def, hW0]
  have hWp0 : nehariWPlus F G L one_pos = 0 := by simp [nehariWPlus_def, hWG0]
  have hWm0 : nehariWMinus F G L one_pos = 0 := by simp [nehariWMinus_def, hWG0]
  have hdiff : nehariY F G L one_pos (youlaE J K) - nehariWMinus F G L one_pos = 1 := by
    rw [nehariY_def, hM1, hT1, hE, hU1, hWp0, hWm0]
    simp
  have hnorm1 : ‖nehariY F G L one_pos (youlaE J K) - nehariWMinus F G L one_pos‖ = 1 := by
    rw [hdiff]
    exact Matrix.l2_opNorm_one
  have hnot_pd : ¬ ((1 : ℝ) • (1 : Matrix (JointIdx 1 1 1) (JointIdx 1 1 1) ℝ) -
      transformedRegretMat F G J L K).PosDef := by
    rw [posDef_gamma_sub_transformedRegretMat_iff F G J L K one_pos, hnorm1]
    exact lt_irrefl 1
  exact ⟨hK, hnorm1, hnot_pd⟩

end NehariContraction

end

end Papers.arxiv_2307_04966
