module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Rayas, Rajasekhar Anguluri, Jiajun
   Cheng, and Gautam Dasarathy, "Differential Analysis for Networks Obeying Conservation Laws",
   arXiv:2302.00002 (v1), https://arxiv.org/abs/2302.00002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2302_00002.SylvesterProximal

/-!
# Three-Block ADMM Algorithm, Subproblem Optimality, and Fixed-Point Characterization

This module formalizes the three-block alternating direction method of multipliers (ADMM)
augmented Lagrangian, primal and dual updates (bridging dual steps to `ADMM.admmDualUpdate`),
closed-form primal subproblem optimality and uniqueness, first-order subdifferential optimality of
`regDtraceObj`, and the exact fixed-point global optimality equivalence from Section 4
(`\label{sec: opt}`, lines 380–390) of Anirudh Rayas, Rajasekhar Anguluri, Jiajun Cheng, and
Gautam Dasarathy, *"Differential Analysis for Networks Obeying Conservation Laws"*
(`arXiv:2302.00002v1`).

## Main declarations

- `Papers.«arxiv-2302.00002».ADMMIterates` and
  `Papers.«arxiv-2302.00002».dtraceAugLagrangian`: iterate state `(Δ₁, Δ₂, Δ₃, Λ₁, Λ₂, Λ₃)` and
  three-block augmented Lagrangian.
- `Papers.«arxiv-2302.00002».admmUpdateΔ₁`, `Papers.«arxiv-2302.00002».admmUpdateΔ₂`,
  `Papers.«arxiv-2302.00002».admmUpdateΔ₃`, `Papers.«arxiv-2302.00002».admmStep`, and
  `Papers.«arxiv-2302.00002».admmStep_dual_eq_admmDualUpdate`: closed-form primal and dual updates
  and their vectorization bridge to `ADMM.admmDualUpdate`.
- `Papers.«arxiv-2302.00002».dtraceAugLagrangian_subproblem₁`,
  `Papers.«arxiv-2302.00002».dtraceAugLagrangian_subproblem₂`, and
  `Papers.«arxiv-2302.00002».dtraceAugLagrangian_subproblem₃`: exact global minimality and
  uniqueness of each primal ADMM update.
- `Papers.«arxiv-2302.00002».isMinOn_regDtraceObj_iff_subgrad` and
  `Papers.«arxiv-2302.00002».admmStep_fixedPoint_iff_globalMin`: variational optimality of
  `regDtraceObj` and exact equivalence between fixed points of `admmStep` and global minimizers of
  `regDtraceObj`.

## Source correspondence

- `Template.tex` (`arXiv:2302.00002v1`), Section 4
  (`\label{sec: opt}`, lines 380–390):
  - Augmented Lagrangian multipliers `Λ₁, Λ₂, Λ₃` and momentum parameter `ρ > 0` (line 380):
    `ADMMIterates`, `dtraceAugLagrangian`.
  - Primal updates `Δ₁^{k+1}, Δ₂^{k+1}, Δ₃^{k+1}` and dual updates `Λ₁^{k+1}, Λ₂^{k+1}, Λ₃^{k+1}`
    (lines 381–390): `admmUpdateΔ₁`, `admmUpdateΔ₂`, `admmUpdateΔ₃`, `admmStep`,
    `admmStep_dual_eq_admmDualUpdate`, `dtraceAugLagrangian_subproblem₁`,
    `dtraceAugLagrangian_subproblem₂`, `dtraceAugLagrangian_subproblem₃`,
    `admmStep_fixedPoint_iff_globalMin`.
-/

public section

namespace Papers.arxiv_2302_00002

open scoped BigOperators Kronecker Matrix MatrixOrder

section ADMMAlgorithm

private lemma isSymm_of_posSemidef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : A.IsSymm :=
  (Matrix.conjTranspose_eq_transpose_of_trivial A).symm.trans hA.isHermitian.eq

/-- Iterate state `(Δ₁, Δ₂, Δ₃, Λ₁, Λ₂, Λ₃)` for the three-block ADMM algorithm. -/
@[ext]
structure ADMMIterates (p : ℕ) where
  /-- First primal consensus block `Δ₁`. -/
  Δ₁ : Matrix (Fin p) (Fin p) ℝ
  /-- Second primal consensus block `Δ₂`. -/
  Δ₂ : Matrix (Fin p) (Fin p) ℝ
  /-- Third primal consensus block `Δ₃` (off-diagonal soft-thresholding block). -/
  Δ₃ : Matrix (Fin p) (Fin p) ℝ
  /-- Dual multiplier `Λ₁` paired with `Δ₃ - Δ₁`. -/
  Λ₁ : Matrix (Fin p) (Fin p) ℝ
  /-- Dual multiplier `Λ₂` paired with `Δ₂ - Δ₃`. -/
  Λ₂ : Matrix (Fin p) (Fin p) ℝ
  /-- Dual multiplier `Λ₃` paired with `Δ₁ - Δ₂`. -/
  Λ₃ : Matrix (Fin p) (Fin p) ℝ

/-- Three-block augmented Lagrangian for consensus D-trace minimization. -/
noncomputable def dtraceAugLagrangian {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam rho : ℝ)
    (Δ₁ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  consensusDtraceObj Psi₁ Psi₂ lam Δ₁ Δ₂ Δ₃ +
    Matrix.frobInner Λ₁ (Δ₃ - Δ₁) + Matrix.frobInner Λ₂ (Δ₂ - Δ₃) +
    Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
    (rho / 2) * Matrix.frobInner (Δ₃ - Δ₁) (Δ₃ - Δ₁) +
    (rho / 2) * Matrix.frobInner (Δ₂ - Δ₃) (Δ₂ - Δ₃) +
    (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂)

/-- Definitional formula for `dtraceAugLagrangian`. -/
theorem dtraceAugLagrangian_def {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam rho : ℝ)
    (Δ₁ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ : Matrix (Fin p) (Fin p) ℝ) :
    dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ =
      consensusDtraceObj Psi₁ Psi₂ lam Δ₁ Δ₂ Δ₃ +
        Matrix.frobInner Λ₁ (Δ₃ - Δ₁) + Matrix.frobInner Λ₂ (Δ₂ - Δ₃) +
        Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
        (rho / 2) * Matrix.frobInner (Δ₃ - Δ₁) (Δ₃ - Δ₁) +
        (rho / 2) * Matrix.frobInner (Δ₂ - Δ₃) (Δ₂ - Δ₃) +
        (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂) := by
  rfl

/-- Primal `Δ₁` ADMM update:
`Δ₁^{k+1} = G(Ψ₁, Ψ₂, 2ρ Δ₃^k + 2ρ Δ₂^k + Ψ₁ - Ψ₂ + 2Λ₁^k - 2Λ₃^k, 4ρ)`. -/
noncomputable def admmUpdateΔ₁ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (rho : ℝ) (st : ADMMIterates p) : Matrix (Fin p) (Fin p) ℝ :=
  sylvesterProdSolve hPsi₁ hPsi₂
    ((2 * rho) • st.Δ₃ + (2 * rho) • st.Δ₂ + (Psi₁ - Psi₂) +
      (2 : ℝ) • st.Λ₁ - (2 : ℝ) • st.Λ₃)
    (4 * rho)

/-- Definitional formula for `admmUpdateΔ₁`. -/
theorem admmUpdateΔ₁_def {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (rho : ℝ) (st : ADMMIterates p) :
    admmUpdateΔ₁ hPsi₁ hPsi₂ rho st =
      sylvesterProdSolve hPsi₁ hPsi₂
        ((2 * rho) • st.Δ₃ + (2 * rho) • st.Δ₂ + (Psi₁ - Psi₂) +
          (2 : ℝ) • st.Λ₁ - (2 : ℝ) • st.Λ₃)
        (4 * rho) := by
  rfl

/-- Primal `Δ₂` ADMM update:
`Δ₂^{k+1} = G(Ψ₂, Ψ₁, 2ρ Δ₃^k + 2ρ Δ₁^{k+1} + Ψ₁ - Ψ₂ + 2Λ₃^k - 2Λ₂^k, 4ρ)`. -/
noncomputable def admmUpdateΔ₂ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (rho : ℝ) (st : ADMMIterates p) (Δ₁' : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  sylvesterProdSolve hPsi₂ hPsi₁
    ((2 * rho) • st.Δ₃ + (2 * rho) • Δ₁' + (Psi₁ - Psi₂) +
      (2 : ℝ) • st.Λ₃ - (2 : ℝ) • st.Λ₂)
    (4 * rho)

/-- Definitional formula for `admmUpdateΔ₂`. -/
theorem admmUpdateΔ₂_def {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (rho : ℝ) (st : ADMMIterates p) (Δ₁' : Matrix (Fin p) (Fin p) ℝ) :
    admmUpdateΔ₂ hPsi₁ hPsi₂ rho st Δ₁' =
      sylvesterProdSolve hPsi₂ hPsi₁
        ((2 * rho) • st.Δ₃ + (2 * rho) • Δ₁' + (Psi₁ - Psi₂) +
          (2 : ℝ) • st.Λ₃ - (2 : ℝ) • st.Λ₂)
        (4 * rho) := by
  rfl

/-- Primal `Δ₃` ADMM update:
`Δ₃^{k+1} = S((ρ Δ₁^{k+1} + ρ Δ₂^{k+1} - Λ₁^k + Λ₂^k) / (2ρ), λ / (2ρ))`. -/
noncomputable def admmUpdateΔ₃ {p : ℕ} (lam rho : ℝ) (st : ADMMIterates p)
    (Δ₁' Δ₂' : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  proxOffDiagL1
    ((1 / (2 * rho)) • (rho • Δ₁' + rho • Δ₂' - st.Λ₁ + st.Λ₂))
    (lam / (2 * rho))

/-- Definitional formula for `admmUpdateΔ₃`. -/
theorem admmUpdateΔ₃_def {p : ℕ} (lam rho : ℝ) (st : ADMMIterates p)
    (Δ₁' Δ₂' : Matrix (Fin p) (Fin p) ℝ) :
    admmUpdateΔ₃ lam rho st Δ₁' Δ₂' =
      proxOffDiagL1
        ((1 / (2 * rho)) • (rho • Δ₁' + rho • Δ₂' - st.Λ₁ + st.Λ₂))
        (lam / (2 * rho)) := by
  rfl

/-- Single three-block ADMM iteration `(Δ₁^k, ..., Λ₃^k) ↦ (Δ₁^{k+1}, ..., Λ₃^{k+1})`. -/
noncomputable def admmStep {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (lam rho : ℝ) (st : ADMMIterates p) : ADMMIterates p :=
  let Δ₁' := admmUpdateΔ₁ hPsi₁ hPsi₂ rho st
  let Δ₂' := admmUpdateΔ₂ hPsi₁ hPsi₂ rho st Δ₁'
  let Δ₃' := admmUpdateΔ₃ lam rho st Δ₁' Δ₂'
  { Δ₁ := Δ₁'
    Δ₂ := Δ₂'
    Δ₃ := Δ₃'
    Λ₁ := st.Λ₁ + rho • (Δ₃' - Δ₁')
    Λ₂ := st.Λ₂ + rho • (Δ₂' - Δ₃')
    Λ₃ := st.Λ₃ + rho • (Δ₁' - Δ₂') }

/-- Definitional formula for `admmStep`. -/
theorem admmStep_def {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (lam rho : ℝ) (st : ADMMIterates p) :
    admmStep hPsi₁ hPsi₂ lam rho st =
      let Δ₁' := admmUpdateΔ₁ hPsi₁ hPsi₂ rho st
      let Δ₂' := admmUpdateΔ₂ hPsi₁ hPsi₂ rho st Δ₁'
      let Δ₃' := admmUpdateΔ₃ lam rho st Δ₁' Δ₂'
      { Δ₁ := Δ₁'
        Δ₂ := Δ₂'
        Δ₃ := Δ₃'
        Λ₁ := st.Λ₁ + rho • (Δ₃' - Δ₁')
        Λ₂ := st.Λ₂ + rho • (Δ₂' - Δ₃')
        Λ₃ := st.Λ₃ + rho • (Δ₁' - Δ₂') } := by
  rfl

/-- The ADMM dual updates in `admmStep` agree in vectorized form with `ADMM.admmDualUpdate`
on `EuclideanSpace ℝ (Fin p × Fin p)`. -/
theorem admmStep_dual_eq_admmDualUpdate {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsHermitian) (hPsi₂ : Psi₂.IsHermitian)
    (lam rho : ℝ) (st : ADMMIterates p) :
    let st' := admmStep hPsi₁ hPsi₂ lam rho st
    let e := (WithLp.equiv 2 (Fin p × Fin p → ℝ)).symm
    let idL := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p × Fin p))
    e st'.Λ₁.vec = ADMM.admmDualUpdate idL (-idL) 0 rho (e st'.Δ₃.vec) (e st'.Δ₁.vec)
        (e st.Λ₁.vec) ∧
      e st'.Λ₂.vec = ADMM.admmDualUpdate idL (-idL) 0 rho (e st'.Δ₂.vec) (e st'.Δ₃.vec)
        (e st.Λ₂.vec) ∧
      e st'.Λ₃.vec = ADMM.admmDualUpdate idL (-idL) 0 rho (e st'.Δ₁.vec) (e st'.Δ₂.vec)
        (e st.Λ₃.vec) := by
  dsimp only [admmStep]
  simp only [ADMM.admmDualUpdate_def, ContinuousLinearMap.id_apply,
    neg_apply, sub_zero, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩ <;> ext ij <;> simp

/-- Exact quadratic expansion of `dtraceAugLagrangian` in `Δ₁` around any matrix `Δ₁₀`. -/
theorem dtraceAugLagrangian_add_Δ₁ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (lam rho : ℝ)
    (Δ₁₀ E Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ : Matrix (Fin p) (Fin p) ℝ) :
    let R₁ := (2 * rho) • Δ₃ + (2 * rho) • Δ₂ + (Psi₁ - Psi₂) +
      (2 : ℝ) • Λ₁ - (2 : ℝ) • Λ₃
    dtraceAugLagrangian Psi₁ Psi₂ lam rho (Δ₁₀ + E) Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ =
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁₀ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ +
        (1 / 2 : ℝ) * Matrix.frobInner (Psi₁ * Δ₁₀ * Psi₂ + (4 * rho) • Δ₁₀ - R₁) E +
        (1 / 4 : ℝ) * Matrix.frobInner (Psi₁ * E * Psi₂) E +
        rho * Matrix.frobInner E E := by
  intro R₁
  have h1 : Matrix.frobInner Λ₁ (Δ₃ - (Δ₁₀ + E)) =
      Matrix.frobInner Λ₁ (Δ₃ - Δ₁₀) - Matrix.frobInner Λ₁ E := by
    rw [show Δ₃ - (Δ₁₀ + E) = (Δ₃ - Δ₁₀) - E by abel, Matrix.frobInner_sub_right]
  have h3 : Matrix.frobInner Λ₃ ((Δ₁₀ + E) - Δ₂) =
      Matrix.frobInner Λ₃ (Δ₁₀ - Δ₂) + Matrix.frobInner Λ₃ E := by
    rw [show (Δ₁₀ + E) - Δ₂ = (Δ₁₀ - Δ₂) + E by abel, Matrix.frobInner_add_right]
  have hn1 : Matrix.frobInner (Δ₃ - (Δ₁₀ + E)) (Δ₃ - (Δ₁₀ + E)) =
      Matrix.frobInner (Δ₃ - Δ₁₀) (Δ₃ - Δ₁₀) - 2 * Matrix.frobInner (Δ₃ - Δ₁₀) E +
        Matrix.frobInner E E := by
    rw [show Δ₃ - (Δ₁₀ + E) = (Δ₃ - Δ₁₀) - E by abel, frobInner_sub_self]
  have hn3 : Matrix.frobInner ((Δ₁₀ + E) - Δ₂) ((Δ₁₀ + E) - Δ₂) =
      Matrix.frobInner (Δ₁₀ - Δ₂) (Δ₁₀ - Δ₂) + 2 * Matrix.frobInner (Δ₁₀ - Δ₂) E +
        Matrix.frobInner E E := by
    rw [show (Δ₁₀ + E) - Δ₂ = (Δ₁₀ - Δ₂) + E by abel, Matrix.frobInner_add_self]
  have hgrad : Matrix.frobInner (Psi₁ * Δ₁₀ * Psi₂ + (4 * rho) • Δ₁₀ - R₁) E =
      Matrix.frobInner (Psi₁ * Δ₁₀ * Psi₂ - (Psi₁ - Psi₂)) E +
        (4 * rho) * Matrix.frobInner Δ₁₀ E - (2 * rho) * Matrix.frobInner Δ₃ E -
        (2 * rho) * Matrix.frobInner Δ₂ E -
        2 * Matrix.frobInner Λ₁ E + 2 * Matrix.frobInner Λ₃ E := by
    simp only [R₁, Matrix.frobInner_sub_left, Matrix.frobInner_add_left, Matrix.frobInner_smul_left]
    ring
  rw [dtraceAugLagrangian_def, dtraceAugLagrangian_def, consensusDtraceObj_def,
    consensusDtraceObj_def, dtraceSplitLoss₁_add hPsi₁ hPsi₂, h1, h3, hn1, hn3, hgrad]
  simp only [Matrix.frobInner_sub_left]
  ring

/-- Global optimality and uniqueness of the `Δ₁` ADMM subproblem: when `Ψ₁, Ψ₂ ≻= 0` and `0 < ρ`,
`Δ₁' = admmUpdateΔ₁ hPsi₁.isHermitian hPsi₂.isHermitian rho st` is the unique global minimizer of
`Δ₁ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃`. -/
theorem dtraceAugLagrangian_subproblem₁ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (st : ADMMIterates p) :
    let Δ₁' := admmUpdateΔ₁ hPsi₁.isHermitian hPsi₂.isHermitian rho st
    (∀ Δ₁, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ =
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ +
        (1 / 4 : ℝ) * Matrix.frobInner (Psi₁ * (Δ₁ - Δ₁') * Psi₂) (Δ₁ - Δ₁') +
        rho * Matrix.frobInner (Δ₁ - Δ₁') (Δ₁ - Δ₁')) ∧
      IsMinOn (fun Δ₁ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃)
        Set.univ Δ₁' ∧
      (∀ Δ₁, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ ≤
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ →
        Δ₁ = Δ₁') := by
  intro Δ₁'
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  set R₁ := (2 * rho) • st.Δ₃ + (2 * rho) • st.Δ₂ + (Psi₁ - Psi₂) +
    (2 : ℝ) • st.Λ₁ - (2 : ℝ) • st.Λ₃
  have hspec : Psi₁ * Δ₁' * Psi₂ + (4 * rho) • Δ₁' = R₁ :=
    sylvesterProdSolve_spec hPsi₁ hPsi₂ R₁ (by linarith)
  have hexp : ∀ Δ₁,
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ =
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ +
          (1 / 4 : ℝ) * Matrix.frobInner (Psi₁ * (Δ₁ - Δ₁') * Psi₂) (Δ₁ - Δ₁') +
          rho * Matrix.frobInner (Δ₁ - Δ₁') (Δ₁ - Δ₁') := by
    intro Δ₁
    conv_lhs => rw [show Δ₁ = Δ₁' + (Δ₁ - Δ₁') by abel]
    rw [dtraceAugLagrangian_add_Δ₁ hsym₁ hsym₂ lam rho Δ₁' (Δ₁ - Δ₁') st.Δ₂ st.Δ₃
      st.Λ₁ st.Λ₂ st.Λ₃]
    rw [show (2 * rho) • st.Δ₃ + (2 * rho) • st.Δ₂ + (Psi₁ - Psi₂) +
      (2 : ℝ) • st.Λ₁ - (2 : ℝ) • st.Λ₃ = R₁ from rfl, hspec, sub_self,
      Matrix.frobInner_zero_left, mul_zero, add_zero]
  refine ⟨hexp, fun Δ₁ _ ↦ ?_, fun Δ₁ hle ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    change dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ ≤
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ st.Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃
    rw [hexp Δ₁]
    have hq := frobInner_mul_mul_self_nonneg hPsi₁ hPsi₂ (Δ₁ - Δ₁')
    have hn := mul_nonneg hrho.le (Matrix.frobInner_self_nonneg (Δ₁ - Δ₁'))
    linarith
  · rw [hexp Δ₁] at hle
    have hq := frobInner_mul_mul_self_nonneg hPsi₁ hPsi₂ (Δ₁ - Δ₁')
    have hn : Matrix.frobInner (Δ₁ - Δ₁') (Δ₁ - Δ₁') ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp
      (le_antisymm hn (Matrix.frobInner_self_nonneg _)))

/-- Exact quadratic expansion of `dtraceAugLagrangian` in `Δ₂` around any matrix `Δ₂₀`. -/
theorem dtraceAugLagrangian_add_Δ₂ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.IsSymm) (hPsi₂ : Psi₂.IsSymm) (lam rho : ℝ)
    (Δ₁ Δ₂₀ E Δ₃ Λ₁ Λ₂ Λ₃ : Matrix (Fin p) (Fin p) ℝ) :
    let R₂ := (2 * rho) • Δ₃ + (2 * rho) • Δ₁ + (Psi₁ - Psi₂) +
      (2 : ℝ) • Λ₃ - (2 : ℝ) • Λ₂
    dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ (Δ₂₀ + E) Δ₃ Λ₁ Λ₂ Λ₃ =
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ Δ₂₀ Δ₃ Λ₁ Λ₂ Λ₃ +
        (1 / 2 : ℝ) * Matrix.frobInner (Psi₂ * Δ₂₀ * Psi₁ + (4 * rho) • Δ₂₀ - R₂) E +
        (1 / 4 : ℝ) * Matrix.frobInner (Psi₂ * E * Psi₁) E +
        rho * Matrix.frobInner E E := by
  intro R₂
  have h2 : Matrix.frobInner Λ₂ ((Δ₂₀ + E) - Δ₃) =
      Matrix.frobInner Λ₂ (Δ₂₀ - Δ₃) + Matrix.frobInner Λ₂ E := by
    rw [show (Δ₂₀ + E) - Δ₃ = (Δ₂₀ - Δ₃) + E by abel, Matrix.frobInner_add_right]
  have h3 : Matrix.frobInner Λ₃ (Δ₁ - (Δ₂₀ + E)) =
      Matrix.frobInner Λ₃ (Δ₁ - Δ₂₀) - Matrix.frobInner Λ₃ E := by
    rw [show Δ₁ - (Δ₂₀ + E) = (Δ₁ - Δ₂₀) - E by abel, Matrix.frobInner_sub_right]
  have hn2 : Matrix.frobInner ((Δ₂₀ + E) - Δ₃) ((Δ₂₀ + E) - Δ₃) =
      Matrix.frobInner (Δ₂₀ - Δ₃) (Δ₂₀ - Δ₃) + 2 * Matrix.frobInner (Δ₂₀ - Δ₃) E +
        Matrix.frobInner E E := by
    rw [show (Δ₂₀ + E) - Δ₃ = (Δ₂₀ - Δ₃) + E by abel, Matrix.frobInner_add_self]
  have hn3 : Matrix.frobInner (Δ₁ - (Δ₂₀ + E)) (Δ₁ - (Δ₂₀ + E)) =
      Matrix.frobInner (Δ₁ - Δ₂₀) (Δ₁ - Δ₂₀) - 2 * Matrix.frobInner (Δ₁ - Δ₂₀) E +
        Matrix.frobInner E E := by
    rw [show Δ₁ - (Δ₂₀ + E) = (Δ₁ - Δ₂₀) - E by abel, frobInner_sub_self]
  have hgrad : Matrix.frobInner (Psi₂ * Δ₂₀ * Psi₁ + (4 * rho) • Δ₂₀ - R₂) E =
      Matrix.frobInner (Psi₂ * Δ₂₀ * Psi₁ - (Psi₁ - Psi₂)) E +
        (4 * rho) * Matrix.frobInner Δ₂₀ E - (2 * rho) * Matrix.frobInner Δ₃ E -
        (2 * rho) * Matrix.frobInner Δ₁ E -
        2 * Matrix.frobInner Λ₃ E + 2 * Matrix.frobInner Λ₂ E := by
    simp only [R₂, Matrix.frobInner_sub_left, Matrix.frobInner_add_left, Matrix.frobInner_smul_left]
    ring
  rw [dtraceAugLagrangian_def, dtraceAugLagrangian_def, consensusDtraceObj_def,
    consensusDtraceObj_def, dtraceSplitLoss₂_add hPsi₁ hPsi₂, h2, h3, hn2, hn3, hgrad]
  simp only [Matrix.frobInner_sub_left]
  ring

/-- Global optimality and uniqueness of the `Δ₂` ADMM subproblem: when `Ψ₁, Ψ₂ ≻= 0` and `0 < ρ`,
`Δ₂' = admmUpdateΔ₂ hPsi₁.isHermitian hPsi₂.isHermitian rho st Δ₁'` is the unique global minimizer
of `Δ₂ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃`. -/
theorem dtraceAugLagrangian_subproblem₂ {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (st : ADMMIterates p) (Δ₁' : Matrix (Fin p) (Fin p) ℝ) :
    let Δ₂' := admmUpdateΔ₂ hPsi₁.isHermitian hPsi₂.isHermitian rho st Δ₁'
    (∀ Δ₂, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ =
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ +
        (1 / 4 : ℝ) * Matrix.frobInner (Psi₂ * (Δ₂ - Δ₂') * Psi₁) (Δ₂ - Δ₂') +
        rho * Matrix.frobInner (Δ₂ - Δ₂') (Δ₂ - Δ₂')) ∧
      IsMinOn (fun Δ₂ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃)
        Set.univ Δ₂' ∧
      (∀ Δ₂, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ ≤
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ →
        Δ₂ = Δ₂') := by
  intro Δ₂'
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  set R₂ := (2 * rho) • st.Δ₃ + (2 * rho) • Δ₁' + (Psi₁ - Psi₂) +
    (2 : ℝ) • st.Λ₃ - (2 : ℝ) • st.Λ₂
  have hspec : Psi₂ * Δ₂' * Psi₁ + (4 * rho) • Δ₂' = R₂ :=
    sylvesterProdSolve_spec hPsi₂ hPsi₁ R₂ (by linarith)
  have hexp : ∀ Δ₂,
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ =
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ +
          (1 / 4 : ℝ) * Matrix.frobInner (Psi₂ * (Δ₂ - Δ₂') * Psi₁) (Δ₂ - Δ₂') +
          rho * Matrix.frobInner (Δ₂ - Δ₂') (Δ₂ - Δ₂') := by
    intro Δ₂
    conv_lhs => rw [show Δ₂ = Δ₂' + (Δ₂ - Δ₂') by abel]
    rw [dtraceAugLagrangian_add_Δ₂ hsym₁ hsym₂ lam rho Δ₁' Δ₂' (Δ₂ - Δ₂') st.Δ₃
      st.Λ₁ st.Λ₂ st.Λ₃]
    rw [show (2 * rho) • st.Δ₃ + (2 * rho) • Δ₁' + (Psi₁ - Psi₂) +
      (2 : ℝ) • st.Λ₃ - (2 : ℝ) • st.Λ₂ = R₂ from rfl, hspec, sub_self,
      Matrix.frobInner_zero_left, mul_zero, add_zero]
  refine ⟨hexp, fun Δ₂ _ ↦ ?_, fun Δ₂ hle ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    change dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ ≤
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂ st.Δ₃ st.Λ₁ st.Λ₂ st.Λ₃
    rw [hexp Δ₂]
    have hq := frobInner_mul_mul_self_nonneg hPsi₂ hPsi₁ (Δ₂ - Δ₂')
    have hn := mul_nonneg hrho.le (Matrix.frobInner_self_nonneg (Δ₂ - Δ₂'))
    linarith
  · rw [hexp Δ₂] at hle
    have hq := frobInner_mul_mul_self_nonneg hPsi₂ hPsi₁ (Δ₂ - Δ₂')
    have hn : Matrix.frobInner (Δ₂ - Δ₂') (Δ₂ - Δ₂') ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp
      (le_antisymm hn (Matrix.frobInner_self_nonneg _)))

private lemma dtraceAugLagrangian_Δ₃_rewrite {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (Δ₁ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ : Matrix (Fin p) (Fin p) ℝ) :
    let A := (1 / (2 * rho)) • (rho • Δ₁ + rho • Δ₂ - Λ₁ + Λ₂)
    dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁ Δ₂ Δ₃ Λ₁ Λ₂ Λ₃ =
      (2 * rho) * ((1 / 2 : ℝ) * Matrix.frobInner (Δ₃ - A) (Δ₃ - A) +
          (lam / (2 * rho)) * offDiagL1Norm Δ₃) +
        ((1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
          (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ -
          Matrix.frobInner Λ₁ Δ₁ + Matrix.frobInner Λ₂ Δ₂ + Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
          (rho / 2) * Matrix.frobInner Δ₁ Δ₁ + (rho / 2) * Matrix.frobInner Δ₂ Δ₂ +
          (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂) - rho * Matrix.frobInner A A) := by
  intro A
  have h1 : Matrix.frobInner Λ₁ (Δ₃ - Δ₁) =
      Matrix.frobInner Λ₁ Δ₃ - Matrix.frobInner Λ₁ Δ₁ :=
    Matrix.frobInner_sub_right Λ₁ Δ₃ Δ₁
  have h2 : Matrix.frobInner Λ₂ (Δ₂ - Δ₃) =
      Matrix.frobInner Λ₂ Δ₂ - Matrix.frobInner Λ₂ Δ₃ :=
    Matrix.frobInner_sub_right Λ₂ Δ₂ Δ₃
  have hn1 : Matrix.frobInner (Δ₃ - Δ₁) (Δ₃ - Δ₁) =
      Matrix.frobInner Δ₃ Δ₃ - 2 * Matrix.frobInner Δ₁ Δ₃ + Matrix.frobInner Δ₁ Δ₁ := by
    rw [frobInner_sub_self, Matrix.frobInner_comm Δ₃ Δ₁]
  have hn2 : Matrix.frobInner (Δ₂ - Δ₃) (Δ₂ - Δ₃) =
      Matrix.frobInner Δ₂ Δ₂ - 2 * Matrix.frobInner Δ₂ Δ₃ + Matrix.frobInner Δ₃ Δ₃ := by
    rw [frobInner_sub_self]
  have hnA : Matrix.frobInner (Δ₃ - A) (Δ₃ - A) =
      Matrix.frobInner Δ₃ Δ₃ - 2 * Matrix.frobInner A Δ₃ + Matrix.frobInner A A := by
    rw [frobInner_sub_self, Matrix.frobInner_comm Δ₃ A]
  have hinnerA : (2 * rho) * Matrix.frobInner A Δ₃ =
      rho * Matrix.frobInner Δ₁ Δ₃ + rho * Matrix.frobInner Δ₂ Δ₃ -
        Matrix.frobInner Λ₁ Δ₃ + Matrix.frobInner Λ₂ Δ₃ := by
    simp only [A, Matrix.frobInner_smul_left, Matrix.frobInner_add_left, Matrix.frobInner_sub_left]
    field_simp [hrho.ne']
  rw [dtraceAugLagrangian_def, consensusDtraceObj_def, h1, h2, hn1, hn2, hnA]
  calc (1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
        (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ + lam * offDiagL1Norm Δ₃ +
        (Matrix.frobInner Λ₁ Δ₃ - Matrix.frobInner Λ₁ Δ₁) +
        (Matrix.frobInner Λ₂ Δ₂ - Matrix.frobInner Λ₂ Δ₃) +
        Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
        (rho / 2) * (Matrix.frobInner Δ₃ Δ₃ - 2 * Matrix.frobInner Δ₁ Δ₃ +
          Matrix.frobInner Δ₁ Δ₁) +
        (rho / 2) * (Matrix.frobInner Δ₂ Δ₂ - 2 * Matrix.frobInner Δ₂ Δ₃ +
          Matrix.frobInner Δ₃ Δ₃) +
        (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂)
    _ = rho * Matrix.frobInner Δ₃ Δ₃ -
          (rho * Matrix.frobInner Δ₁ Δ₃ + rho * Matrix.frobInner Δ₂ Δ₃ -
            Matrix.frobInner Λ₁ Δ₃ + Matrix.frobInner Λ₂ Δ₃) +
          lam * offDiagL1Norm Δ₃ +
          ((1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
            (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ -
            Matrix.frobInner Λ₁ Δ₁ + Matrix.frobInner Λ₂ Δ₂ + Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
            (rho / 2) * Matrix.frobInner Δ₁ Δ₁ + (rho / 2) * Matrix.frobInner Δ₂ Δ₂ +
            (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂)) := by
      ring
    _ = (2 * rho) * ((1 / 2 : ℝ) * (Matrix.frobInner Δ₃ Δ₃ - 2 * Matrix.frobInner A Δ₃ +
            Matrix.frobInner A A) +
            (lam / (2 * rho)) * offDiagL1Norm Δ₃) +
          ((1 / 4 : ℝ) * dtraceSplitLoss₁ Psi₁ Psi₂ Δ₁ +
            (1 / 4 : ℝ) * dtraceSplitLoss₂ Psi₁ Psi₂ Δ₂ -
            Matrix.frobInner Λ₁ Δ₁ + Matrix.frobInner Λ₂ Δ₂ + Matrix.frobInner Λ₃ (Δ₁ - Δ₂) +
            (rho / 2) * Matrix.frobInner Δ₁ Δ₁ + (rho / 2) * Matrix.frobInner Δ₂ Δ₂ +
            (rho / 2) * Matrix.frobInner (Δ₁ - Δ₂) (Δ₁ - Δ₂) - rho * Matrix.frobInner A A) := by
      rw [← hinnerA]
      field_simp [hrho.ne']
      ring

/-- Global optimality and uniqueness of the `Δ₃` ADMM subproblem: when `0 ≤ λ` and `0 < ρ`,
`Δ₃' = admmUpdateΔ₃ lam rho st Δ₁' Δ₂'` is the unique global minimizer of
`Δ₃ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃`. -/
theorem dtraceAugLagrangian_subproblem₃ {p : ℕ}
    (Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {rho : ℝ} (hrho : 0 < rho)
    (st : ADMMIterates p) (Δ₁' Δ₂' : Matrix (Fin p) (Fin p) ℝ) :
    let Δ₃' := admmUpdateΔ₃ lam rho st Δ₁' Δ₂'
    (∀ Δ₃, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃' st.Λ₁ st.Λ₂ st.Λ₃ +
        rho * Matrix.frobInner (Δ₃ - Δ₃') (Δ₃ - Δ₃') ≤
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃) ∧
      IsMinOn (fun Δ₃ ↦ dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃)
        Set.univ Δ₃' ∧
      (∀ Δ₃, dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ ≤
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃' st.Λ₁ st.Λ₂ st.Λ₃ →
        Δ₃ = Δ₃') := by
  intro Δ₃'
  set A := (1 / (2 * rho)) • (rho • Δ₁' + rho • Δ₂' - st.Λ₁ + st.Λ₂)
  have htau : 0 ≤ lam / (2 * rho) := div_nonneg hlam (by linarith)
  have hquad : ∀ Δ₃,
      dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃' st.Λ₁ st.Λ₂ st.Λ₃ +
          rho * Matrix.frobInner (Δ₃ - Δ₃') (Δ₃ - Δ₃') ≤
        dtraceAugLagrangian Psi₁ Psi₂ lam rho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃ := by
    intro Δ₃
    rw [dtraceAugLagrangian_Δ₃_rewrite Psi₁ Psi₂ lam hrho Δ₁' Δ₂' Δ₃' st.Λ₁ st.Λ₂ st.Λ₃,
      dtraceAugLagrangian_Δ₃_rewrite Psi₁ Psi₂ lam hrho Δ₁' Δ₂' Δ₃ st.Λ₁ st.Λ₂ st.Λ₃]
    have hprox := proxOffDiagL1_prox_ineq A Δ₃ htau
    change (1 / 2 : ℝ) * Matrix.frobInner (Δ₃' - A) (Δ₃' - A) +
        (lam / (2 * rho)) * offDiagL1Norm Δ₃' +
        (1 / 2 : ℝ) * Matrix.frobInner (Δ₃ - Δ₃') (Δ₃ - Δ₃') ≤
      (1 / 2 : ℝ) * Matrix.frobInner (Δ₃ - A) (Δ₃ - A) +
        (lam / (2 * rho)) * offDiagL1Norm Δ₃ at hprox
    have hmul : (2 * rho) * ((1 / 2 : ℝ) * Matrix.frobInner (Δ₃' - A) (Δ₃' - A) +
          (lam / (2 * rho)) * offDiagL1Norm Δ₃' +
          (1 / 2 : ℝ) * Matrix.frobInner (Δ₃ - Δ₃') (Δ₃ - Δ₃')) ≤
        (2 * rho) * ((1 / 2 : ℝ) * Matrix.frobInner (Δ₃ - A) (Δ₃ - A) +
          (lam / (2 * rho)) * offDiagL1Norm Δ₃) :=
      mul_le_mul_of_nonneg_left hprox (by linarith)
    dsimp only [A] at hmul
    linarith
  refine ⟨hquad, fun Δ₃ _ ↦ ?_, fun Δ₃ hle ↦ ?_⟩
  · rw [Set.mem_ofPred_eq]
    have h1 := hquad Δ₃
    have h2 := mul_nonneg hrho.le (Matrix.frobInner_self_nonneg (Δ₃ - Δ₃'))
    linarith
  · have h1 := hquad Δ₃
    have hn : Matrix.frobInner (Δ₃ - Δ₃') (Δ₃ - Δ₃') ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (Matrix.frobInner_self_eq_zero_iff.mp
      (le_antisymm hn (Matrix.frobInner_self_nonneg _)))

private lemma nonneg_of_mul_add_sq_nonneg {A B : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * A + t ^ 2 * B) : 0 ≤ A := by
  by_contra hlt
  push Not at hlt
  set t : ℝ := min 1 (-A / (2 * (|B| + 1)))
  have hden : 0 < 2 * (|B| + 1) := by positivity
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hden)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le2 : t ≤ -A / (2 * (|B| + 1)) := min_le_right _ _
  have h0 := h t ht_pos ht_le1
  have hmul : 0 ≤ A + t * B := by
    have h0' : 0 ≤ t * (A + t * B) := by nlinarith
    exact nonneg_of_mul_nonneg_right h0' ht_pos
  have htB : t * B ≤ -A / 2 := by
    have h1 : t * B ≤ t * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) ht_pos.le
    have h2 : t * |B| ≤ (-A / (2 * (|B| + 1))) * |B| :=
      mul_le_mul_of_nonneg_right ht_le2 (abs_nonneg B)
    have h3 : (-A / (2 * (|B| + 1))) * |B| ≤ -A / 2 := by
      have hdiv : |B| / (|B| + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith [abs_nonneg B])
      have heq : (-A / (2 * (|B| + 1))) * |B| = (-A / 2) * (|B| / (|B| + 1)) := by
        field_simp
      rw [heq]
      calc (-A / 2) * (|B| / (|B| + 1))
        _ ≤ (-A / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by linarith)
        _ = -A / 2 := mul_one _
    linarith
  linarith

/-- First-order variational characterization of unconstrained global minimality for
`regDtraceObj Psi₁ Psi₂ lam` when `Ψ₁, Ψ₂ ≻= 0` and `0 ≤ lam`. -/
theorem isMinOn_regDtraceObj_iff_subgrad {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef) {lam : ℝ} (hlam : 0 ≤ lam)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ Δ ↔
      ∀ X : Matrix (Fin p) (Fin p) ℝ,
        0 ≤ Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) (X - Δ) +
          lam * (offDiagL1Norm X - offDiagL1Norm Δ) := by
  have hsym₁ := isSymm_of_posSemidef hPsi₁
  have hsym₂ := isSymm_of_posSemidef hPsi₂
  constructor
  · intro hmin X
    set E := X - Δ
    refine nonneg_of_mul_add_sq_nonneg
      (B := (1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E) fun t ht_pos ht_le1 ↦ ?_
    have hle : regDtraceObj Psi₁ Psi₂ lam Δ ≤ regDtraceObj Psi₁ Psi₂ lam (Δ + t • E) :=
      hmin (Set.mem_univ _)
    have hconv_pen : offDiagL1Norm (Δ + t • E) ≤
        (1 - t) * offDiagL1Norm Δ + t * offDiagL1Norm X := by
      have hcomb : Δ + t • E = (1 - t) • Δ + t • X := by
        ext i j
        simp only [E, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hcomb]
      simpa [smul_eq_mul] using
        convexOn_offDiagL1Norm.2 (Set.mem_univ Δ) (Set.mem_univ X)
          (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hpen_mul : lam * offDiagL1Norm (Δ + t • E) ≤
        lam * offDiagL1Norm Δ + t * (lam * (offDiagL1Norm X - offDiagL1Norm Δ)) := by
      have h1 : lam * offDiagL1Norm (Δ + t • E) ≤
          lam * ((1 - t) * offDiagL1Norm Δ + t * offDiagL1Norm X) :=
        mul_le_mul_of_nonneg_left hconv_pen hlam
      have h2 : lam * ((1 - t) * offDiagL1Norm Δ + t * offDiagL1Norm X) =
          lam * offDiagL1Norm Δ + t * (lam * (offDiagL1Norm X - offDiagL1Norm Δ)) := by
        ring
      linarith
    have hloss : dtraceLoss Psi₁ Psi₂ (Δ + t • E) =
        dtraceLoss Psi₁ Psi₂ Δ +
          t * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) E +
          t ^ 2 * ((1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ E) E) := by
      rw [dtraceLoss_add hsym₁ hsym₂ Δ (t • E), Matrix.frobInner_smul_right, dtraceHessOp_smul,
        Matrix.frobInner_smul_left, Matrix.frobInner_smul_right]
      ring
    simp only [regDtraceObj_def] at hle
    linarith
  · intro hsub X _
    rw [Set.mem_ofPred_eq, regDtraceObj_def, regDtraceObj_def]
    have hloss : dtraceLoss Psi₁ Psi₂ X =
        dtraceLoss Psi₁ Psi₂ Δ +
          Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) (X - Δ) +
          (1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (X - Δ)) (X - Δ) := by
      conv_lhs => rw [show X = Δ + (X - Δ) by abel]
      exact dtraceLoss_add hsym₁ hsym₂ Δ (X - Δ)
    have h1 := hsub X
    have h2 : 0 ≤ (1 / 2 : ℝ) * Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ (X - Δ)) (X - Δ) :=
      mul_nonneg (by norm_num) (frobInner_dtraceHessOp_self_nonneg hPsi₁ hPsi₂ (X - Δ))
    linarith

/-- Fixed-point global optimality theorem for three-block ADMM: for `Ψ₁, Ψ₂ ≻= 0`, `0 ≤ λ`, and
`0 < ρ`, a matrix `Δ` is a global minimizer of `regDtraceObj Psi₁ Psi₂ lam` if and only if there
exist consensus-dual iterates `st : ADMMIterates p` with `st.Δ₁ = Δ` such that
`admmStep hPsi₁.isHermitian hPsi₂.isHermitian lam rho st = st` (and any fixed point satisfies
`st.Δ₁ = st.Δ₂ = st.Δ₃`). -/
theorem admmStep_fixedPoint_iff_globalMin {p : ℕ} {Psi₁ Psi₂ : Matrix (Fin p) (Fin p) ℝ}
    (hPsi₁ : Psi₁.PosSemidef) (hPsi₂ : Psi₂.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) {rho : ℝ} (hrho : 0 < rho)
    (Δ : Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn (regDtraceObj Psi₁ Psi₂ lam) Set.univ Δ ↔
      ∃ st : ADMMIterates p,
        st.Δ₁ = Δ ∧ admmStep hPsi₁.isHermitian hPsi₂.isHermitian lam rho st = st := by
  constructor
  · intro hmin
    set Λ₁ : Matrix (Fin p) (Fin p) ℝ := (1 / 2 : ℝ) • (Psi₁ * Δ * Psi₂ - (Psi₁ - Psi₂))
    set Λ₂ : Matrix (Fin p) (Fin p) ℝ := -(1 / 2 : ℝ) • (Psi₂ * Δ * Psi₁ - (Psi₁ - Psi₂))
    set st : ADMMIterates p := ⟨Δ, Δ, Δ, Λ₁, Λ₂, 0⟩
    refine ⟨st, rfl, ?_⟩
    have hΔ₁ : admmUpdateΔ₁ hPsi₁.isHermitian hPsi₂.isHermitian rho st = Δ := by
      symm
      refine (sylvesterProdSolve_eq_iff hPsi₁ hPsi₂ _ Δ (by linarith)).mp ?_
      ext i j
      simp only [st, Λ₁, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    have hΔ₂ : admmUpdateΔ₂ hPsi₁.isHermitian hPsi₂.isHermitian rho st Δ = Δ := by
      symm
      refine (sylvesterProdSolve_eq_iff hPsi₂ hPsi₁ _ Δ (by linarith)).mp ?_
      ext i j
      simp only [st, Λ₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]
      ring
    have hdiff : Λ₁ - Λ₂ = dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂) := by
      ext i j
      simp only [Λ₁, Λ₂, dtraceHessOp_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hΔ₃ : admmUpdateΔ₃ lam rho st Δ Δ = Δ := by
      symm
      rw [admmUpdateΔ₃_def, proxOffDiagL1_subgrad_iff _ Δ (div_nonneg hlam (by linarith))]
      intro X
      have harg : (1 / (2 * rho)) • (rho • Δ + rho • Δ - Λ₁ + Λ₂) - Δ =
          (1 / (2 * rho)) • (Λ₂ - Λ₁) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hrho.ne']
        ring
      have hsub := (isMinOn_regDtraceObj_iff_subgrad hPsi₁ hPsi₂ hlam Δ).mp hmin X
      have hneg : Λ₂ - Λ₁ = -(dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) := by
        rw [← hdiff]
        abel
      rw [harg, hneg, Matrix.frobInner_smul_left, Matrix.frobInner_neg_left]
      have hineq : -Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) (X - Δ) ≤
          lam * (offDiagL1Norm X - offDiagL1Norm Δ) := by
        linarith
      have hmul : (1 / (2 * rho)) *
            (-Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) (X - Δ)) ≤
          (1 / (2 * rho)) * (lam * (offDiagL1Norm X - offDiagL1Norm Δ)) :=
        mul_le_mul_of_nonneg_left hineq (by positivity)
      calc (1 / (2 * rho)) * -Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ Δ - (Psi₁ - Psi₂)) (X - Δ)
        _ ≤ (1 / (2 * rho)) * (lam * (offDiagL1Norm X - offDiagL1Norm Δ)) := hmul
        _ = (lam / (2 * rho)) * (offDiagL1Norm X - offDiagL1Norm Δ) := by ring
    ext i j <;> simp [admmStep, st, hΔ₁, hΔ₂, hΔ₃]
  · rintro ⟨st, rfl, hfix⟩
    have h1 : admmUpdateΔ₁ hPsi₁.isHermitian hPsi₂.isHermitian rho st = st.Δ₁ :=
      congrArg ADMMIterates.Δ₁ hfix
    have h2 : admmUpdateΔ₂ hPsi₁.isHermitian hPsi₂.isHermitian rho st st.Δ₁ = st.Δ₂ := by
      have h := congrArg ADMMIterates.Δ₂ hfix
      dsimp only [admmStep] at h
      rwa [h1] at h
    have h3 : admmUpdateΔ₃ lam rho st st.Δ₁ st.Δ₂ = st.Δ₃ := by
      have h := congrArg ADMMIterates.Δ₃ hfix
      dsimp only [admmStep] at h
      rwa [h1, h2] at h
    have hL1 : st.Λ₁ + rho • (st.Δ₃ - st.Δ₁) = st.Λ₁ := by
      have h := congrArg ADMMIterates.Λ₁ hfix
      dsimp only [admmStep] at h
      rwa [h1, h2, h3] at h
    have hL2 : st.Λ₂ + rho • (st.Δ₂ - st.Δ₃) = st.Λ₂ := by
      have h := congrArg ADMMIterates.Λ₂ hfix
      dsimp only [admmStep] at h
      rwa [h1, h2, h3] at h
    have hΔ₃₁ : st.Δ₃ = st.Δ₁ :=
      sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp hL1)).resolve_left hrho.ne')
    have hΔ₂₃ : st.Δ₂ = st.Δ₃ :=
      sub_eq_zero.mp ((smul_eq_zero.mp (add_eq_left.mp hL2)).resolve_left hrho.ne')
    have hΔ₂₁ : st.Δ₂ = st.Δ₁ := hΔ₂₃.trans hΔ₃₁
    simp only [admmUpdateΔ₁_def, admmUpdateΔ₂_def, admmUpdateΔ₃_def, hΔ₃₁, hΔ₂₁] at h1 h2 h3
    have hsylv₁ : Psi₁ * st.Δ₁ * Psi₂ + (4 * rho) • st.Δ₁ =
        (2 * rho) • st.Δ₁ + (2 * rho) • st.Δ₁ + (Psi₁ - Psi₂) +
          (2 : ℝ) • st.Λ₁ - (2 : ℝ) • st.Λ₃ :=
      (sylvesterProdSolve_eq_iff hPsi₁ hPsi₂ _ st.Δ₁ (by linarith)).mpr h1.symm
    have hsylv₂ : Psi₂ * st.Δ₁ * Psi₁ + (4 * rho) • st.Δ₁ =
        (2 * rho) • st.Δ₁ + (2 * rho) • st.Δ₁ + (Psi₁ - Psi₂) +
          (2 : ℝ) • st.Λ₃ - (2 : ℝ) • st.Λ₂ :=
      (sylvesterProdSolve_eq_iff hPsi₂ hPsi₁ _ st.Δ₁ (by linarith)).mpr h2.symm
    have hhess : dtraceHessOp Psi₁ Psi₂ st.Δ₁ - (Psi₁ - Psi₂) = st.Λ₁ - st.Λ₂ := by
      ext i j
      have e1 := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) hsylv₁
      have e2 := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) hsylv₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        dtraceHessOp_def] at e1 e2 ⊢
      linarith
    have hprox := (proxOffDiagL1_subgrad_iff _ st.Δ₁ (div_nonneg hlam (by linarith))).mp h3.symm
    rw [isMinOn_regDtraceObj_iff_subgrad hPsi₁ hPsi₂ hlam st.Δ₁]
    intro X
    have hx := hprox X
    have harg : (1 / (2 * rho)) • (rho • st.Δ₁ + rho • st.Δ₁ - st.Λ₁ + st.Λ₂) - st.Δ₁ =
        (1 / (2 * rho)) • (st.Λ₂ - st.Λ₁) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hrho.ne']
      ring
    have hneg : st.Λ₂ - st.Λ₁ = -(dtraceHessOp Psi₁ Psi₂ st.Δ₁ - (Psi₁ - Psi₂)) := by
      rw [hhess]
      abel
    rw [harg, hneg, Matrix.frobInner_smul_left, Matrix.frobInner_neg_left] at hx
    have hmul : (2 * rho) *
          ((1 / (2 * rho)) *
            -Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ st.Δ₁ - (Psi₁ - Psi₂)) (X - st.Δ₁)) ≤
        (2 * rho) * ((lam / (2 * rho)) * (offDiagL1Norm X - offDiagL1Norm st.Δ₁)) :=
      mul_le_mul_of_nonneg_left hx (by linarith)
    have hlhs : (2 * rho) *
          ((1 / (2 * rho)) *
            -Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ st.Δ₁ - (Psi₁ - Psi₂)) (X - st.Δ₁)) =
        -Matrix.frobInner (dtraceHessOp Psi₁ Psi₂ st.Δ₁ - (Psi₁ - Psi₂)) (X - st.Δ₁) := by
      field_simp [hrho.ne']
    have hrhs : (2 * rho) * ((lam / (2 * rho)) * (offDiagL1Norm X - offDiagL1Norm st.Δ₁)) =
        lam * (offDiagL1Norm X - offDiagL1Norm st.Δ₁) := by
      field_simp [hrho.ne']
    linarith

end ADMMAlgorithm

end Papers.arxiv_2302_00002
