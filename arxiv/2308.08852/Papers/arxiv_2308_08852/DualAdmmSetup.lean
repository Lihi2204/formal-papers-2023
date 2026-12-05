module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_08852/README.md.
-/

public import PaperLib.Optimization.FirstOrder.GoldenRatioAdmm
public import Papers.arxiv_2308_08852.ProximalAndJacobians
public import Papers.arxiv_2308_08852.SpectralProx

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Matrix.PosDef

/-!
# Dual ADMM Setup, Subproblem Optimality, and Two-Block Operator Reduction

This module formalizes the setup for Phase I (the dual alternating direction method of
multipliers, dADMM) of the discriminated hub graphical lasso (DHGL) model: the repaired
closed-form Block-1 update, the two documented Algorithm 1 source discrepancy witnesses (the
step-length threshold typo and the Step 1 asymmetry discrepancy when `Λ` is non-symmetric),
unique Block-2 proximal subproblem optimality, the dual ADMM iterate predicate `IsDualAdmmSeq`,
the two-block ADMM linear operators (`dualAdmmOpA`, `dualAdmmOpB`, `dualAdmmRhs`,
`dualAdmmBlock2Obj`), their adjoints and injectivity, KKT equivalence with `IsDhglKKT`, and the
reduction of `IsDualAdmmSeq` to `Optimization.IsTwoBlockAdmmSeq`. All declarations and proofs
rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open Filter Set Topology
open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### Internal Space and Extended-Real Helpers -/

section InternalHelpers

variable {p : ℕ}

private lemma primalTheta_zero : primalTheta (0 : PrimalSpace p) = 0 := by rw [primalTheta_def]; rfl
private lemma primalZ_zero : primalZ (0 : PrimalSpace p) = 0 := by rw [primalZ_def]; rfl
private lemma primalV_zero : primalV (0 : PrimalSpace p) = 0 := by rw [primalV_def]; rfl
private lemma primalTheta_add (X Y : PrimalSpace p) :
    primalTheta (X + Y) = primalTheta X + primalTheta Y := by simp only [primalTheta_def]; rfl
private lemma primalZ_add (X Y : PrimalSpace p) :
    primalZ (X + Y) = primalZ X + primalZ Y := by simp only [primalZ_def]; rfl
private lemma primalV_add (X Y : PrimalSpace p) :
    primalV (X + Y) = primalV X + primalV Y := by simp only [primalV_def]; rfl
private lemma primalTheta_smul (c : ℝ) (X : PrimalSpace p) :
    primalTheta (c • X) = c • primalTheta X := by simp only [primalTheta_def]; rfl
private lemma primalZ_smul (c : ℝ) (X : PrimalSpace p) :
    primalZ (c • X) = c • primalZ X := by simp only [primalZ_def]; rfl
private lemma primalV_smul (c : ℝ) (X : PrimalSpace p) :
    primalV (c • X) = c • primalV X := by simp only [primalV_def]; rfl

private lemma continuous_primalTheta : Continuous (primalTheta (p := p)) := by
  rw [show (primalTheta (p := p)) = fun X ↦ (WithLp.ofLp X).1 from funext primalTheta_def]
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

private lemma continuous_primalZ : Continuous (primalZ (p := p)) := by
  rw [show (primalZ (p := p)) = fun X ↦ (WithLp.ofLp (WithLp.ofLp X).2).1 from funext primalZ_def]
  exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))

private lemma continuous_primalV : Continuous (primalV (p := p)) := by
  rw [show (primalV (p := p)) = fun X ↦ (WithLp.ofLp (WithLp.ofLp X).2).2 from funext primalV_def]
  exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)))

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp_all [← EReal.coe_add, EReal.top_add_of_ne_bot, EReal.add_top_of_ne_bot]

private lemma dualMinObj_ne_bot (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊥ := by
  rw [dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast, ← EReal.coe_neg]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Γ⟩,
    hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ⟩, EReal.coe_ne_bot _⟩

private lemma dualMinObj_ne_top_iff (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊤ ↔
      symNegLogDet Ω ≠ ⊤ ∧ glConjugate lam₁ Γ ≠ ⊤ ∧
        hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊤ := by
  have h12 := EReal.add_ne_bot_iff.mpr ⟨symNegLogDet_ne_bot Ω, glConjugate_ne_bot lam₁ Γ⟩
  have h123 := EReal.add_ne_bot_iff.mpr ⟨h12, hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ⟩
  rw [dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast, ← EReal.coe_neg,
    ereal_add_ne_top_iff h123 (EReal.coe_ne_bot _),
    ereal_add_ne_top_iff h12 (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ),
    ereal_add_ne_top_iff (symNegLogDet_ne_bot Ω) (glConjugate_ne_bot lam₁ Γ)]
  simp [and_assoc]

private lemma ereal_sub_add_coe {m : EReal} (hm : m ≠ ⊥) (a b : ℝ) :
    m - (a : EReal) + (b : EReal) = m + ((-a + b : ℝ) : EReal) := by
  induction m using EReal.rec with
  | bot => exact absurd rfl hm
  | coe r => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  | top => simp [sub_eq_add_neg, ← EReal.coe_neg, EReal.top_add_of_ne_bot]

private lemma ereal_sum3_reassoc {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (d r1 r2 r3 r4 : ℝ) :
    (a + b + c - (d : EReal)) + ((r1 + r2 + r3 + r4 : ℝ) : EReal) =
      (a + (r1 : EReal)) + (b + (r2 : EReal)) + (c + (r3 : EReal)) + ((r4 - d : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    induction b using EReal.rec <;> induction c using EReal.rec <;>
      simp_all [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
  | coe a =>
    induction b using EReal.rec with
    | bot => exact absurd rfl hb
    | top =>
      induction c using EReal.rec <;>
        simp_all [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
    | coe b =>
      induction c using EReal.rec with
      | bot => exact absurd rfl hc
      | top =>
        simp [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
      | coe c =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

end InternalHelpers

/-! ### Block-1 Closed-Form Update and Subproblem Optimality -/

section Block1

variable {p : ℕ}

/-- Repaired closed-form Step 1 `Y`-update minimizing `Y ↦ dualAugLagrangian ...` over
`SymMatrix p`, replacing `2 • Λ` with `symSumCLM p Λ = Λ + Λᵀ` so the result always lies in
`SymMatrix p`. -/
def dualAdmmYUpdate (σ : ℝ) (S Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : SymMatrix p :=
  (1 / (6 * σ)) • (Θ - Z - symSumCLM p V) + (1 / 6 : ℝ) • (Γ + symSumCLM p Λ - (S - Ω))

/-- Definitional unfolding of `dualAdmmYUpdate`. -/
theorem dualAdmmYUpdate_def (σ : ℝ) (S Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    dualAdmmYUpdate σ S Ω Γ Λ Θ Z V =
      (1 / (6 * σ)) • (Θ - Z - symSumCLM p V) + (1 / 6 : ℝ) • (Γ + symSumCLM p Λ - (S - Ω)) := by
  rfl

/-- Whenever `Λ` is symmetric, `dualAdmmYUpdate` agrees entrywise with the literal Step 1 formula
written with `2 • Λ`. -/
theorem dualAdmmYUpdate_eq_paper_of_isSymm (σ : ℝ) (S Ω Γ : SymMatrix p)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.IsSymm) (Θ Z : SymMatrix p)
    (V : Matrix (Fin p) (Fin p) ℝ) :
    ((dualAdmmYUpdate σ S Ω Γ Λ Θ Z V : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) =
      (1 / (6 * σ)) • ((Θ : Matrix (Fin p) (Fin p) ℝ) - Z - V - Vᵀ) +
        (1 / 6 : ℝ) • ((Γ : Matrix (Fin p) (Fin p) ℝ) + (2 : ℝ) • Λ - (S - Ω)) := by
  rw [dualAdmmYUpdate_def, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_sub,
    Submodule.coe_add, Submodule.coe_sub, coe_symSumCLM_apply, coe_symSumCLM_apply, hΛ.eq,
    ← two_smul ℝ Λ]
  simp only [sub_add_eq_sub_sub]

private lemma dualAugLag_quad_Y_diff {σ : ℝ} (hσ : σ ≠ 0) (S Ω Γ : SymMatrix p)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ)
    (Y : SymMatrix p) :
    let Ys := dualAdmmYUpdate σ S Ω Γ Λ Θ Z V;
    -(⟪Θ, S - Ω + Y⟫_ℝ + ⟪Z, Γ - Y⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Y⟫_ℝ) +
        ((σ / 2) * ‖S - Ω + Y‖ ^ 2 + (σ / 2) * ‖Γ - Y‖ ^ 2 +
          (σ / 2) * ‖Λ - symSumAdjCLM p Y‖ ^ 2) =
      -(⟪Θ, S - Ω + Ys⟫_ℝ + ⟪Z, Γ - Ys⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Ys⟫_ℝ) +
        ((σ / 2) * ‖S - Ω + Ys‖ ^ 2 + (σ / 2) * ‖Γ - Ys‖ ^ 2 +
          (σ / 2) * ‖Λ - symSumAdjCLM p Ys‖ ^ 2) + (3 * σ) * ‖Y - Ys‖ ^ 2 := by
  intro Ys
  have hY_lin (Y' : SymMatrix p) :
      -(⟪Θ, S - Ω + Y'⟫_ℝ + ⟪Z, Γ - Y'⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Y'⟫_ℝ) +
          ((σ / 2) * ‖S - Ω + Y'‖ ^ 2 + (σ / 2) * ‖Γ - Y'‖ ^ 2 +
            (σ / 2) * ‖Λ - symSumAdjCLM p Y'‖ ^ 2) =
        (-(⟪Θ, S - Ω⟫_ℝ + ⟪Z, Γ⟫_ℝ + ⟪V, Λ⟫_ℝ) +
            (σ / 2) * (‖S - Ω‖ ^ 2 + ‖Γ‖ ^ 2 + ‖Λ‖ ^ 2)) +
          ⟪-Θ + Z + symSumCLM p V + σ • (S - Ω - Γ - symSumCLM p Λ), Y'⟫_ℝ +
          (3 * σ) * ‖Y'‖ ^ 2 := by
    have h3 : ‖Λ - symSumAdjCLM p Y'‖ ^ 2 = ‖Λ‖ ^ 2 - 2 * ⟪symSumCLM p Λ, Y'⟫_ℝ + 4 * ‖Y'‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_symSumAdjCLM, ← inner_symSumCLM_eq]; ring
    simp only [norm_add_sq_real (S - Ω) Y', norm_sub_sq_real Γ Y', h3, inner_add_right,
      inner_sub_right, ← inner_symSumCLM_eq, inner_add_left, inner_neg_left, inner_smul_left,
      inner_sub_left, conj_trivial]; ring
  have hg₀ : -Θ + Z + symSumCLM p V + σ • (S - Ω - Γ - symSumCLM p Λ) = -((6 * σ) • Ys) := by
    have h6σ : (6 * σ) * (1 / (6 * σ)) = 1 := by field_simp [hσ]
    have h6 : (6 * σ) * (1 / 6 : ℝ) = σ := by ring
    dsimp only [Ys]; rw [dualAdmmYUpdate_def]
    simp only [smul_add, smul_smul, h6σ, h6, one_smul]; module
  rw [hY_lin Y, hY_lin Ys, hg₀, inner_neg_left, inner_neg_left, inner_smul_left, inner_smul_left,
    norm_sub_sq_real Y Ys, real_inner_self_eq_norm_sq, real_inner_comm Ys Y]
  simp only [conj_trivial]; ring

/-- Completing-the-square identity for `Y ↦ dualAugLagrangian ...` around `dualAdmmYUpdate`. -/
theorem dualAugLagrangian_eq_add_sq (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (Y Ω Γ : SymMatrix p)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    let Ys := dualAdmmYUpdate σ S Ω Γ Λ Θ Z V
    dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ Θ Z V =
      dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Ys Ω Γ Λ Θ Z V +
        (((3 * σ) * ‖Y - Ys‖ ^ 2 : ℝ) : EReal) := by
  intro Ys; dsimp only [Ys]
  have hm := dualMinObj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ
  rw [dualAugLagrangian_def, dualLagrangian_def, dualAugLagrangian_def, dualLagrangian_def,
    ereal_sub_add_coe hm, ereal_sub_add_coe hm,
    dualAugLag_quad_Y_diff hσ S Ω Γ Λ Θ Z V Y, EReal.coe_add, ← add_assoc]

/-- For `σ > 0`, `dualAdmmYUpdate` globally minimizes `Y ↦ dualAugLagrangian ...` over
`SymMatrix p`. -/
theorem isMinOn_dualAugLag_Y (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) {σ : ℝ} (hσ : 0 < σ) (Ω Γ : SymMatrix p)
    (Λ : Matrix (Fin p) (Fin p) ℝ) (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    IsMinOn
      (fun Y : SymMatrix p ↦ dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ Θ Z V)
      univ (dualAdmmYUpdate σ S Ω Γ Λ Θ Z V) := fun Y _ ↦ by
  change dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ (dualAdmmYUpdate σ S Ω Γ Λ Θ Z V) Ω Γ Λ Θ
    Z V ≤ dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ Θ Z V
  rw [dualAugLagrangian_eq_add_sq S D lam₁ lam₂ lam₃ lam₄ lam₅ hσ.ne' Y Ω Γ Λ Θ Z V]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))

/-- When `dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊤` and `σ > 0`, `dualAdmmYUpdate` is the
unique global minimizer of `Y ↦ dualAugLagrangian ...` over `SymMatrix p`. -/
theorem isMinOn_dualAugLag_Y_iff (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) {σ : ℝ} (hσ : 0 < σ) {Ω Γ : SymMatrix p}
    {Λ : Matrix (Fin p) (Fin p) ℝ}
    (hfin : dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ ≠ ⊤)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    IsMinOn
      (fun Y' : SymMatrix p ↦ dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y' Ω Γ Λ Θ Z V)
      univ Y ↔ Y = dualAdmmYUpdate σ S Ω Γ Λ Θ Z V := by
  refine ⟨fun hmin ↦ ?_, fun hY ↦ hY ▸ isMinOn_dualAugLag_Y S D lam₁ lam₂ lam₃ lam₄ lam₅ hσ
    Ω Γ Λ Θ Z V⟩
  set Ys := dualAdmmYUpdate σ S Ω Γ Λ Θ Z V
  have hle : dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ Θ Z V ≤
      dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Ys Ω Γ Λ Θ Z V := hmin (mem_univ Ys)
  rw [dualAugLagrangian_eq_add_sq S D lam₁ lam₂ lam₃ lam₄ lam₅ hσ.ne' Y Ω Γ Λ Θ Z V] at hle
  have hm_bot := dualMinObj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ
  rw [dualAugLagrangian_def, dualLagrangian_def, ereal_sub_add_coe hm_bot,
    ← EReal.coe_toReal hfin hm_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖Y - Ys‖])))

end Block1

/-! ### Source Discrepancy Witnesses for Algorithm 1 -/

section ErrataWitnesses

/-- Witness for the Algorithm 1 input step-length typo: `(1 + √2) / 2 < 1.618 < (1 + √5) / 2`,
confirming that the paper's typical choice `τ = 1.618` lies strictly outside `(0, (1 + √2) / 2)`
and strictly inside the golden-ratio interval `(0, (1 + √5) / 2)`. -/
theorem alg1_stepLength_typo_witness :
    (1 + Real.sqrt 2) / 2 < (1.618 : ℝ) ∧ (1.618 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 5]⟩

/-- Concrete `2 × 2` witness for the Algorithm 1 Step 1 symmetry erratum: even with strictly
positive parameters `lam₁, ..., lam₅ > 0`, positive-definite `S = Ω = Θ = I₂`, symmetric `Y`, and
`Z = Γ = 0`, `V = 0`, the Step 2 iterate `Λ = prox_{R*/σ}(T* Y + σ⁻¹ V)` is non-symmetric, so the
literal Step 1 formula with `2 • Λ` produces a matrix outside `SymMatrix 2`, whereas the repaired
formula `dualAdmmYUpdate` (with `Λ + Λᵀ`) stays symmetric. -/
theorem exists_nonsym_alg1_step1 :
    ∃ (D : Finset (Fin 2)) (lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ)
      (S Ω Γ Y Θ Z : SymMatrix 2) (V : Matrix (Fin 2) (Fin 2) ℝ),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < lam₃ ∧ 0 < lam₄ ∧ 0 < lam₅ ∧ lam₄ ≤ lam₂ ∧ lam₅ ≤ lam₃ ∧ 0 < σ ∧
      (S : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (Ω : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ (Θ : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      let Λ : Matrix (Fin 2) (Fin 2) ℝ :=
        TauCeti.proximalMap
          (fun Λ' : Matrix (Fin 2) (Fin 2) ℝ ↦
            ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ') 1
          (symSumAdjCLM 2 Y + σ⁻¹ • V)
      ¬ Λ.IsSymm ∧
        ¬ (((1 / (6 * σ)) • ((Θ : Matrix (Fin 2) (Fin 2) ℝ) - Z - V - Vᵀ) +
            (1 / 6 : ℝ) • ((Γ : Matrix (Fin 2) (Fin 2) ℝ) + (2 : ℝ) • Λ - (S - Ω))).IsSymm) ∧
        ((dualAdmmYUpdate σ S Ω Γ Λ Θ Z V : SymMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ).IsSymm := by
  let D : Finset (Fin 2) := {0}
  let Ymat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (5 / 2 : ℝ)
  have hYsym : Ymat.IsSymm := by ext i j; simp [Ymat, eq_comm]
  let Y : SymMatrix 2 := symOfIsSymm hYsym
  refine ⟨D, 1, 2, 1, 1, 1, 1, symOne 2, symOne 2, 0, Y, symOne 2, 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by simpa using Matrix.PosDef.one.posSemidef,
    by simpa using Matrix.PosDef.one, by simpa using Matrix.PosDef.one, ?_⟩
  intro Λ
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (5 : ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 0 else if j = 0 then 4 else 3
  have hW : symSumAdjCLM 2 Y + (1 : ℝ)⁻¹ • (0 : Matrix (Fin 2) (Fin 2) ℝ) = W := by
    ext i j; simp [symSumAdjCLM_apply, Y, Ymat, W]; split_ifs <;> norm_num
  have hΛ_eq : Λ = W - proxHubGroup (hubWeight1 D 2 1) (hubWeight2 D 1 1) W :=
    (proximalMap_inv_mul_hubGroupConjugate D (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _).trans (by rw [hW]; simp only [inv_one, one_smul])
  have hψ : proxPsi (hubWeight1 D 2 1) W = M := by
    have hw1 : ∀ j : Fin 2, 0 ≤ hubWeight1 D 2 1 j := fun j ↦ by
      rw [hubWeight1_apply]; split_ifs <;> norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [proxPsi_apply, -projBlockLinf_apply, projBlockLinf_coord_eq_sign_mul_min _ (hw1 _),
        Optimization.realSign_apply, D, W, M] <;> norm_num
  have hnorm0 : ‖offDiagColCLM (0 : Fin 2) M‖ = 4 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [M])
  have hnorm1 : ‖offDiagColCLM (1 : Fin 2) M‖ = 3 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [M])
  have hΛ01 : Λ 0 1 = 3 := by
    rw [hΛ_eq, Matrix.sub_apply, proxHubGroup_apply, hψ, proxPhi_apply]
    simp only [W, M, Matrix.of_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
      projBlockL2_apply_ite, offDiagStackCLM_apply, hubWeight2_apply, hnorm1]; norm_num
  have hΛ10 : Λ 1 0 = 2 := by
    rw [hΛ_eq, Matrix.sub_apply, proxHubGroup_apply, hψ, proxPhi_apply]
    simp only [W, M, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      projBlockL2_apply_ite, offDiagStackCLM_apply, hubWeight2_apply, hnorm0]; norm_num
  refine ⟨fun hsym ↦ ?_, fun hsym ↦ ?_, isSymm_coe_symMatrix _⟩
  · have h := congrFun (congrFun hsym 0) 1
    rw [Matrix.transpose_apply, hΛ10, hΛ01] at h; norm_num at h
  · have h := congrFun (congrFun hsym 0) 1
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      ZeroMemClass.coe_zero, coe_symOne, Matrix.zero_apply, Matrix.one_apply, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hΛ10, hΛ01] at h
    norm_num at h

end ErrataWitnesses

/-! ### Block-2 Subproblem Optimality and Proximal Characterizations -/

section Block2

variable {p : ℕ}

private lemma inv_mul_glConjugate_eq {lam₁ σ : ℝ} (hσ : 0 < σ) :
    (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) = glConjugate lam₁ := by
  classical
  ext Γ; rw [glConjugate_eq_ite]; split_ifs <;> simp [EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]

private lemma inv_mul_hubGroupConjugate_eq (D : Finset (Fin p)) {lam₂ lam₃ lam₄ lam₅ σ : ℝ}
    (hσ : 0 < σ) :
    (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
      ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) =
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ := by
  classical
  ext Λ; rw [hubGroupConjugate_eq_ite]
  split_ifs <;> simp [EReal.coe_mul_top_of_pos (inv_pos.mpr hσ)]

private lemma glConjugate_zero_or_top (lam₁ : ℝ) (Γ : SymMatrix p) :
    glConjugate lam₁ Γ = 0 ∨ glConjugate lam₁ Γ = ⊤ := by
  classical
  rw [glConjugate_eq_ite]; split_ifs <;> simp

private lemma hubGroupConjugate_zero_or_top (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (Λ : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = 0 ∨
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ = ⊤ := by
  classical
  rw [hubGroupConjugate_eq_ite]; split_ifs <;> simp

private lemma subdifferential_cone_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} (hφ : ∀ x, φ x = 0 ∨ φ x = ⊤) {c : ℝ} (hc : 0 < c) {x g : H}
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) φ x) :
    c • g ∈ TauCeti.subdifferential (innerₗ H) φ x := by
  have hx_top := TauCeti.ne_top_of_mem_subdifferential _ hg
  have hx_bot : ∀ z, φ z ≠ ⊥ := fun z ↦ (hφ z).elim (· ▸ EReal.zero_ne_bot) (· ▸ top_ne_bot)
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hx_bot hx_top] at hg ⊢
  intro z hz; have h1 := hg z hz
  rw [(hφ x).resolve_right hx_top, (hφ z).resolve_right hz, EReal.toReal_zero, zero_add,
    innerₗ_apply_apply] at h1 ⊢
  rw [real_inner_smul_right]; nlinarith

private lemma neg_inner_add_quad_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {σ : ℝ} (hσ : σ ≠ 0) (u v : E) :
    -⟪u, v⟫_ℝ + (σ / 2) * ‖v‖ ^ 2 = (σ / 2) * ‖v - σ⁻¹ • u‖ ^ 2 - (1 / (2 * σ)) * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_comm v u]; field_simp [hσ]; ring

private lemma prox_quad_le_of_isProper {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    (h0top : ∀ x, φ x = 0 ∨ φ x = ⊤) {σ : ℝ} (hσ : 0 < σ) (W u : H) :
    let u' := TauCeti.proximalMap φ 1 W
    φ u' + (((σ / 2) * ‖u' - W‖ ^ 2 : ℝ) : EReal) + (((σ / 2) * ‖u - u'‖ ^ 2 : ℝ) : EReal) ≤
      φ u + (((σ / 2) * ‖u - W‖ ^ 2 : ℝ) : EReal) := by
  intro u'
  have h := TauCeti.apply_proximalMap_add_add_le_apply_add hprop hconv hlsc zero_lt_one W u
  have hu'_0 : φ u' = 0 :=
    (h0top u').resolve_right (TauCeti.apply_proximalMap_ne_top hprop hconv hlsc zero_lt_one W)
  rcases h0top u with hu0 | hu_top
  · simp only [u', hu'_0, hu0, zero_add, NNReal.coe_one, mul_one, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h ⊢
    rw [norm_sub_rev u' W, norm_sub_rev u W]; linarith [mul_le_mul_of_nonneg_left h hσ.le]
  · rw [hu_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Block-2 subproblem optimality: given `Y`, `(Θ, Z, V)`, and `σ > 0`, the closed-form Step 2
triple `(Ω', Γ', Λ')` uniquely minimizes `(Ω, Γ, Λ) ↦ dualAugLagrangian ...` over
`SymMatrix p × SymMatrix p × Matrix (Fin p) (Fin p) ℝ`. -/
theorem isMinOn_dualAugLag_block2 (S : SymMatrix p) (D : Finset (Fin p))
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) (Y Θ Z : SymMatrix p)
    (V : Matrix (Fin p) (Fin p) ℝ) :
    let Ω' : SymMatrix p := phiPlus σ⁻¹ (S + Y - σ⁻¹ • Θ)
    let Γ' : SymMatrix p :=
      TauCeti.proximalMap (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
        (Y + σ⁻¹ • Z)
    let Λ' : Matrix (Fin p) (Fin p) ℝ :=
      TauCeti.proximalMap
        (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
          ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
        (symSumAdjCLM p Y + σ⁻¹ • V)
    let obj : SymMatrix p × SymMatrix p × Matrix (Fin p) (Fin p) ℝ → EReal :=
      fun U ↦ dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y U.1 U.2.1 U.2.2 Θ Z V
    IsMinOn obj univ (Ω', Γ', Λ') ∧
      ∀ U : SymMatrix p × SymMatrix p × Matrix (Fin p) (Fin p) ℝ,
        obj U ≤ obj (Ω', Γ', Λ') → U = (Ω', Γ', Λ') := by
  intro Ω' Γ' Λ' obj
  set GΩ : SymMatrix p := S + Y - σ⁻¹ • Θ; set GΓ : SymMatrix p := Y + σ⁻¹ • Z
  set GΛ : Matrix (Fin p) (Fin p) ℝ := symSumAdjCLM p Y + σ⁻¹ • V
  have hΓ'_eq : Γ' = TauCeti.proximalMap (glConjugate lam₁) 1 GΓ := by
    dsimp only [Γ', GΓ]; rw [inv_mul_glConjugate_eq hσ]
  have hΛ'_eq : Λ' = TauCeti.proximalMap (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) 1 GΛ := by
    dsimp only [Λ', GΛ]; rw [inv_mul_hubGroupConjugate_eq D hσ]
  set r4 : ℝ := -(1 / (2 * σ)) * ‖Θ‖ ^ 2 - (1 / (2 * σ)) * ‖Z‖ ^ 2 - (1 / (2 * σ)) * ‖V‖ ^ 2
  have hobj_eq (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
      obj (Ω, Γ, Λ) =
        (symNegLogDet Ω + (((σ / 2) * ‖GΩ - Ω‖ ^ 2 : ℝ) : EReal)) +
        (glConjugate lam₁ Γ + (((σ / 2) * ‖Γ - GΓ‖ ^ 2 : ℝ) : EReal)) +
        (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ + (((σ / 2) * ‖Λ - GΛ‖ ^ 2 : ℝ) : EReal)) +
        ((r4 - (p : ℝ) : ℝ) : EReal) := by
    have hsqΩ := neg_inner_add_quad_eq hσ.ne' Θ (S - Ω + Y)
    have hsqΓ := neg_inner_add_quad_eq hσ.ne' Z (Γ - Y)
    have hsqΛ := neg_inner_add_quad_eq hσ.ne' V (Λ - symSumAdjCLM p Y)
    rw [show (S - Ω + Y) - σ⁻¹ • Θ = GΩ - Ω by dsimp only [GΩ]; abel] at hsqΩ
    rw [show (Γ - Y) - σ⁻¹ • Z = Γ - GΓ by dsimp only [GΓ]; abel] at hsqΓ
    rw [show (Λ - symSumAdjCLM p Y) - σ⁻¹ • V = Λ - GΛ by dsimp only [GΛ]; abel] at hsqΛ
    have hreal : -(⟪Θ, S - Ω + Y⟫_ℝ + ⟪Z, Γ - Y⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Y⟫_ℝ) +
        ((σ / 2) * ‖S - Ω + Y‖ ^ 2 + (σ / 2) * ‖Γ - Y‖ ^ 2 + (σ / 2) * ‖Λ - symSumAdjCLM p Y‖ ^ 2) =
        (σ / 2) * ‖GΩ - Ω‖ ^ 2 + (σ / 2) * ‖Γ - GΓ‖ ^ 2 + (σ / 2) * ‖Λ - GΛ‖ ^ 2 + r4 := by
      dsimp only [r4]; linarith
    dsimp only [obj]
    rw [dualAugLagrangian_def, dualLagrangian_def,
      ereal_sub_add_coe (dualMinObj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ), hreal,
      dualMinObj_def, ← EReal.coe_natCast (n := p)]
    exact ereal_sum3_reassoc (symNegLogDet_ne_bot Ω) (glConjugate_ne_bot lam₁ Γ)
      (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ) (p : ℝ) _ _ _ r4
  have hleΩ (Ω : SymMatrix p) :
      symNegLogDet Ω' + (((σ / 2) * ‖GΩ - Ω'‖ ^ 2 : ℝ) : EReal) +
        (((σ / 2) * ‖Ω - Ω'‖ ^ 2 : ℝ) : EReal) ≤
      symNegLogDet Ω + (((σ / 2) * ‖GΩ - Ω‖ ^ 2 : ℝ) : EReal) := by
    have h := TauCeti.apply_proximalMap_add_add_le_apply_add isProper_symNegLogDet
      convex_epigraph_symNegLogDet lowerSemicontinuous_symNegLogDet
      (Real.toNNReal_pos.mpr (inv_pos.mpr hσ)) GΩ Ω
    rw [proximalMap_symNegLogDet (inv_pos.mpr hσ) GΩ,
      Real.coe_toNNReal σ⁻¹ (inv_pos.mpr hσ).le] at h
    have hcoeff (a : ℝ) : a / (2 * σ⁻¹) = (σ / 2) * a := by field_simp [hσ.ne']
    rwa [hcoeff, hcoeff, hcoeff] at h
  have hleΓ (Γ : SymMatrix p) := hΓ'_eq ▸ prox_quad_le_of_isProper (isProper_glConjugate h₁)
    (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁)
    (glConjugate_zero_or_top lam₁) hσ GΓ Γ
  have hleΛ (Λ : Matrix (Fin p) (Fin p) ℝ) := hΛ'_eq ▸ prox_quad_le_of_isProper
    (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
    (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
    (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
    (hubGroupConjugate_zero_or_top D lam₂ lam₃ lam₄ lam₅) hσ GΛ Λ
  have hΩ'_pd : (Ω' : Matrix (Fin p) (Fin p) ℝ).PosDef := posDef_phiPlus (inv_pos.mpr hσ) GΩ
  have hΓ'_0 : glConjugate lam₁ Γ' = 0 := (glConjugate_zero_or_top lam₁ Γ').resolve_right <|
    hΓ'_eq ▸ TauCeti.apply_proximalMap_ne_top (isProper_glConjugate h₁)
      (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) zero_lt_one GΓ
  have hΛ'_0 : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ' = 0 :=
    (hubGroupConjugate_zero_or_top D lam₂ lam₃ lam₄ lam₅ Λ').resolve_right <|
      hΛ'_eq ▸ TauCeti.apply_proximalMap_ne_top (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
        (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
        (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) zero_lt_one GΛ
  have hstrong (U : SymMatrix p × SymMatrix p × Matrix (Fin p) (Fin p) ℝ) :
      obj (Ω', Γ', Λ') + (((σ / 2) * ‖U.1 - Ω'‖ ^ 2 + (σ / 2) * ‖U.2.1 - Γ'‖ ^ 2 +
        (σ / 2) * ‖U.2.2 - Λ'‖ ^ 2 : ℝ) : EReal) ≤ obj U := by
    rcases U with ⟨Ω, Γ, Λ⟩; rw [hobj_eq Ω' Γ' Λ', hobj_eq Ω Γ Λ]
    refine le_trans (le_of_eq ?_)
      (add_le_add (add_le_add (add_le_add (hleΩ Ω) (hleΓ Γ)) (hleΛ Λ)) le_rfl)
    simp only [symNegLogDet_of_posDef hΩ'_pd, hΓ'_0, hΛ'_0, zero_add, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]; ring
  refine ⟨fun U _ ↦ (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity))).trans
    (hstrong U), fun U hU ↦ ?_⟩
  have hle := (hstrong U).trans hU
  rw [hobj_eq Ω' Γ' Λ', symNegLogDet_of_posDef hΩ'_pd, hΓ'_0, hΛ'_0] at hle
  simp only [zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have h0s : ‖U.1 - Ω'‖ ^ 2 = 0 ∧ ‖U.2.1 - Γ'‖ ^ 2 = 0 ∧ ‖U.2.2 - Λ'‖ ^ 2 = 0 :=
    ⟨by nlinarith [sq_nonneg ‖U.1 - Ω'‖, sq_nonneg ‖U.2.1 - Γ'‖, sq_nonneg ‖U.2.2 - Λ'‖],
     by nlinarith [sq_nonneg ‖U.1 - Ω'‖, sq_nonneg ‖U.2.1 - Γ'‖, sq_nonneg ‖U.2.2 - Λ'‖],
     by nlinarith [sq_nonneg ‖U.1 - Ω'‖, sq_nonneg ‖U.2.1 - Γ'‖, sq_nonneg ‖U.2.2 - Λ'‖]⟩
  rcases U with ⟨Ω, Γ, Λ⟩
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0s.1)))
    (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0s.2.1)))
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0s.2.2))))

end Block2

/-! ### Dual ADMM Iterate Predicate -/

section IteratePredicate

variable {p : ℕ}

/-- Iterate predicate for the repaired dual ADMM algorithm (Algorithm 1): at every step `k`,
`Y^{k+1}` is given by `dualAdmmYUpdate`, `(Ω^{k+1}, Γ^{k+1}, Λ^{k+1})` by the three Step 2
proximal updates, and `(Θ^{k+1}, Z^{k+1}, V^{k+1})` by the Step 3 multiplier updates with step
length `τ * σ`. -/
def IsDualAdmmSeq (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ)
    (X_D : ℕ → DualSpace p) (X_P : ℕ → PrimalSpace p) : Prop :=
  ∀ k : ℕ,
    dualY (X_D (k + 1)) = dualAdmmYUpdate σ S (dualOmega (X_D k)) (dualGamma (X_D k))
      (dualLambda (X_D k)) (primalTheta (X_P k)) (primalZ (X_P k)) (primalV (X_P k)) ∧
    dualOmega (X_D (k + 1)) = phiPlus σ⁻¹ (S + dualY (X_D (k + 1)) - σ⁻¹ • primalTheta (X_P k)) ∧
    dualGamma (X_D (k + 1)) = TauCeti.proximalMap
      (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
      (dualY (X_D (k + 1)) + σ⁻¹ • primalZ (X_P k)) ∧
    dualLambda (X_D (k + 1)) = TauCeti.proximalMap
      (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
        ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
      (symSumAdjCLM p (dualY (X_D (k + 1))) + σ⁻¹ • primalV (X_P k)) ∧
    primalTheta (X_P (k + 1)) =
      primalTheta (X_P k) - (τ * σ) • (S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))) ∧
    primalZ (X_P (k + 1)) =
      primalZ (X_P k) - (τ * σ) • (dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))) ∧
    primalV (X_P (k + 1)) = primalV (X_P k) -
      (τ * σ) • (dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1))))

/-- Definitional unfolding of `IsDualAdmmSeq`. -/
theorem isDualAdmmSeq_def (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ) (X_D : ℕ → DualSpace p) (X_P : ℕ → PrimalSpace p) :
    IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P ↔
      ∀ k : ℕ,
        dualY (X_D (k + 1)) = dualAdmmYUpdate σ S (dualOmega (X_D k)) (dualGamma (X_D k))
          (dualLambda (X_D k)) (primalTheta (X_P k)) (primalZ (X_P k)) (primalV (X_P k)) ∧
        dualOmega (X_D (k + 1)) =
          phiPlus σ⁻¹ (S + dualY (X_D (k + 1)) - σ⁻¹ • primalTheta (X_P k)) ∧
        dualGamma (X_D (k + 1)) = TauCeti.proximalMap
          (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
          (dualY (X_D (k + 1)) + σ⁻¹ • primalZ (X_P k)) ∧
        dualLambda (X_D (k + 1)) = TauCeti.proximalMap
          (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
            ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
          (symSumAdjCLM p (dualY (X_D (k + 1))) + σ⁻¹ • primalV (X_P k)) ∧
        primalTheta (X_P (k + 1)) =
          primalTheta (X_P k) - (τ * σ) • (S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))) ∧
        primalZ (X_P (k + 1)) =
          primalZ (X_P k) - (τ * σ) • (dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))) ∧
        primalV (X_P (k + 1)) = primalV (X_P k) -
          (τ * σ) • (dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))) := Iff.rfl

/-- Simp characterization of `IsDualAdmmSeq`. -/
@[simp, grind =]
theorem isDualAdmmSeq_iff {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ} {X_D : ℕ → DualSpace p} {X_P : ℕ → PrimalSpace p} :
    IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P ↔
      ∀ k : ℕ,
        dualY (X_D (k + 1)) = dualAdmmYUpdate σ S (dualOmega (X_D k)) (dualGamma (X_D k))
          (dualLambda (X_D k)) (primalTheta (X_P k)) (primalZ (X_P k)) (primalV (X_P k)) ∧
        dualOmega (X_D (k + 1)) =
          phiPlus σ⁻¹ (S + dualY (X_D (k + 1)) - σ⁻¹ • primalTheta (X_P k)) ∧
        dualGamma (X_D (k + 1)) = TauCeti.proximalMap
          (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
          (dualY (X_D (k + 1)) + σ⁻¹ • primalZ (X_P k)) ∧
        dualLambda (X_D (k + 1)) = TauCeti.proximalMap
          (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
            ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
          (symSumAdjCLM p (dualY (X_D (k + 1))) + σ⁻¹ • primalV (X_P k)) ∧
        primalTheta (X_P (k + 1)) =
          primalTheta (X_P k) - (τ * σ) • (S - dualOmega (X_D (k + 1)) + dualY (X_D (k + 1))) ∧
        primalZ (X_P (k + 1)) =
          primalZ (X_P k) - (τ * σ) • (dualGamma (X_D (k + 1)) - dualY (X_D (k + 1))) ∧
        primalV (X_P (k + 1)) = primalV (X_P k) -
          (τ * σ) • (dualLambda (X_D (k + 1)) - symSumAdjCLM p (dualY (X_D (k + 1)))) := Iff.rfl

private def dualAdmmStep (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ) (st : DualSpace p × PrimalSpace p) :
    DualSpace p × PrimalSpace p :=
  let Y1 := dualAdmmYUpdate σ S (dualOmega st.1) (dualGamma st.1) (dualLambda st.1)
    (primalTheta st.2) (primalZ st.2) (primalV st.2)
  let Ω1 := phiPlus σ⁻¹ (S + Y1 - σ⁻¹ • primalTheta st.2)
  let Γ1 := TauCeti.proximalMap (fun Γ : SymMatrix p ↦ ((σ⁻¹ : ℝ) : EReal) * glConjugate lam₁ Γ) 1
    (Y1 + σ⁻¹ • primalZ st.2)
  let Λ1 := TauCeti.proximalMap (fun Λ : Matrix (Fin p) (Fin p) ℝ ↦
    ((σ⁻¹ : ℝ) : EReal) * hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ) 1
    (symSumAdjCLM p Y1 + σ⁻¹ • primalV st.2)
  (mkDual Y1 Ω1 Γ1 Λ1, mkPrimal (primalTheta st.2 - (τ * σ) • (S - Ω1 + Y1))
    (primalZ st.2 - (τ * σ) • (Γ1 - Y1)) (primalV st.2 - (τ * σ) • (Λ1 - symSumAdjCLM p Y1)))

/-- Existence of a dual ADMM iterate sequence starting from any initial point `(X_D⁰, X_P⁰)`. -/
theorem exists_isDualAdmmSeq (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ) (X_D₀ : DualSpace p) (X_P₀ : PrimalSpace p) :
    ∃ (X_D : ℕ → DualSpace p) (X_P : ℕ → PrimalSpace p),
      X_D 0 = X_D₀ ∧ X_P 0 = X_P₀ ∧ IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P := by
  let recSeq : ℕ → DualSpace p × PrimalSpace p :=
    Nat.rec (X_D₀, X_P₀) fun _ st ↦ dualAdmmStep S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ st
  refine ⟨fun k ↦ (recSeq k).1, fun k ↦ (recSeq k).2, rfl, rfl, fun k ↦ ?_⟩
  simp [recSeq, dualAdmmStep]

end IteratePredicate

/-! ### Two-Block ADMM Operators, Positivity, and KKT Equivalence -/

section TwoBlockOperators

variable {p : ℕ}

/-- Block-1 linear operator `A(Y) = (Y, -Y, -T* Y)` from `SymMatrix p` to `PrimalSpace p`. -/
def dualAdmmOpA (p : ℕ) : SymMatrix p →L[ℝ] PrimalSpace p :=
  { toFun := fun Y ↦ mkPrimal Y (-Y) (-symSumAdjCLM p Y)
    map_add' := fun _ _ ↦ primalSpace_ext
      (by simp only [primalTheta_add, primalTheta_mkPrimal])
      (by simp only [primalZ_add, primalZ_mkPrimal]; abel)
      (by simp only [primalV_add, primalV_mkPrimal, map_add]; abel)
    map_smul' := fun _ _ ↦ primalSpace_ext
      (by simp only [primalTheta_smul, primalTheta_mkPrimal, RingHom.id_apply])
      (by simp only [primalZ_smul, primalZ_mkPrimal, smul_neg, RingHom.id_apply])
      (by simp only [primalV_smul, primalV_mkPrimal, map_smul, smul_neg, RingHom.id_apply])
    cont := by
      rw [show (fun Y : SymMatrix p ↦ mkPrimal Y (-Y) (-symSumAdjCLM p Y)) =
        fun Y ↦ WithLp.toLp 2 (Y, WithLp.toLp 2 (-Y, -symSumAdjCLM p Y))
        from funext fun Y ↦ mkPrimal_def Y (-Y) (-symSumAdjCLM p Y)]
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_id.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp
          (continuous_neg.prodMk (symSumAdjCLM p).continuous.neg))) }

/-- Definitional unfolding of `dualAdmmOpA`. -/
theorem dualAdmmOpA_def (p : ℕ) (Y : SymMatrix p) :
    dualAdmmOpA p Y = mkPrimal Y (-Y) (-symSumAdjCLM p Y) := by rfl

/-- Simp evaluation of `dualAdmmOpA`. -/
@[simp, grind =]
theorem dualAdmmOpA_apply (p : ℕ) (Y : SymMatrix p) :
    dualAdmmOpA p Y = mkPrimal Y (-Y) (-symSumAdjCLM p Y) := by rfl

/-- Block-2 linear operator `B(Ω, Γ, Λ) = (-Ω, Γ, Λ)` on `PrimalSpace p`. -/
def dualAdmmOpB (p : ℕ) : PrimalSpace p →L[ℝ] PrimalSpace p :=
  { toFun := fun U ↦ mkPrimal (-primalTheta U) (primalZ U) (primalV U)
    map_add' := fun _ _ ↦ primalSpace_ext
      (by simp only [primalTheta_add, primalTheta_mkPrimal]; abel)
      (by simp only [primalZ_add, primalZ_mkPrimal])
      (by simp only [primalV_add, primalV_mkPrimal])
    map_smul' := fun _ _ ↦ primalSpace_ext
      (by simp only [primalTheta_smul, primalTheta_mkPrimal, smul_neg, RingHom.id_apply])
      (by simp only [primalZ_smul, primalZ_mkPrimal, RingHom.id_apply])
      (by simp only [primalV_smul, primalV_mkPrimal, RingHom.id_apply])
    cont := by
      rw [show (fun U : PrimalSpace p ↦ mkPrimal (-primalTheta U) (primalZ U) (primalV U)) =
        fun U ↦ WithLp.toLp 2 (-primalTheta U, WithLp.toLp 2 (primalZ U, primalV U))
        from funext fun U ↦ mkPrimal_def (-primalTheta U) (primalZ U) (primalV U)]
      exact (WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_primalTheta.neg.prodMk ((WithLp.prod_continuous_toLp 2 _ _).comp
          (continuous_primalZ.prodMk continuous_primalV))) }

/-- Definitional unfolding of `dualAdmmOpB`. -/
theorem dualAdmmOpB_def (p : ℕ) (U : PrimalSpace p) :
    dualAdmmOpB p U = mkPrimal (-primalTheta U) (primalZ U) (primalV U) := by rfl

/-- Simp evaluation of `dualAdmmOpB`. -/
@[simp, grind =]
theorem dualAdmmOpB_apply (p : ℕ) (U : PrimalSpace p) :
    dualAdmmOpB p U = mkPrimal (-primalTheta U) (primalZ U) (primalV U) := by rfl

/-- Right-hand side `c = (-S, 0, 0)` for the two-block linear constraint `A Y + B U = c`. -/
def dualAdmmRhs (S : SymMatrix p) : PrimalSpace p := mkPrimal (-S) 0 0

/-- Definitional unfolding of `dualAdmmRhs`. -/
theorem dualAdmmRhs_def (S : SymMatrix p) : dualAdmmRhs S = mkPrimal (-S) 0 0 := by rfl

/-- Block-2 objective `g(Ω, Γ, Λ) = dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ` on
`PrimalSpace p`. -/
def dualAdmmBlock2Obj (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (U : PrimalSpace p) : EReal :=
  dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta U) (primalZ U) (primalV U)

/-- Definitional unfolding of `dualAdmmBlock2Obj`. -/
theorem dualAdmmBlock2Obj_def (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (U : PrimalSpace p) :
    dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅ U =
      dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta U) (primalZ U) (primalV U) := by rfl

private lemma dualAdmmBlock2Obj_ne_bot (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
    (U : PrimalSpace p) :
    dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅ U ≠ ⊥ := by
  rw [dualAdmmBlock2Obj_def]
  exact dualMinObj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ _ _ _

/-- Explicit Hilbert adjoint `(dualAdmmOpA p).adjoint (Θ, Z, V) = Θ - Z - T V`. -/
theorem dualAdmmOpA_adjoint_apply (X : PrimalSpace p) :
    (dualAdmmOpA p).adjoint X = primalTheta X - primalZ X - symSumCLM p (primalV X) := by
  refine ext_inner_left ℝ fun Y ↦ ?_
  have hadj : ⟪Y, (dualAdmmOpA p).adjoint X⟫_ℝ = ⟪dualAdmmOpA p Y, X⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (dualAdmmOpA p) Y X
  rw [hadj, dualAdmmOpA_apply, inner_primalSpace, primalTheta_mkPrimal, primalZ_mkPrimal,
    primalV_mkPrimal, inner_neg_left, inner_neg_left,
    real_inner_comm (primalV X) (symSumAdjCLM p Y), ← inner_symSumCLM_eq, inner_sub_right,
    inner_sub_right, real_inner_comm (symSumCLM p _) Y]; ring

/-- Positive-definiteness identity `A* A Y = 6 • Y` (matching `2σI + σ T T* = 6σI ≻ 0`). -/
theorem dualAdmmOpA_adjoint_comp_self (Y : SymMatrix p) :
    (dualAdmmOpA p).adjoint (dualAdmmOpA p Y) = (6 : ℝ) • Y := by
  rw [dualAdmmOpA_adjoint_apply, dualAdmmOpA_apply, primalTheta_mkPrimal, primalZ_mkPrimal,
    primalV_mkPrimal, map_neg, symSumCLM_symSumAdjCLM]; module

/-- The block-1 operator `dualAdmmOpA p` is injective. -/
theorem injective_dualAdmmOpA (p : ℕ) : Function.Injective (dualAdmmOpA p) := fun Y₁ Y₂ h ↦
  smul_right_injective (SymMatrix p) (by norm_num : (6 : ℝ) ≠ 0) <| by
    dsimp only; rw [← dualAdmmOpA_adjoint_comp_self Y₁, ← dualAdmmOpA_adjoint_comp_self Y₂, h]

/-- Pointwise self-adjointness `(dualAdmmOpB p).adjoint X = dualAdmmOpB p X`. -/
theorem dualAdmmOpB_adjoint_apply (X : PrimalSpace p) :
    (dualAdmmOpB p).adjoint X = dualAdmmOpB p X := by
  refine ext_inner_left ℝ fun U ↦ ?_
  have hadj : ⟪U, (dualAdmmOpB p).adjoint X⟫_ℝ = ⟪dualAdmmOpB p U, X⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_right (dualAdmmOpB p) U X
  rw [hadj, dualAdmmOpB_apply, dualAdmmOpB_apply, inner_primalSpace, inner_primalSpace,
    primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal, primalTheta_mkPrimal,
    primalZ_mkPrimal, primalV_mkPrimal, inner_neg_left, inner_neg_right]

/-- `dualAdmmOpB p` is self-adjoint. -/
theorem dualAdmmOpB_adjoint (p : ℕ) : (dualAdmmOpB p).adjoint = dualAdmmOpB p :=
  ContinuousLinearMap.ext dualAdmmOpB_adjoint_apply

/-- Positive-definiteness identity `B* B U = U` (involution / isometry). -/
theorem dualAdmmOpB_adjoint_comp_self (U : PrimalSpace p) :
    (dualAdmmOpB p).adjoint (dualAdmmOpB p U) = U := by
  rw [dualAdmmOpB_adjoint_apply, dualAdmmOpB_apply, dualAdmmOpB_apply, primalTheta_mkPrimal,
    primalZ_mkPrimal, primalV_mkPrimal, neg_neg, mkPrimal_eta]

/-- The block-2 operator `dualAdmmOpB p` is injective. -/
theorem injective_dualAdmmOpB (p : ℕ) : Function.Injective (dualAdmmOpB p) := fun U₁ U₂ h ↦ by
  rw [← dualAdmmOpB_adjoint_comp_self U₁, ← dualAdmmOpB_adjoint_comp_self U₂, h]

/-- Linear residual formula `A Y + B (Ω, Γ, Λ) - c = (S - Ω + Y, Γ - Y, Λ - T* Y)`. -/
theorem dualAdmm_residual_eq (S Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualAdmmOpA p Y + dualAdmmOpB p (mkPrimal Ω Γ Λ) - dualAdmmRhs S =
      mkPrimal (S - Ω + Y) (Γ - Y) (Λ - symSumAdjCLM p Y) :=
  primalSpace_ext
    (by simp only [primalTheta_sub, primalTheta_add, dualAdmmOpA_apply, dualAdmmOpB_apply,
          dualAdmmRhs_def, primalTheta_mkPrimal]; abel)
    (by simp only [primalZ_sub, primalZ_add, dualAdmmOpA_apply, dualAdmmOpB_apply, dualAdmmRhs_def,
          primalZ_mkPrimal]; abel)
    (by simp only [primalV_sub, primalV_add, dualAdmmOpA_apply, dualAdmmOpB_apply, dualAdmmRhs_def,
          primalV_mkPrimal]; abel)

/-- Constraint equivalence `A Y + B (Ω, Γ, Λ) = c ↔ S - Ω + Y = 0 ∧ Γ - Y = 0 ∧ Λ - T* Y = 0`. -/
theorem dualAdmm_constraint_iff (S Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualAdmmOpA p Y + dualAdmmOpB p (mkPrimal Ω Γ Λ) = dualAdmmRhs S ↔
      S - Ω + Y = 0 ∧ Γ - Y = 0 ∧ Λ - symSumAdjCLM p Y = 0 := by
  rw [← sub_eq_zero, dualAdmm_residual_eq]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ primalSpace_ext
    (by rw [primalTheta_mkPrimal, primalTheta_zero, h1])
    (by rw [primalZ_mkPrimal, primalZ_zero, h2]) (by rw [primalV_mkPrimal, primalV_zero, h3])⟩
  · simpa [primalTheta_zero] using congrArg primalTheta h
  · simpa [primalZ_zero] using congrArg primalZ h
  · simpa [primalV_zero] using congrArg primalV h

private lemma lowerSemicontinuous_add_ereal {α : Type*} [TopologicalSpace α] {φ ψ : α → EReal}
    (hφ_lsc : LowerSemicontinuous φ) (hψ_lsc : LowerSemicontinuous ψ)
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hψ_bot : ∀ x, ψ x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ φ x + ψ x) := by
  intro x y hy
  induction y using EReal.rec with
  | bot => exact Filter.Eventually.of_forall fun z ↦
      bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hφ_bot z, hψ_bot z⟩)
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe t =>
    dsimp only at hy
    have hsum (a b : ℝ) (ha : (a : EReal) < φ x) (hb : (b : EReal) < ψ x) (ht : a + b = t) :
        ∀ᶠ z in 𝓝 x, (t : EReal) < φ z + ψ z := by
      filter_upwards [hφ_lsc x (a : EReal) ha, hψ_lsc x (b : EReal) hb] with z hz1 hz2
      rw [← ht, EReal.coe_add]; exact EReal.add_lt_add hz1 hz2
    induction h1 : φ x using EReal.rec with
    | bot => exact absurd h1 (hφ_bot x)
    | top =>
      obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < ψ x := by
        induction h2 : ψ x using EReal.rec with
        | bot => exact absurd h2 (hψ_bot x)
        | coe s => exact ⟨s - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        | top => exact ⟨0, EReal.coe_lt_top 0⟩
      exact hsum (t - r) r (h1 ▸ EReal.coe_lt_top _) hr (by ring)
    | coe r1 =>
      induction h2 : ψ x using EReal.rec with
      | bot => exact absurd h2 (hψ_bot x)
      | top =>
        exact hsum (r1 - 1) (t - (r1 - 1))
          (h1 ▸ EReal.coe_lt_coe_iff.mpr (by linarith)) (h2 ▸ EReal.coe_lt_top _) (by ring)
      | coe r2 =>
        rw [h1, h2, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff] at hy
        exact hsum (r1 - (r1 + r2 - t) / 2) (r2 - (r1 + r2 - t) / 2)
          (h1 ▸ EReal.coe_lt_coe_iff.mpr (by linarith))
          (h2 ▸ EReal.coe_lt_coe_iff.mpr (by linarith)) (by ring)

/-- For nonnegative penalty parameters, `dualAdmmBlock2Obj` is a proper extended-real function. -/
theorem isProper_dualAdmmBlock2Obj {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) :
    TauCeti.IsProper (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) := by
  classical
  refine TauCeti.isProper_iff.mpr
    ⟨dualAdmmBlock2Obj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅, mkPrimal (symOne p) 0 0, ?_⟩
  have hQ0 : glConjugate lam₁ (0 : SymMatrix p) = 0 := by
    rw [glConjugate_eq_ite, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simpa using h₁⟩ h]
  have hR0 : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
    rw [hubGroupConjugate_eq_ite, ite_eq_left_iff.mpr fun h ↦ absurd
      (fun V ↦ by simpa using hubGroupPenalty_nonneg (D := D) h₂ h₃ h₄ h₅ V) h]
  rw [dualAdmmBlock2Obj_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
    dualMinObj_def, symNegLogDet_symOne, hQ0, hR0, zero_add, zero_add, zero_sub,
    ← EReal.coe_natCast, ← EReal.coe_neg]
  exact EReal.coe_ne_top _

/-- `dualAdmmBlock2Obj` is lower semicontinuous on `PrimalSpace p`. -/
theorem lowerSemicontinuous_dualAdmmBlock2Obj (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) :
    LowerSemicontinuous (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) := by
  have h12 := lowerSemicontinuous_add_ereal
    (lowerSemicontinuous_symNegLogDet.comp (continuous_primalTheta (p := p)))
    ((lowerSemicontinuous_glConjugate lam₁).comp (continuous_primalZ (p := p)))
    (fun _ ↦ symNegLogDet_ne_bot _) (fun _ ↦ glConjugate_ne_bot _ _)
  have h123 := lowerSemicontinuous_add_ereal h12
    ((lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅).comp
      (continuous_primalV (p := p)))
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨symNegLogDet_ne_bot _, glConjugate_ne_bot _ _⟩)
    (fun _ ↦ hubGroupConjugate_ne_bot _ _ _ _ _ _)
  have h1234 := lowerSemicontinuous_add_ereal h123
    (lowerSemicontinuous_const :
      LowerSemicontinuous fun _ : PrimalSpace p ↦ ((-(p : ℝ) : ℝ) : EReal))
    (fun _ ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
      ⟨symNegLogDet_ne_bot _, glConjugate_ne_bot _ _⟩, hubGroupConjugate_ne_bot _ _ _ _ _ _⟩)
    (fun _ ↦ EReal.coe_ne_bot _)
  convert h1234 using 1; ext U
  rw [dualAdmmBlock2Obj_def, dualMinObj_def, sub_eq_add_neg, ← EReal.coe_natCast,
    ← EReal.coe_neg]; rfl

private lemma neg_mem_subdifferential_symNegLogDet_iff (Ω Θ : SymMatrix p) :
    -Θ ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) symNegLogDet Ω ↔
      (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef ∧ (Θ : Matrix (Fin p) (Fin p) ℝ).PosDef ∧
        (Θ : Matrix (Fin p) (Fin p) ℝ) * (Ω : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  constructor
  · intro hsub
    have hΩ_pd : (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef := (symNegLogDet_lt_top_iff Ω).mp
      (lt_top_iff_ne_top.mpr (TauCeti.ne_top_of_mem_subdifferential _ hsub))
    let Ωinv : SymMatrix p := symOfIsSymm (Matrix.isHermitian_iff_isSymm.mp hΩ_pd.inv.isHermitian)
    have hle_dir (H : SymMatrix p) : ⟪H, Ωinv⟫_ℝ ≤ ⟪H, Θ⟫_ℝ := by
      have hpath_cont : Continuous (fun t : ℝ ↦ (Ω + t • H : SymMatrix p)) :=
        continuous_induced_rng.mpr (show Continuous (fun t : ℝ ↦ (Ω : Matrix (Fin p) (Fin p) ℝ) +
          t • (H : Matrix (Fin p) (Fin p) ℝ)) by fun_prop)
      have hev_pd : ∀ᶠ t : ℝ in 𝓝 0,
          ((Ω + t • H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef :=
        ((Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin p) (𝕜 := ℝ)).preimage
          hpath_cont).mem_nhds (by
            change ((Ω + (0 : ℝ) • H : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ).PosDef
            simpa using hΩ_pd)
      have hderiv := (Matrix.hasDerivAt_log_det_add_smul hΩ_pd
        (H : Matrix (Fin p) (Fin p) ℝ)).tendsto_slope_zero_right
      rw [show ((Ω : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (H : Matrix (Fin p) (Fin p) ℝ)).trace =
        ⟪H, Ωinv⟫_ℝ by rw [selfAdjoint.inner_eq_trace_mul, coe_symOfIsSymm,
          Matrix.trace_mul_comm]] at hderiv
      refine le_of_tendsto hderiv ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_pd] with t ht hpd_t
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub
        (by rw [symNegLogDet_of_posDef hpd_t]; exact EReal.coe_ne_top _)
      rw [symNegLogDet_of_posDef hΩ_pd, symNegLogDet_of_posDef hpd_t, EReal.toReal_coe,
        EReal.toReal_coe, innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left,
        inner_neg_right, Submodule.coe_add, Submodule.coe_smul_of_tower] at hineq
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      rw [inv_mul_le_iff₀ (show (0 : ℝ) < t from ht)]; linarith
    have hΘ_eq : Θ = Ωinv := ext_inner_left ℝ fun H ↦ le_antisymm
      (by have h := hle_dir (-H); rw [inner_neg_left, inner_neg_left] at h; linarith) (hle_dir H)
    refine ⟨hΩ_pd, by rw [hΘ_eq, coe_symOfIsSymm]; exact hΩ_pd.inv, ?_⟩
    rw [hΘ_eq, coe_symOfIsSymm]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΩ_pd.det_pos.ne')
  · rintro ⟨hΩ_pd, _, hmul⟩
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (SymMatrix p))
      symNegLogDet_ne_bot (by rw [symNegLogDet_of_posDef hΩ_pd]; exact EReal.coe_ne_top _)).mpr
      fun Ω' hΩ'_top ↦ ?_
    have hΩ'_pd := (symNegLogDet_lt_top_iff Ω').mp (lt_top_iff_ne_top.mpr hΩ'_top)
    have htan := Matrix.log_det_le_add_trace_mul_sub hΩ_pd hΩ'_pd
    rw [Matrix.inv_eq_left_inv hmul, ← Submodule.coe_sub, Matrix.trace_mul_comm,
      ← selfAdjoint.inner_eq_trace_mul] at htan
    rw [symNegLogDet_of_posDef hΩ_pd, symNegLogDet_of_posDef hΩ'_pd, EReal.toReal_coe,
      EReal.toReal_coe, innerₗ_apply_apply, inner_neg_right]
    linarith [real_inner_comm Θ (Ω' - Ω)]

private lemma mem_subdifferential_fenchelConjugate_innerₗ_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hconv : Convex ℝ {q : H × ℝ | f q.1 ≤ q.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (y x : H) :
    x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) y ↔
      y ∈ TauCeti.subdifferential (innerₗ H) f x := by
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hconv hlsc hbot) x
  have hflip : (innerₗ H).flip = innerₗ H := by
    ext u v; simp only [LinearMap.flip_apply, innerₗ_apply_apply]; exact real_inner_comm u v
  have h := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H) (f := f) (x := x)
    (y := y) (by rwa [hflip])
  rwa [hflip] at h

private lemma mem_subdifferential_glConjugate_iff {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) (Γ Z : SymMatrix p) :
    Z ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) (glConjugate lam₁) Γ ↔
      Γ ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) (fun Z' ↦ (glPenalty lam₁ Z' : EReal)) Z :=
  funext (glConjugate_def lam₁) ▸ mem_subdifferential_fenchelConjugate_innerₗ_iff
    (convex_epigraph_glPenalty h₁) (lowerSemicontinuous_glPenalty lam₁) (fun _ ↦ EReal.coe_ne_bot _)
    Γ Z

private lemma mem_subdifferential_hubGroupConjugate_iff {D : Finset (Fin p)}
    {lam₂ lam₃ lam₄ lam₅ : ℝ} (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (Λ V : Matrix (Fin p) (Fin p) ℝ) :
    V ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) Λ ↔
      Λ ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) V :=
  funext (hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅) ▸
    mem_subdifferential_fenchelConjugate_innerₗ_iff
      (convex_epigraph_hubGroupPenalty (D := D) h₂ h₃ h₄ h₅)
      (lowerSemicontinuous_hubGroupPenalty D lam₂ lam₃ lam₄ lam₅) (fun _ ↦ EReal.coe_ne_bot _) Λ V

private lemma mem_subdifferential_dualAdmmBlock2Obj_iff (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (gΩ gΓ : SymMatrix p) (gΛ : Matrix (Fin p) (Fin p) ℝ) :
    mkPrimal gΩ gΓ gΛ ∈ TauCeti.subdifferential (innerₗ (PrimalSpace p))
        (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (mkPrimal Ω Γ Λ) ↔
      gΩ ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) symNegLogDet Ω ∧
      gΓ ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) (glConjugate lam₁) Γ ∧
      gΛ ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) Λ := by
  have hnt (Ω' Γ' : SymMatrix p) (Λ' : Matrix (Fin p) (Fin p) ℝ) :
      dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Ω' Γ' Λ') ≠ ⊤ ↔
        symNegLogDet Ω' ≠ ⊤ ∧ glConjugate lam₁ Γ' ≠ ⊤ ∧
          hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ' ≠ ⊤ := by
    rw [dualAdmmBlock2Obj_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal]
    exact dualMinObj_ne_top_iff D lam₁ lam₂ lam₃ lam₄ lam₅ Ω' Γ' Λ'
  have htoR (Ω' Γ' : SymMatrix p) (Λ' : Matrix (Fin p) (Fin p) ℝ) (h1 : symNegLogDet Ω' ≠ ⊤)
      (h2 : glConjugate lam₁ Γ' ≠ ⊤) (h3 : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ' ≠ ⊤) :
      (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅ (mkPrimal Ω' Γ' Λ')).toReal =
        (symNegLogDet Ω').toReal + (glConjugate lam₁ Γ').toReal +
          (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ').toReal - (p : ℝ) := by
    conv_lhs =>
      rw [dualAdmmBlock2Obj_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
        dualMinObj_def, ← EReal.coe_toReal h1 (symNegLogDet_ne_bot Ω'),
        ← EReal.coe_toReal h2 (glConjugate_ne_bot lam₁ Γ'),
        ← EReal.coe_toReal h3 (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ'),
        ← EReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe]
  constructor
  · intro hsub
    obtain ⟨h1, h2, h3⟩ := (hnt Ω Γ Λ).mp (TauCeti.ne_top_of_mem_subdifferential _ hsub)
    have hstep (Ω' Γ' : SymMatrix p) (Λ' : Matrix (Fin p) (Fin p) ℝ)
        (h1' : symNegLogDet Ω' ≠ ⊤) (h2' : glConjugate lam₁ Γ' ≠ ⊤)
        (h3' : hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ' ≠ ⊤) :
        (symNegLogDet Ω).toReal + (glConjugate lam₁ Γ).toReal +
          (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ).toReal +
          (⟪Ω' - Ω, gΩ⟫_ℝ + ⟪Γ' - Γ, gΓ⟫_ℝ + ⟪Λ' - Λ, gΛ⟫_ℝ) ≤
        (symNegLogDet Ω').toReal + (glConjugate lam₁ Γ').toReal +
          (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ').toReal := by
      have hU := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hsub
        ((hnt Ω' Γ' Λ').mpr ⟨h1', h2', h3'⟩)
      rw [htoR Ω Γ Λ h1 h2 h3, htoR Ω' Γ' Λ' h1' h2' h3', innerₗ_apply_apply,
        inner_primalSpace] at hU
      simp only [primalTheta_sub, primalZ_sub, primalV_sub, primalTheta_mkPrimal, primalZ_mkPrimal,
        primalV_mkPrimal] at hU; linarith
    refine ⟨(TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ symNegLogDet_ne_bot h1).mpr
        fun Ω' hΩ' ↦ by
          have := hstep Ω' Γ Λ hΩ' h2 h3; simp only [sub_self, inner_zero_left] at this
          rw [innerₗ_apply_apply]; linarith,
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (glConjugate_ne_bot lam₁) h2).mpr
        fun Γ' hΓ' ↦ by
          have := hstep Ω Γ' Λ h1 hΓ' h3; simp only [sub_self, inner_zero_left] at this
          rw [innerₗ_apply_apply]; linarith,
      (TauCeti.mem_subdifferential_iff_forall_toReal_add_le _
        (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅) h3).mpr fun Λ' hΛ' ↦ by
          have := hstep Ω Γ Λ' h1 h2 hΛ'; simp only [sub_self, inner_zero_left] at this
          rw [innerₗ_apply_apply]; linarith⟩
  · rintro ⟨hgΩ, hgΓ, hgΛ⟩
    have h1 := TauCeti.ne_top_of_mem_subdifferential _ hgΩ
    have h2 := TauCeti.ne_top_of_mem_subdifferential _ hgΓ
    have h3 := TauCeti.ne_top_of_mem_subdifferential _ hgΛ
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (PrimalSpace p))
      (dualAdmmBlock2Obj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅)
      ((hnt Ω Γ Λ).mpr ⟨h1, h2, h3⟩)).mpr fun U hU ↦ ?_
    rw [← mkPrimal_eta U] at hU ⊢; obtain ⟨h1', h2', h3'⟩ := (hnt _ _ _).mp hU
    have hi1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hgΩ h1'
    have hi2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hgΓ h2'
    have hi3 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential _ hgΛ h3'
    rw [innerₗ_apply_apply] at hi1 hi2 hi3
    rw [htoR Ω Γ Λ h1 h2 h3, htoR _ _ _ h1' h2' h3', innerₗ_apply_apply, inner_primalSpace]
    simp only [primalTheta_sub, primalZ_sub, primalV_sub, primalTheta_mkPrimal, primalZ_mkPrimal,
      primalV_mkPrimal]; linarith

/-- Equivalence between two-block ADMM KKT optimality and the DHGL KKT system `IsDhglKKT`. -/
theorem isTwoBlockAdmmKKT_iff_isDhglKKT (S : SymMatrix p) (D : Finset (Fin p))
    {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    Optimization.IsTwoBlockAdmmKKT (fun _ : SymMatrix p ↦ (0 : EReal))
        (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (dualAdmmOpA p) (dualAdmmOpB p)
        (dualAdmmRhs S) Y (mkPrimal Ω Γ Λ) (mkPrimal Θ Z V) ↔
      Γ = Y ∧ Λ = symSumAdjCLM p Y ∧ IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω := by
  have hsub0 (ξ : SymMatrix p) :
      ξ ∈ TauCeti.subdifferential (innerₗ (SymMatrix p)) (fun _ : SymMatrix p ↦ (0 : EReal)) Y ↔
        ξ = 0 := by
    rw [show (fun _ : SymMatrix p ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    refine ⟨fun h ↦ ext_inner_left ℝ fun H ↦ ?_, by rintro rfl _; simp [innerₗ_apply_apply]⟩
    have hle (H' : SymMatrix p) : ⟪H', ξ⟫_ℝ ≤ 0 := by simpa [innerₗ_apply_apply] using h (Y + H')
    rw [inner_zero_right]
    exact le_antisymm (hle H) (by have hn := hle (-H); rw [inner_neg_left] at hn; linarith)
  refine (Optimization.isTwoBlockAdmmKKT_iff (f := fun _ : SymMatrix p ↦ (0 : EReal))
    (g := dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (A := dualAdmmOpA p) (B := dualAdmmOpB p)
    (c := dualAdmmRhs S) (yBar := Y) (zBar := mkPrimal Ω Γ Λ) (xBar := mkPrimal Θ Z V)).trans ?_
  set g := dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅
  change (0 : EReal) ≠ ⊤ ∧ (0 : EReal) ≠ ⊥ ∧ g (mkPrimal Ω Γ Λ) ≠ ⊤ ∧ g (mkPrimal Ω Γ Λ) ≠ ⊥ ∧
    (dualAdmmOpA p).adjoint (mkPrimal Θ Z V) ∈
      TauCeti.subdifferential (innerₗ (SymMatrix p)) (fun _ : SymMatrix p ↦ (0 : EReal)) Y ∧
    (dualAdmmOpB p).adjoint (mkPrimal Θ Z V) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace p)) g (mkPrimal Ω Γ Λ) ∧
    dualAdmmOpA p Y + dualAdmmOpB p (mkPrimal Ω Γ Λ) = dualAdmmRhs S ↔ _
  dsimp only [g]
  rw [dualAdmmOpA_adjoint_apply, dualAdmmOpB_adjoint_apply, dualAdmmOpB_apply,
    primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal, hsub0,
    mem_subdifferential_dualAdmmBlock2Obj_iff, neg_mem_subdifferential_symNegLogDet_iff,
    mem_subdifferential_glConjugate_iff h₁, mem_subdifferential_hubGroupConjugate_iff h₂ h₃ h₄ h₅,
    dualAdmm_constraint_iff, isDhglKKT_iff]
  constructor
  · rintro ⟨_, _, _, _, hA0, ⟨⟨hΩ_pd, hΘ_pd, hmul⟩, hsubQ, hsubR⟩, hSΩY, hΓY, hΛY⟩
    rcases (sub_eq_zero.mp hΓY).symm with rfl; rcases sub_eq_zero.mp hΛY with rfl
    refine ⟨rfl, rfl, ?_, hSΩY, hmul, hsubQ, hsubR, hΘ_pd.posSemidef, hΩ_pd.posSemidef⟩
    rw [sub_sub, sub_eq_zero] at hA0; exact hA0.symm
  · rintro ⟨hΓ, hΛ, hdecomp, hSΩY, hmul, hsubQ, hsubR, hΘ_psd, hΩ_psd⟩
    rcases hΓ.symm with rfl; rcases hΛ with rfl
    have hkkt : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω :=
      (isDhglKKT_iff ..).mpr ⟨hdecomp, hSΩY, hmul, hsubQ, hsubR, hΘ_psd, hΩ_psd⟩
    have hg_top : dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅
        (mkPrimal Ω Y (symSumAdjCLM p Y)) ≠ ⊤ := by
      rw [dualAdmmBlock2Obj_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
        dualMinObj_ne_top_iff]
      exact ⟨by rw [symNegLogDet_of_posDef hkkt.posDef_omega]; exact EReal.coe_ne_top _,
        glConjugate_def lam₁ Y ▸ TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hsubQ,
        hubGroupConjugate_def D lam₂ lam₃ lam₄ lam₅ _ ▸
          TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hsubR⟩
    refine ⟨EReal.zero_ne_top, EReal.zero_ne_bot, hg_top,
      dualAdmmBlock2Obj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ _,
      by rw [← hdecomp]; abel, ⟨⟨hkkt.posDef_omega, hkkt.posDef_theta, hmul⟩, hsubQ, hsubR⟩,
      hSΩY, sub_self Y, sub_self (symSumAdjCLM p Y)⟩

/-- Every `IsDualAdmmSeq` satisfies the two-block ADMM subdifferential iterate predicate
`Optimization.IsTwoBlockAdmmSeq`. -/
theorem isTwoBlockAdmmSeq_of_isDualAdmmSeq {S : SymMatrix p} {D : Finset (Fin p)}
    {lam₁ lam₂ lam₃ lam₄ lam₅ σ τ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃)
    (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅) (hσ : 0 < σ) {X_D : ℕ → DualSpace p}
    {X_P : ℕ → PrimalSpace p}
    (hseq : IsDualAdmmSeq S D lam₁ lam₂ lam₃ lam₄ lam₅ σ τ X_D X_P) :
    Optimization.IsTwoBlockAdmmSeq (fun _ : SymMatrix p ↦ (0 : EReal))
      (dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (dualAdmmOpA p) (dualAdmmOpB p)
      (dualAdmmRhs S) σ τ (fun k ↦ dualY (X_D k))
      (fun k ↦ mkPrimal (dualOmega (X_D k)) (dualGamma (X_D k)) (dualLambda (X_D k))) X_P := by
  refine (Optimization.isTwoBlockAdmmSeq_iff (f := fun _ : SymMatrix p ↦ (0 : EReal))
    (g := dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅) (A := dualAdmmOpA p) (B := dualAdmmOpB p)
    (c := dualAdmmRhs S) (σ := σ) (τ := τ) (y := fun k ↦ dualY (X_D k))
    (z := fun k ↦ mkPrimal (dualOmega (X_D k)) (dualGamma (X_D k)) (dualLambda (X_D k)))
    (x := X_P)).mpr fun k ↦ ?_
  set g := dualAdmmBlock2Obj D lam₁ lam₂ lam₃ lam₄ lam₅
  set y1 := dualY (X_D (k + 1))
  set U0 := mkPrimal (dualOmega (X_D k)) (dualGamma (X_D k)) (dualLambda (X_D k))
  set U1 := mkPrimal (dualOmega (X_D (k + 1))) (dualGamma (X_D (k + 1))) (dualLambda (X_D (k + 1)))
  change (0 : EReal) ≠ ⊤ ∧ (0 : EReal) ≠ ⊥ ∧ g U1 ≠ ⊤ ∧ g U1 ≠ ⊥ ∧
    (dualAdmmOpA p).adjoint (X_P k - σ • (dualAdmmOpA p y1 + dualAdmmOpB p U0 - dualAdmmRhs S)) ∈
      TauCeti.subdifferential (innerₗ (SymMatrix p)) (fun _ : SymMatrix p ↦ (0 : EReal)) y1 ∧
    (dualAdmmOpB p).adjoint (X_P k - σ • (dualAdmmOpA p y1 + dualAdmmOpB p U1 - dualAdmmRhs S)) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace p)) g U1 ∧
    X_P (k + 1) = X_P k - (τ * σ) • (dualAdmmOpA p y1 + dualAdmmOpB p U1 - dualAdmmRhs S)
  obtain ⟨hY, hΩ, hΓ, hΛ, hΘ, hZ, hV⟩ := (isDualAdmmSeq_iff.mp hseq) k
  have hΩ_pd : (dualOmega (X_D (k + 1)) : Matrix (Fin p) (Fin p) ℝ).PosDef :=
    hΩ ▸ posDef_phiPlus (inv_pos.mpr hσ) _
  have hΓ_eq : dualGamma (X_D (k + 1)) =
      TauCeti.proximalMap (glConjugate lam₁) 1 (y1 + σ⁻¹ • primalZ (X_P k)) := by
    rw [hΓ, inv_mul_glConjugate_eq hσ]
  have hΛ_eq : dualLambda (X_D (k + 1)) =
      TauCeti.proximalMap (hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) 1
        (symSumAdjCLM p y1 + σ⁻¹ • primalV (X_P k)) := by
    rw [hΛ, inv_mul_hubGroupConjugate_eq D hσ]
  have hg_top : g U1 ≠ ⊤ := by
    dsimp only [g, U1]
    rw [dualAdmmBlock2Obj_def, primalTheta_mkPrimal, primalZ_mkPrimal, primalV_mkPrimal,
      dualMinObj_ne_top_iff]
    exact ⟨by rw [symNegLogDet_of_posDef hΩ_pd]; exact EReal.coe_ne_top _,
      hΓ_eq ▸ TauCeti.apply_proximalMap_ne_top (isProper_glConjugate h₁)
        (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) zero_lt_one _,
      hΛ_eq ▸ TauCeti.apply_proximalMap_ne_top (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
        (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
        (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) zero_lt_one _⟩
  refine ⟨EReal.zero_ne_top, EReal.zero_ne_bot, hg_top,
    dualAdmmBlock2Obj_ne_bot D lam₁ lam₂ lam₃ lam₄ lam₅ U1, ?_, ?_, ?_⟩
  · have hA0 : (dualAdmmOpA p).adjoint
        (X_P k - σ • (dualAdmmOpA p y1 + dualAdmmOpB p U0 - dualAdmmRhs S)) = 0 := by
      dsimp only [U0]
      rw [dualAdmm_residual_eq, dualAdmmOpA_adjoint_apply, primalTheta_sub, primalZ_sub,
        primalV_sub, primalTheta_smul, primalZ_smul, primalV_smul, primalTheta_mkPrimal,
        primalZ_mkPrimal, primalV_mkPrimal, map_sub, map_smul, map_sub, symSumCLM_symSumAdjCLM]
      have hlin : (primalTheta (X_P k) - σ • (S - dualOmega (X_D k) + y1)) -
          (primalZ (X_P k) - σ • (dualGamma (X_D k) - y1)) -
          (symSumCLM p (primalV (X_P k)) - σ • (symSumCLM p (dualLambda (X_D k)) - (4 : ℝ) • y1)) =
          (primalTheta (X_P k) - primalZ (X_P k) - symSumCLM p (primalV (X_P k))) +
            σ • (dualGamma (X_D k) + symSumCLM p (dualLambda (X_D k)) - (S - dualOmega (X_D k))) -
            (6 * σ) • y1 := by module
      have h6σ : (6 * σ) * (1 / (6 * σ)) = 1 := by field_simp [hσ.ne']
      have h6 : (6 * σ) * (1 / 6 : ℝ) = σ := by ring
      rw [hlin, show y1 = dualAdmmYUpdate σ S (dualOmega (X_D k)) (dualGamma (X_D k))
        (dualLambda (X_D k)) (primalTheta (X_P k)) (primalZ (X_P k)) (primalV (X_P k)) from hY,
        dualAdmmYUpdate_def, smul_add, smul_smul, smul_smul, h6σ, h6, one_smul]; module
    rw [hA0, show (fun _ : SymMatrix p ↦ (0 : EReal)) = fun _ ↦ ((0 : ℝ) : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    intro _; simp [innerₗ_apply_apply]
  · dsimp only [g, U1]
    rw [dualAdmm_residual_eq, dualAdmmOpB_adjoint_apply, dualAdmmOpB_apply, primalTheta_sub,
      primalZ_sub, primalV_sub, primalTheta_smul, primalZ_smul, primalV_smul, primalTheta_mkPrimal,
      primalZ_mkPrimal, primalV_mkPrimal, mem_subdifferential_dualAdmmBlock2Obj_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential isProper_symNegLogDet
        convex_epigraph_symNegLogDet lowerSemicontinuous_symNegLogDet
        (Real.toNNReal_pos.mpr (inv_pos.mpr hσ)) (S + y1 - σ⁻¹ • primalTheta (X_P k))
      rw [proximalMap_symNegLogDet (inv_pos.mpr hσ), Real.coe_toNNReal σ⁻¹ (inv_pos.mpr hσ).le,
        inv_inv, ← hΩ] at hsub
      convert hsub using 1
      rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; module
    · have hsub := subdifferential_cone_smul (glConjugate_zero_or_top lam₁) hσ
        (TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_glConjugate h₁)
          (convex_epigraph_glConjugate lam₁) (lowerSemicontinuous_glConjugate lam₁) zero_lt_one
          (y1 + σ⁻¹ • primalZ (X_P k)))
      rw [NNReal.coe_one, inv_one, one_smul, ← hΓ_eq] at hsub
      convert hsub using 1
      rw [smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; module
    · have hsub := subdifferential_cone_smul (hubGroupConjugate_zero_or_top D lam₂ lam₃ lam₄ lam₅)
        hσ (TauCeti.smul_sub_proximalMap_mem_subdifferential
          (isProper_hubGroupConjugate h₂ h₃ h₄ h₅)
          (convex_epigraph_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅)
          (lowerSemicontinuous_hubGroupConjugate D lam₂ lam₃ lam₄ lam₅) zero_lt_one
          (symSumAdjCLM p y1 + σ⁻¹ • primalV (X_P k)))
      rw [NNReal.coe_one, inv_one, one_smul, ← hΛ_eq] at hsub
      convert hsub using 1
      rw [smul_sub, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]; module
  · dsimp only [U1]; rw [dualAdmm_residual_eq]
    exact primalSpace_ext (by rw [primalTheta_sub, primalTheta_smul, primalTheta_mkPrimal, hΘ])
      (by rw [primalZ_sub, primalZ_smul, primalZ_mkPrimal, hZ])
      (by rw [primalV_sub, primalV_smul, primalV_mkPrimal, hV])

end TwoBlockOperators

end Papers.arxiv_2308_08852
