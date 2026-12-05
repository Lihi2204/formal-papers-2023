module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Ochal, Wiktor Prządka, Mircea Sofonea,
   and Domingo A. Tarzia, "Modelling, Analysis and Numerical Simulation of a Spring-Rods System
   with Unilateral Constraints", arXiv:2309.04365 (v1), https://arxiv.org/abs/2309.04365.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Variational.Quasivariational.Penalty
public import Papers.arxiv_2309_04365.WellPosedness
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Penalty Approximation and Mechanical Rigid-Spring Limits

This file formalizes Section 5 and the Section 2 force-convergence
counterexample wrapper of Anna Ochal, Wiktor Prządka, Mircea Sofonea, and Domingo A. Tarzia,
*Modelling, Analysis and Numerical Simulation of a Spring-Rods System with Unilateral Constraints*
(`arXiv:2309.04365v1`).

## Main declarations

* `Papers.arxiv_2309_04365.IsSpringPenaltyFunction`,
  `Papers.arxiv_2309_04365.IsPenaltyZeroAbove`, `Papers.arxiv_2309_04365.IsPenaltyZeroBelow`,
  `Papers.arxiv_2309_04365.IsPenaltyZeroAtNatLen`,
  `Papers.arxiv_2309_04365.compressionPenaltyFn`,
  `Papers.arxiv_2309_04365.extensionPenaltyFn`,
  `Papers.arxiv_2309_04365.bilateralPenaltyFn`:
  penalty function hypotheses `\eqref{qc}`, zero-locus regimes `\eqref{qqq}`(i)–(iii), and
  concrete realizations `\eqref{qq}`, `\eqref{qqn}`, and `r ↦ 2l - r`.
* `Papers.arxiv_2309_04365.springPenaltyOp`,
  `Papers.arxiv_2309_04365.inner_springPenaltyOp_eq`,
  `Papers.arxiv_2309_04365.inner_springPenaltyOp_eq_springLength`,
  `Papers.arxiv_2309_04365.monotone_springPenaltyOp`,
  `Papers.arxiv_2309_04365.lipschitz_springPenaltyOp`:
  Riesz-represented spring penalty operator `G : V → V` (`\eqref{Gp}`–`\eqref{GG}`).
* `Papers.arxiv_2309_04365.IsPenalizedSpringRodsSol`,
  `Papers.arxiv_2309_04365.existsUnique_isPenalizedSpringRodsSol`,
  `Papers.arxiv_2309_04365.rigidCompressionSet`,
  `Papers.arxiv_2309_04365.rigidExtensionSet`,
  `Papers.arxiv_2309_04365.rigidSpringSet`,
  `Papers.arxiv_2309_04365.IsRigidCompressionVariationalSol`,
  `Papers.arxiv_2309_04365.IsRigidExtensionVariationalSol`,
  `Papers.arxiv_2309_04365.IsRigidSpringVariationalSol`:
  penalized problem `𝒫_V^n` (`\eqref{1m}`–`\eqref{2m}`), limit constraint sets `K'`, `K''`, `K'''`
  (`\eqref{Kp}`–`\eqref{Kppp}`), and unique solvability of `𝒫'_V`, `𝒫''_V`, and `𝒫'''_V`.
* `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidCompression`,
  `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidExtension`,
  `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidSpring`,
  `Papers.arxiv_2309_04365.doubleProjCompressionPenaltyOp`:
  strong convergence Theorem 5 (`\label{t2}`, parts a, b, c) and double-projection penalty
  instantiation on `(K, K')`.
* `Papers.arxiv_2309_04365.IsPenalizedStrongContactSol`,
  `Papers.arxiv_2309_04365.IsRigidCompressionStrongContactSol`,
  `Papers.arxiv_2309_04365.IsRigidExtensionStrongContactSol`,
  `Papers.arxiv_2309_04365.IsRigidSpringStrongContactSol`,
  `Papers.arxiv_2309_04365.not_tendsto_penalized_of_const_force_offset`:
  strong contact boundary conditions `\eqref{2.4a}`–`\eqref{2.4d}`, variational derivations, and
  necessity of force convergence in Theorem 2.

## Source correspondence

* Section 2, Theorem 2 force-convergence necessity:
  `Papers.arxiv_2309_04365.not_tendsto_penalized_of_const_force_offset`.
* Section 5, penalty function assumptions `\label{qc}`, zero regimes `\label{qqq}`, and examples
  `\label{qq}`, `\label{qqn}`: `Papers.arxiv_2309_04365.IsSpringPenaltyFunction`,
  `Papers.arxiv_2309_04365.IsPenaltyZeroAbove`, `Papers.arxiv_2309_04365.IsPenaltyZeroBelow`,
  `Papers.arxiv_2309_04365.IsPenaltyZeroAtNatLen`,
  `Papers.arxiv_2309_04365.compressionPenaltyFn`,
  `Papers.arxiv_2309_04365.extensionPenaltyFn`,
  `Papers.arxiv_2309_04365.bilateralPenaltyFn`.
* Section 5, penalty operator `G`:
  `Papers.arxiv_2309_04365.springPenaltyOp`,
  `Papers.arxiv_2309_04365.inner_springPenaltyOp_eq`,
  `Papers.arxiv_2309_04365.inner_springPenaltyOp_eq_springLength`,
  `Papers.arxiv_2309_04365.monotone_springPenaltyOp`,
  `Papers.arxiv_2309_04365.lipschitz_springPenaltyOp`.
* Section 5, Theorem 5 (`\label{t2}`, parts a, b, c) and strong boundary interpretations
  `\label{2.4a}`–`\label{2.4d}`:
  `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidCompression`,
  `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidExtension`,
  `Papers.arxiv_2309_04365.tendsto_isPenalizedSpringRodsSol_rigidSpring`,
  `Papers.arxiv_2309_04365.isPenalizedSpringRodsSol_of_isPenalizedStrongContactSol`,
  `isRigidCompressionVariationalSol_of_isRigidCompressionStrongContactSol`,
  `Papers.arxiv_2309_04365.isRigidExtensionVariationalSol_of_isRigidExtensionStrongContactSol`,
  `Papers.arxiv_2309_04365.isRigidSpringVariationalSol_of_isRigidSpringStrongContactSol`.

## Formalization Notes

* In Section 5, equation `(\ref{2.4c})` writes the upper-obstacle Signorini condition at
  `\theta(u) = 2l` as `\sigma_1(-l) = \sigma_2(l) \le -p(\theta(u))`. Because admissible test
  fields in `K''` satisfy `\theta(v) \le 2l = \theta(u)`, variational compatibility requires a
  tensile reaction `\sigma_1(-l) = \sigma_2(l) \ge -p(\theta(u))` at `\theta(u) = 2l` (verified in
  `isRigidExtensionVariationalSol_of_isRigidExtensionStrongContactSol`; the printed `\le` sign fails
  as shown in `not_isRigidExtensionVariationalSol_of_le_at_natLen`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_04365

open MeasureTheory Set Filter TopologicalSpace PaperLib.Variational
open scoped ENNReal InnerProductSpace Topology

/-! ### Penalty function assumptions `\eqref{qc}` and zero-locus regimes `\eqref{qqq}` -/

/-- Penalty function hypotheses `\eqref{qc}`: `L_q > 0`, `L_q`-Lipschitz continuity on `ℝ`,
antitonicity `(q(r₁) - q(r₂))(r₁ - r₂) ≤ 0`, `q(r) ≥ 0` for `r ≤ 2l`, and `q(r) ≤ 0` for
`r ≥ 2l`. -/
@[expose] def IsSpringPenaltyFunction (l L_q : ℝ) (q : ℝ → ℝ) : Prop :=
  0 < L_q ∧
    (∀ r₁ r₂ : ℝ, |q r₁ - q r₂| ≤ L_q * |r₁ - r₂|) ∧
    (∀ r₁ r₂ : ℝ, (q r₁ - q r₂) * (r₁ - r₂) ≤ 0) ∧
    (∀ r : ℝ, r ≤ 2 * l → 0 ≤ q r) ∧
    (∀ r : ℝ, 2 * l ≤ r → q r ≤ 0)

theorem isSpringPenaltyFunction_def (l L_q : ℝ) (q : ℝ → ℝ) :
    IsSpringPenaltyFunction l L_q q =
      (0 < L_q ∧ (∀ r₁ r₂ : ℝ, |q r₁ - q r₂| ≤ L_q * |r₁ - r₂|) ∧
        (∀ r₁ r₂ : ℝ, (q r₁ - q r₂) * (r₁ - r₂) ≤ 0) ∧
        (∀ r : ℝ, r ≤ 2 * l → 0 ≤ q r) ∧ (∀ r : ℝ, 2 * l ≤ r → q r ≤ 0)) := rfl

@[simp, grind =]
theorem isSpringPenaltyFunction_iff (l L_q : ℝ) (q : ℝ → ℝ) :
    IsSpringPenaltyFunction l L_q q ↔
      0 < L_q ∧ (∀ r₁ r₂ : ℝ, |q r₁ - q r₂| ≤ L_q * |r₁ - r₂|) ∧
        (∀ r₁ r₂ : ℝ, (q r₁ - q r₂) * (r₁ - r₂) ≤ 0) ∧
        (∀ r : ℝ, r ≤ 2 * l → 0 ≤ q r) ∧ (∀ r : ℝ, 2 * l ≤ r → q r ≤ 0) := Iff.rfl

/-- Every penalty function satisfying `\eqref{qc}` vanishes at `2l`. -/
theorem IsSpringPenaltyFunction.apply_two_mul_eq_zero {l L_q : ℝ} {q : ℝ → ℝ}
    (hq : IsSpringPenaltyFunction l L_q q) : q (2 * l) = 0 := by
  linarith [hq.2.2.2.1 (2 * l) le_rfl, hq.2.2.2.2 (2 * l) le_rfl]

/-- Every penalty function satisfying `\eqref{qc}` is antitone on `ℝ`. -/
theorem IsSpringPenaltyFunction.antitone {l L_q : ℝ} {q : ℝ → ℝ}
    (hq : IsSpringPenaltyFunction l L_q q) : Antitone q := by
  intro r₁ r₂ hr
  rcases hr.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hprod := hq.2.2.1 r₁ r₂
    have hneg : r₁ - r₂ < 0 := sub_neg.mpr hlt
    nlinarith

/-- Zero-locus regime `\eqref{qqq}`(i): `q(r) = 0 ↔ 2l ≤ r`. -/
@[expose] def IsPenaltyZeroAbove (l : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, q r = 0 ↔ 2 * l ≤ r

theorem isPenaltyZeroAbove_def (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroAbove l q = (∀ r : ℝ, q r = 0 ↔ 2 * l ≤ r) := rfl

@[simp, grind =]
theorem isPenaltyZeroAbove_iff (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroAbove l q ↔ ∀ r : ℝ, q r = 0 ↔ 2 * l ≤ r := Iff.rfl

/-- Zero-locus regime `\eqref{qqq}`(ii): `q(r) = 0 ↔ r ≤ 2l`. -/
@[expose] def IsPenaltyZeroBelow (l : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, q r = 0 ↔ r ≤ 2 * l

theorem isPenaltyZeroBelow_def (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroBelow l q = (∀ r : ℝ, q r = 0 ↔ r ≤ 2 * l) := rfl

@[simp, grind =]
theorem isPenaltyZeroBelow_iff (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroBelow l q ↔ ∀ r : ℝ, q r = 0 ↔ r ≤ 2 * l := Iff.rfl

/-- Zero-locus regime `\eqref{qqq}`(iii): `q(r) = 0 ↔ r = 2l`. -/
@[expose] def IsPenaltyZeroAtNatLen (l : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, q r = 0 ↔ r = 2 * l

theorem isPenaltyZeroAtNatLen_def (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroAtNatLen l q = (∀ r : ℝ, q r = 0 ↔ r = 2 * l) := rfl

@[simp, grind =]
theorem isPenaltyZeroAtNatLen_iff (l : ℝ) (q : ℝ → ℝ) :
    IsPenaltyZeroAtNatLen l q ↔ ∀ r : ℝ, q r = 0 ↔ r = 2 * l := Iff.rfl

/-- Concrete compression penalty function `\eqref{qq}`: `2l - r` if `r < 2l`, else `0`. -/
@[expose] def compressionPenaltyFn (l r : ℝ) : ℝ :=
  if r < 2 * l then 2 * l - r else 0

theorem compressionPenaltyFn_def (l r : ℝ) :
    compressionPenaltyFn l r = if r < 2 * l then 2 * l - r else 0 := rfl

@[simp, grind =]
theorem compressionPenaltyFn_apply (l r : ℝ) :
    compressionPenaltyFn l r = if r < 2 * l then 2 * l - r else 0 := rfl

theorem isSpringPenaltyFunction_compressionPenaltyFn (l : ℝ) :
    IsSpringPenaltyFunction l 1 (compressionPenaltyFn l) := by
  refine ⟨zero_lt_one, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [compressionPenaltyFn_apply]
    split_ifs with h1 h2 h2
    · rw [one_mul, show (2 * l - r₁) - (2 * l - r₂) = -(r₁ - r₂) by ring, abs_neg]
    · rw [sub_zero, one_mul, abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [zero_sub, abs_neg, one_mul, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · simp
  · simp only [compressionPenaltyFn_apply]
    split_ifs with h1 h2 h2 <;> nlinarith [sq_nonneg (r₁ - r₂)]
  · simp only [compressionPenaltyFn_apply]; split_ifs with h <;> linarith
  · simp only [compressionPenaltyFn_apply, not_lt.mpr hr, ↓reduceIte, le_rfl]

theorem isPenaltyZeroAbove_compressionPenaltyFn (l : ℝ) :
    IsPenaltyZeroAbove l (compressionPenaltyFn l) := by
  intro r; simp only [compressionPenaltyFn_apply]
  split_ifs with h <;> constructor <;> intro h0 <;> linarith

/-- Concrete extension penalty function `\eqref{qqn}`: `0` if `r < 2l`, else `2l - r`. -/
@[expose] def extensionPenaltyFn (l r : ℝ) : ℝ :=
  if r < 2 * l then 0 else 2 * l - r

theorem extensionPenaltyFn_def (l r : ℝ) :
    extensionPenaltyFn l r = if r < 2 * l then 0 else 2 * l - r := rfl

@[simp, grind =]
theorem extensionPenaltyFn_apply (l r : ℝ) :
    extensionPenaltyFn l r = if r < 2 * l then 0 else 2 * l - r := rfl

theorem isSpringPenaltyFunction_extensionPenaltyFn (l : ℝ) :
    IsSpringPenaltyFunction l 1 (extensionPenaltyFn l) := by
  refine ⟨zero_lt_one, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [extensionPenaltyFn_apply]
    split_ifs with h1 h2 h2
    · simp
    · rw [zero_sub, abs_neg, one_mul, abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
      linarith
    · rw [sub_zero, one_mul, abs_of_nonpos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [one_mul, show (2 * l - r₁) - (2 * l - r₂) = -(r₁ - r₂) by ring, abs_neg]
  · simp only [extensionPenaltyFn_apply]
    split_ifs with h1 h2 h2 <;> nlinarith [sq_nonneg (r₁ - r₂)]
  · simp only [extensionPenaltyFn_apply]; split_ifs with h <;> linarith
  · simp only [extensionPenaltyFn_apply, not_lt.mpr hr, ↓reduceIte]; linarith

theorem isPenaltyZeroBelow_extensionPenaltyFn (l : ℝ) :
    IsPenaltyZeroBelow l (extensionPenaltyFn l) := by
  intro r; simp only [extensionPenaltyFn_apply]
  split_ifs with h <;> constructor <;> intro h0 <;> linarith

/-- Bilateral linear penalty function `q(r) = 2l - r`. -/
@[expose] def bilateralPenaltyFn (l r : ℝ) : ℝ := 2 * l - r

theorem bilateralPenaltyFn_def (l r : ℝ) : bilateralPenaltyFn l r = 2 * l - r := rfl

@[simp, grind =]
theorem bilateralPenaltyFn_apply (l r : ℝ) : bilateralPenaltyFn l r = 2 * l - r := rfl

theorem isSpringPenaltyFunction_bilateralPenaltyFn (l : ℝ) :
    IsSpringPenaltyFunction l 1 (bilateralPenaltyFn l) := by
  refine ⟨zero_lt_one, fun r₁ r₂ ↦ ?_, fun r₁ r₂ ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [bilateralPenaltyFn_apply, one_mul]
    rw [show (2 * l - r₁) - (2 * l - r₂) = -(r₁ - r₂) by ring, abs_neg]
  · simp only [bilateralPenaltyFn_apply]; nlinarith [sq_nonneg (r₁ - r₂)]
  · simp only [bilateralPenaltyFn_apply]; linarith
  · simp only [bilateralPenaltyFn_apply]; linarith

theorem isPenaltyZeroAtNatLen_bilateralPenaltyFn (l : ℝ) :
    IsPenaltyZeroAtNatLen l (bilateralPenaltyFn l) := by
  intro r; simp only [bilateralPenaltyFn_apply]; constructor <;> intro h <;> linarith

/-! ### Riesz-represented spring penalty operator `G : V → V` (`\eqref{Gp}`–`\eqref{GG}`) -/

section PenaltyOperator

variable {a b l : ℝ} (ha : a < -l) (hb : l < b)

/-- Riesz-represented spring penalty operator `G : V → V` (`\eqref{Gp}`). -/
@[expose] def springPenaltyOp (q : ℝ → ℝ) (u : SpringRodsSpace a b l ha hb) :
    SpringRodsSpace a b l ha hb :=
  (InnerProductSpace.toDual ℝ (SpringRodsSpace a b l ha hb)).symm
    (q (springLength ha hb u) •
      ((rightEndEvalCLM ha).comp
          (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)) -
        (leftEndEvalCLM hb).comp
          (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb))))

theorem springPenaltyOp_def (q : ℝ → ℝ) :
    springPenaltyOp ha hb q = fun u ↦
      (InnerProductSpace.toDual ℝ (SpringRodsSpace a b l ha hb)).symm
        (q (springLength ha hb u) •
          ((rightEndEvalCLM ha).comp
              (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)) -
            (leftEndEvalCLM hb).comp
              (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)))) := rfl

@[simp, grind =]
theorem springPenaltyOp_apply (q : ℝ → ℝ) (u : SpringRodsSpace a b l ha hb) :
    springPenaltyOp ha hb q u =
      (InnerProductSpace.toDual ℝ (SpringRodsSpace a b l ha hb)).symm
        (q (springLength ha hb u) •
          ((rightEndEvalCLM ha).comp
              (WithLp.fstL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)) -
            (leftEndEvalCLM hb).comp
              (WithLp.sndL 2 ℝ (LeftPinnedH1 a (-l) ha) (RightPinnedH1 l b hb)))) := rfl

/-- Endpoint inner product identity `\eqref{Gp}`:
`(Gu, v)_V = q(θ(u)) v₁(-l) - q(θ(u)) v₂(l)`. -/
theorem inner_springPenaltyOp_eq (q : ℝ → ℝ) (u v : SpringRodsSpace a b l ha hb) :
    ⟪springPenaltyOp ha hb q u, v⟫_ℝ =
      q (springLength ha hb u) * rightEndEval ha (WithLp.ofLp v).1 -
        q (springLength ha hb u) * leftEndEval hb (WithLp.ofLp v).2 := by
  rw [springPenaltyOp_apply, InnerProductSpace.toDual_symm_apply]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, rightEndEvalCLM_apply, leftEndEvalCLM_apply,
    smul_eq_mul]
  change q (springLength ha hb u) * (rightEndEval ha (WithLp.ofLp v).1 -
      leftEndEval hb (WithLp.ofLp v).2) = _
  ring

/-- Spring-length inner product identity `\eqref{Gpn}`:
`(Gu, v)_V = q(θ(u)) (2l - θ(v))`. -/
theorem inner_springPenaltyOp_eq_springLength (q : ℝ → ℝ) (u v : SpringRodsSpace a b l ha hb) :
    ⟪springPenaltyOp ha hb q u, v⟫_ℝ =
      q (springLength ha hb u) * (2 * l - springLength ha hb v) := by
  rw [inner_springPenaltyOp_eq ha hb q u v, springLength_def, springLength_def]; ring

/-- Difference pairing identity `(Gu, v - w)_V = q(θ(u)) (θ(w) - θ(v))`. -/
theorem inner_springPenaltyOp_sub_eq (q : ℝ → ℝ) (u v w : SpringRodsSpace a b l ha hb) :
    ⟪springPenaltyOp ha hb q u, v - w⟫_ℝ =
      q (springLength ha hb u) * (springLength ha hb w - springLength ha hb v) := by
  rw [inner_sub_right, inner_springPenaltyOp_eq_springLength ha hb q u v,
    inner_springPenaltyOp_eq_springLength ha hb q u w]; ring

/-- Monotonicity of `springPenaltyOp` (`\eqref{GG}`). -/
theorem monotone_springPenaltyOp {L_q : ℝ} {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (u v : SpringRodsSpace a b l ha hb) :
    0 ≤ ⟪springPenaltyOp ha hb q u - springPenaltyOp ha hb q v, u - v⟫_ℝ := by
  rw [inner_sub_left, inner_springPenaltyOp_sub_eq ha hb q u u v,
    inner_springPenaltyOp_sub_eq ha hb q v u v]
  have hanti := hq.2.2.1 (springLength ha hb u) (springLength ha hb v)
  have hid :
      q (springLength ha hb u) * (springLength ha hb v - springLength ha hb u) -
        q (springLength ha hb v) * (springLength ha hb v - springLength ha hb u) =
      -((q (springLength ha hb u) - q (springLength ha hb v)) *
        (springLength ha hb u - springLength ha hb v)) := by ring
  linarith

/-- Global Lipschitz continuity of `springPenaltyOp` (`\eqref{GG}`):
`‖Gu - Gv‖_V ≤ 2 L_q L ‖u - v‖_V`. -/
theorem lipschitz_springPenaltyOp {L_q : ℝ} {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (u v : SpringRodsSpace a b l ha hb) :
    ‖springPenaltyOp ha hb q u - springPenaltyOp ha hb q v‖ ≤
      2 * L_q * maxRodLength a b l * ‖u - v‖ := by
  have hL : 0 ≤ 2 * maxRodLength a b l := by linarith [maxRodLength_pos (b := b) ha]
  have hbound : ∀ w : SpringRodsSpace a b l ha hb,
      ⟪springPenaltyOp ha hb q u - springPenaltyOp ha hb q v, w⟫_ℝ ≤
        2 * L_q * maxRodLength a b l * ‖u - v‖ * ‖w‖ := by
    intro w
    rw [inner_sub_left, inner_springPenaltyOp_eq_springLength ha hb q u w,
      inner_springPenaltyOp_eq_springLength ha hb q v w,
      show 2 * l - springLength ha hb w = springLength ha hb 0 - springLength ha hb w by
        rw [springLength_zero]]
    have hw : |springLength ha hb 0 - springLength ha hb w| ≤
        Real.sqrt (2 * maxRodLength a b l) * ‖w‖ := by
      simpa using abs_springLength_sub_le ha hb 0 w
    calc q (springLength ha hb u) * (springLength ha hb 0 - springLength ha hb w) -
            q (springLength ha hb v) * (springLength ha hb 0 - springLength ha hb w)
        = (q (springLength ha hb u) - q (springLength ha hb v)) *
            (springLength ha hb 0 - springLength ha hb w) := by ring
      _ ≤ |(q (springLength ha hb u) - q (springLength ha hb v)) *
            (springLength ha hb 0 - springLength ha hb w)| := le_abs_self _
      _ = |q (springLength ha hb u) - q (springLength ha hb v)| *
            |springLength ha hb 0 - springLength ha hb w| := abs_mul _ _
      _ ≤ (L_q * |springLength ha hb u - springLength ha hb v|) *
            |springLength ha hb 0 - springLength ha hb w| :=
          mul_le_mul_of_nonneg_right (hq.2.1 _ _) (abs_nonneg _)
      _ ≤ (L_q * (Real.sqrt (2 * maxRodLength a b l) * ‖u - v‖)) *
            (Real.sqrt (2 * maxRodLength a b l) * ‖w‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (abs_springLength_sub_le ha hb u v) hq.1.le)
            hw (abs_nonneg _)
            (mul_nonneg hq.1.le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      _ = L_q * (Real.sqrt (2 * maxRodLength a b l) * Real.sqrt (2 * maxRodLength a b l)) *
            ‖u - v‖ * ‖w‖ := by ring
      _ = 2 * L_q * maxRodLength a b l * ‖u - v‖ * ‖w‖ := by
          rw [Real.mul_self_sqrt hL]; ring
  set d := springPenaltyOp ha hb q u - springPenaltyOp ha hb q v
  have hsq : ‖d‖ ^ 2 ≤ (2 * L_q * maxRodLength a b l * ‖u - v‖) * ‖d‖ := by
    rw [← real_inner_self_eq_norm_sq]; exact hbound d
  have hnonneg : 0 ≤ 2 * L_q * maxRodLength a b l * ‖u - v‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hq.1.le) (maxRodLength_pos (b := b) ha).le)
      (norm_nonneg _)
  exact Quasivariational.le_of_sq_le_mul_of_nonneg (norm_nonneg d) hnonneg hsq

private theorem springLength_convexComb
    (u v : SpringRodsSpace a b l ha hb) {r s : ℝ} (hrs : r + s = 1) :
    springLength ha hb (r • u + s • v) =
      r * springLength ha hb u + s * springLength ha hb v := by
  simp only [springLength_def, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, rightEndEval_add, rightEndEval_smul, leftEndEval_add,
    leftEndEval_smul]
  calc 2 * l - (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
        (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2)
      = (r + s) * (2 * l) -
          (r * rightEndEval ha (WithLp.ofLp u).1 + s * rightEndEval ha (WithLp.ofLp v).1) +
          (r * leftEndEval hb (WithLp.ofLp u).2 + s * leftEndEval hb (WithLp.ofLp v).2) := by
        rw [hrs, one_mul]
    _ = r * (2 * l - rightEndEval ha (WithLp.ofLp u).1 + leftEndEval hb (WithLp.ofLp u).2) +
        s * (2 * l - rightEndEval ha (WithLp.ofLp v).1 + leftEndEval hb (WithLp.ofLp v).2) := by
        ring

/-- Rigid-in-compression constraint set `K' = {v ∈ V : θ(v) ≥ 2l}` (`\eqref{Kp}`). -/
@[expose] def rigidCompressionSet : Set (SpringRodsSpace a b l ha hb) :=
  {v | 2 * l ≤ springLength ha hb v}

theorem rigidCompressionSet_def :
    rigidCompressionSet ha hb = {v | 2 * l ≤ springLength ha hb v} := rfl

@[simp, grind =]
theorem mem_rigidCompressionSet_iff (v : SpringRodsSpace a b l ha hb) :
    v ∈ rigidCompressionSet ha hb ↔ 2 * l ≤ springLength ha hb v := Iff.rfl

theorem zero_mem_rigidCompressionSet :
    (0 : SpringRodsSpace a b l ha hb) ∈ rigidCompressionSet ha hb := by
  rw [mem_rigidCompressionSet_iff, springLength_zero]

theorem rigidCompressionSet_nonempty : (rigidCompressionSet ha hb).Nonempty :=
  ⟨0, zero_mem_rigidCompressionSet ha hb⟩

theorem isClosed_rigidCompressionSet : IsClosed (rigidCompressionSet ha hb) :=
  isClosed_le continuous_const (continuous_springLength ha hb)

theorem convex_rigidCompressionSet : Convex ℝ (rigidCompressionSet ha hb) := by
  intro u hu v hv r s hr hs hrs
  rw [mem_rigidCompressionSet_iff] at hu hv ⊢
  rw [springLength_convexComb ha hb u v hrs]
  calc 2 * l = (r + s) * (2 * l) := by rw [hrs, one_mul]
    _ = r * (2 * l) + s * (2 * l) := by ring
    _ ≤ r * springLength ha hb u + s * springLength ha hb v :=
        add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hv hs)

theorem rigidCompressionSet_subset_admissibleSet (hl : 0 ≤ l) :
    rigidCompressionSet ha hb ⊆ admissibleSet ha hb := by
  intro v hv; rw [mem_rigidCompressionSet_iff] at hv; rw [mem_admissibleSet_iff]; linarith

/-- Rigid-in-extension constraint set `K'' = {v ∈ V : 0 ≤ θ(v) ≤ 2l}` (`\eqref{Kpp}`). -/
@[expose] def rigidExtensionSet : Set (SpringRodsSpace a b l ha hb) :=
  {v | 0 ≤ springLength ha hb v ∧ springLength ha hb v ≤ 2 * l}

theorem rigidExtensionSet_def :
    rigidExtensionSet ha hb =
      {v | 0 ≤ springLength ha hb v ∧ springLength ha hb v ≤ 2 * l} := rfl

@[simp, grind =]
theorem mem_rigidExtensionSet_iff (v : SpringRodsSpace a b l ha hb) :
    v ∈ rigidExtensionSet ha hb ↔
      0 ≤ springLength ha hb v ∧ springLength ha hb v ≤ 2 * l := Iff.rfl

theorem zero_mem_rigidExtensionSet (hl : 0 ≤ l) :
    (0 : SpringRodsSpace a b l ha hb) ∈ rigidExtensionSet ha hb := by
  rw [mem_rigidExtensionSet_iff, springLength_zero]; exact ⟨by linarith, le_rfl⟩

theorem rigidExtensionSet_nonempty (hl : 0 ≤ l) : (rigidExtensionSet ha hb).Nonempty :=
  ⟨0, zero_mem_rigidExtensionSet ha hb hl⟩

theorem isClosed_rigidExtensionSet : IsClosed (rigidExtensionSet ha hb) :=
  (isClosed_le continuous_const (continuous_springLength ha hb)).inter
    (isClosed_le (continuous_springLength ha hb) continuous_const)

theorem convex_rigidExtensionSet : Convex ℝ (rigidExtensionSet ha hb) := by
  intro u hu v hv r s hr hs hrs
  rw [mem_rigidExtensionSet_iff] at hu hv ⊢
  rw [springLength_convexComb ha hb u v hrs]
  refine ⟨add_nonneg (mul_nonneg hr hu.1) (mul_nonneg hs hv.1), ?_⟩
  calc r * springLength ha hb u + s * springLength ha hb v
      ≤ r * (2 * l) + s * (2 * l) :=
        add_le_add (mul_le_mul_of_nonneg_left hu.2 hr) (mul_le_mul_of_nonneg_left hv.2 hs)
    _ = (r + s) * (2 * l) := by ring
    _ = 2 * l := by rw [hrs, one_mul]

theorem rigidExtensionSet_subset_admissibleSet :
    rigidExtensionSet ha hb ⊆ admissibleSet ha hb :=
  fun _ hv ↦ hv.1

/-- Rigid-in-both-compression-and-extension constraint set `K''' = {v ∈ V : θ(v) = 2l}`
(`\eqref{Kppp}`). -/
@[expose] def rigidSpringSet : Set (SpringRodsSpace a b l ha hb) :=
  {v | springLength ha hb v = 2 * l}

theorem rigidSpringSet_def :
    rigidSpringSet ha hb = {v | springLength ha hb v = 2 * l} := rfl

@[simp, grind =]
theorem mem_rigidSpringSet_iff (v : SpringRodsSpace a b l ha hb) :
    v ∈ rigidSpringSet ha hb ↔ springLength ha hb v = 2 * l := Iff.rfl

theorem zero_mem_rigidSpringSet :
    (0 : SpringRodsSpace a b l ha hb) ∈ rigidSpringSet ha hb :=
  springLength_zero ha hb

theorem rigidSpringSet_nonempty : (rigidSpringSet ha hb).Nonempty :=
  ⟨0, zero_mem_rigidSpringSet ha hb⟩

theorem isClosed_rigidSpringSet : IsClosed (rigidSpringSet ha hb) :=
  isClosed_eq (continuous_springLength ha hb) continuous_const

theorem convex_rigidSpringSet : Convex ℝ (rigidSpringSet ha hb) := by
  intro u hu v hv r s _ _ hrs
  rw [mem_rigidSpringSet_iff] at hu hv ⊢
  rw [springLength_convexComb ha hb u v hrs, hu, hv]
  calc r * (2 * l) + s * (2 * l) = (r + s) * (2 * l) := by ring
    _ = 2 * l := by rw [hrs, one_mul]

theorem rigidSpringSet_subset_admissibleSet (hl : 0 ≤ l) :
    rigidSpringSet ha hb ⊆ admissibleSet ha hb := by
  intro v hv; rw [mem_rigidSpringSet_iff] at hv; rw [mem_admissibleSet_iff]; linarith [hl]

/-- Intersection identity `K' ∩ K'' = K'''` (for `0 ≤ l`). -/
theorem rigidCompressionSet_inter_rigidExtensionSet (hl : 0 ≤ l) :
    rigidCompressionSet ha hb ∩ rigidExtensionSet ha hb = rigidSpringSet ha hb := by
  ext v
  simp only [Set.mem_inter_iff, mem_rigidCompressionSet_iff, mem_rigidExtensionSet_iff,
    mem_rigidSpringSet_iff]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ le_antisymm h2 h1,
    fun h ↦ ⟨by linarith, by linarith [hl], by linarith⟩⟩

private lemma isPenaltyOperatorFor_of_zero_on
    {L_q : ℝ} {KStar : Set (SpringRodsSpace a b l ha hb)}
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (hzero_on : ∀ v ∈ KStar, q (springLength ha hb v) = 0)
    (h0_mem : (0 : SpringRodsSpace a b l ha hb) ∈ KStar)
    (himp : ∀ u ∈ admissibleSet ha hb,
      q (springLength ha hb u) = 0 ∨ springLength ha hb u = 2 * l → u ∈ KStar) :
    Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb) KStar
      (springPenaltyOp ha hb q) := by
  rw [Quasivariational.isPenaltyOperatorFor_iff]
  refine ⟨monotone_springPenaltyOp ha hb hq,
    ⟨2 * L_q * maxRodLength a b l,
      mul_pos (mul_pos zero_lt_two hq.1) (maxRodLength_pos (b := b) ha),
      lipschitz_springPenaltyOp ha hb hq⟩,
    fun u _ v hv ↦ ?_, fun u hu hzero ↦ ?_⟩
  · have hqv : q (springLength ha hb v) = 0 := hzero_on v hv
    rw [inner_springPenaltyOp_sub_eq,
      show q (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) =
        (q (springLength ha hb u) - q (springLength ha hb v)) *
          (springLength ha hb u - springLength ha hb v) by rw [hqv, sub_zero]]
    exact hq.2.2.1 (springLength ha hb u) (springLength ha hb v)
  · have h0 := hzero 0 h0_mem
    rw [inner_springPenaltyOp_sub_eq, springLength_zero, mul_eq_zero] at h0
    exact himp u hu (h0.imp_right fun h ↦ by linarith)

/-- Under `\eqref{qc}` and `\eqref{qqq}`(i), `springPenaltyOp` is a penalty operator for
`(K, K')` (`\eqref{za4n}`). -/
theorem isPenaltyOperatorFor_rigidCompressionSet
    {L_q : ℝ} {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (hq_zero : IsPenaltyZeroAbove l q) :
    Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb)
      (rigidCompressionSet ha hb) (springPenaltyOp ha hb q) :=
  isPenaltyOperatorFor_of_zero_on ha hb hq
    (fun v hv ↦ (hq_zero (springLength ha hb v)).mpr hv)
    (zero_mem_rigidCompressionSet ha hb)
    (fun u _ h ↦ h.elim ((hq_zero (springLength ha hb u)).mp) fun hlen ↦ by
      rw [mem_rigidCompressionSet_iff]; linarith)

/-- Under `\eqref{qc}` and `\eqref{qqq}`(ii), `springPenaltyOp` is a penalty operator for
`(K, K'')`. -/
theorem isPenaltyOperatorFor_rigidExtensionSet
    (hl : 0 ≤ l) {L_q : ℝ} {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (hq_zero : IsPenaltyZeroBelow l q) :
    Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb)
      (rigidExtensionSet ha hb) (springPenaltyOp ha hb q) :=
  isPenaltyOperatorFor_of_zero_on ha hb hq
    (fun v hv ↦ (hq_zero (springLength ha hb v)).mpr hv.2)
    (zero_mem_rigidExtensionSet ha hb hl)
    (fun u hu h ↦ ⟨hu, h.elim ((hq_zero (springLength ha hb u)).mp) fun hlen ↦ by linarith⟩)

/-- Under `\eqref{qc}` and `\eqref{qqq}`(iii), `springPenaltyOp` is a penalty operator for
`(K, K''')`. -/
theorem isPenaltyOperatorFor_rigidSpringSet
    {L_q : ℝ} {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (hq_zero : IsPenaltyZeroAtNatLen l q) :
    Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb)
      (rigidSpringSet ha hb) (springPenaltyOp ha hb q) :=
  isPenaltyOperatorFor_of_zero_on ha hb hq
    (fun v hv ↦ (hq_zero (springLength ha hb v)).mpr hv)
    (zero_mem_rigidSpringSet ha hb)
    (fun u _ h ↦ h.elim ((hq_zero (springLength ha hb u)).mp) fun hlen ↦ hlen)

/-- Double-projection penalty operator `2I_V - P_{K'} - P_K` on `(K, K')` (Example 3, Section 2). -/
@[expose] def doubleProjCompressionPenaltyOp (hl : 0 ≤ l)
    (u : SpringRodsSpace a b l ha hb) : SpringRodsSpace a b l ha hb :=
  Quasivariational.doubleProjPenalty
    (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl)
    (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb)
    (rigidCompressionSet ha hb) (rigidCompressionSet_nonempty ha hb)
    (isClosed_rigidCompressionSet ha hb) (convex_rigidCompressionSet ha hb) u

theorem doubleProjCompressionPenaltyOp_def (hl : 0 ≤ l) :
    doubleProjCompressionPenaltyOp ha hb hl =
      Quasivariational.doubleProjPenalty
        (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl)
        (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb)
        (rigidCompressionSet ha hb) (rigidCompressionSet_nonempty ha hb)
        (isClosed_rigidCompressionSet ha hb) (convex_rigidCompressionSet ha hb) := rfl

@[simp, grind =]
theorem doubleProjCompressionPenaltyOp_apply (hl : 0 ≤ l)
    (u : SpringRodsSpace a b l ha hb) :
    doubleProjCompressionPenaltyOp ha hb hl u =
      Quasivariational.doubleProjPenalty
        (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl)
        (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb)
        (rigidCompressionSet ha hb) (rigidCompressionSet_nonempty ha hb)
        (isClosed_rigidCompressionSet ha hb) (convex_rigidCompressionSet ha hb) u := rfl

/-- `doubleProjCompressionPenaltyOp` satisfies `Quasivariational.IsPenaltyOperatorFor K K'`. -/
theorem isPenaltyOperatorFor_doubleProjCompressionPenaltyOp (hl : 0 ≤ l) :
    Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb) (rigidCompressionSet ha hb)
      (doubleProjCompressionPenaltyOp ha hb hl) :=
  Quasivariational.isPenaltyOperatorFor_doubleProjPenalty
    (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl)
    (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb)
    (rigidCompressionSet ha hb) (rigidCompressionSet_nonempty ha hb)
    (isClosed_rigidCompressionSet ha hb) (convex_rigidCompressionSet ha hb)

end PenaltyOperator

/-! ### Penalized problem `𝒫_V^n`, limit problems `𝒫'_V`–`𝒫'''_V`, and Theorem 5 -/

section ConvergenceProblems

variable {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
  {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
  (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂)

/-- Penalized variational inequality Problem `𝒫_V^n` (`\eqref{1m}`–`\eqref{2m}`). -/
@[expose] def IsPenalizedSpringRodsSol (p q : ℝ → ℝ) (lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
    (Quasivariational.penalizedOp (elasticityOp ha hb hF₁ hF₂) (springPenaltyOp ha hb q) lam)
    (springFunctional ha hb p) (bodyForceElem ha hb hf₁ hf₂) u

theorem isPenalizedSpringRodsSol_def (p q : ℝ → ℝ) (lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q lam hf₁ hf₂ u =
      Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
        (Quasivariational.penalizedOp (elasticityOp ha hb hF₁ hF₂) (springPenaltyOp ha hb q) lam)
        (springFunctional ha hb p) (bodyForceElem ha hb hf₁ hf₂) u := rfl

@[simp, grind =]
theorem isPenalizedSpringRodsSol_iff (p q : ℝ → ℝ) (lam : ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q lam hf₁ hf₂ u ↔
      Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
        (Quasivariational.penalizedOp (elasticityOp ha hb hF₁ hF₂) (springPenaltyOp ha hb q) lam)
        (springFunctional ha hb p) (bodyForceElem ha hb hf₁ hf₂) u := Iff.rfl

/-- Unique solvability of Problem `𝒫_V^n` (`\eqref{1m}`–`\eqref{2m}`) for every `lam > 0`. -/
theorem existsUnique_isPenalizedSpringRodsSol
    {L_p L_q lam : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂) (hlam : 0 < lam)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q lam hf₁ hf₂ u := by
  simpa only [isPenalizedSpringRodsSol_iff] using
    Quasivariational.existsUnique_isQuasivariationalSol_penalized
      (admissibleSet ha hb) (admissibleSet_nonempty ha hb hl.le)
      (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb)
      (lt_min hF₁.1 hF₂.1) (stronglyMonotone_elasticityOp ha hb hF₁ hF₂)
      (add_pos hF₁.2.1 hF₂.2.1) (lipschitz_elasticityOp ha hb hF₁ hF₂)
      (monotone_springPenaltyOp ha hb hq)
      (mul_pos (mul_pos zero_lt_two hq.1) (maxRodLength_pos (b := b) ha))
      (lipschitz_springPenaltyOp ha hb hq)
      (convexOn_springFunctional ha hb p) (lowerSemicontinuous_springFunctional ha hb p)
      (mul_nonneg (mul_nonneg zero_le_two hp.1.le) (maxRodLength_pos (b := b) ha).le)
      (springFunctional_four_point_le ha hb hp) hsm hlam (bodyForceElem ha hb hf₁ hf₂)

private lemma existsUnique_springRodsQVIOn
    {L_p : ℝ} (S : Set (SpringRodsSpace a b l ha hb))
    (hne : S.Nonempty) (hcl : IsClosed S) (hconv : Convex ℝ S)
    {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      Quasivariational.IsQuasivariationalSol S
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u :=
  Quasivariational.existsUnique_isQuasivariationalSol S hne hcl hconv
    (lt_min hF₁.1 hF₂.1) (stronglyMonotone_elasticityOp ha hb hF₁ hF₂)
    (add_pos hF₁.2.1 hF₂.2.1) (lipschitz_elasticityOp ha hb hF₁ hF₂)
    (convexOn_springFunctional ha hb p) (lowerSemicontinuous_springFunctional ha hb p)
    (mul_nonneg (mul_nonneg zero_le_two hp.1.le) (maxRodLength_pos (b := b) ha).le)
    (springFunctional_four_point_le ha hb hp) hsm (bodyForceElem ha hb hf₁ hf₂)

/-- Limit variational inequality Problem `𝒫'_V` (`\eqref{vp}`) over `K'`. -/
@[expose] def IsRigidCompressionVariationalSol (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  Quasivariational.IsQuasivariationalSol (rigidCompressionSet ha hb)
    (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
    (bodyForceElem ha hb hf₁ hf₂) u

theorem isRigidCompressionVariationalSol_def (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u =
      Quasivariational.IsQuasivariationalSol (rigidCompressionSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := rfl

@[simp, grind =]
theorem isRigidCompressionVariationalSol_iff (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ↔
      Quasivariational.IsQuasivariationalSol (rigidCompressionSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := Iff.rfl

/-- Unique solvability of Problem `𝒫'_V` (`\eqref{vp}`). -/
theorem existsUnique_isRigidCompressionVariationalSol
    {L_p : ℝ} {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u :=
  existsUnique_springRodsQVIOn ha hb hF₁ hF₂ (rigidCompressionSet ha hb)
    (rigidCompressionSet_nonempty ha hb) (isClosed_rigidCompressionSet ha hb)
    (convex_rigidCompressionSet ha hb) hp hsm hf₁ hf₂

/-- Limit variational inequality Problem `𝒫''_V` (`\eqref{vpp}`) over `K''`. -/
@[expose] def IsRigidExtensionVariationalSol (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  Quasivariational.IsQuasivariationalSol (rigidExtensionSet ha hb)
    (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
    (bodyForceElem ha hb hf₁ hf₂) u

theorem isRigidExtensionVariationalSol_def (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u =
      Quasivariational.IsQuasivariationalSol (rigidExtensionSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := rfl

@[simp, grind =]
theorem isRigidExtensionVariationalSol_iff (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ↔
      Quasivariational.IsQuasivariationalSol (rigidExtensionSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := Iff.rfl

/-- Unique solvability of Problem `𝒫''_V` (`\eqref{vpp}`). -/
theorem existsUnique_isRigidExtensionVariationalSol
    {L_p : ℝ} (hl : 0 ≤ l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u :=
  existsUnique_springRodsQVIOn ha hb hF₁ hF₂ (rigidExtensionSet ha hb)
    (rigidExtensionSet_nonempty ha hb hl) (isClosed_rigidExtensionSet ha hb)
    (convex_rigidExtensionSet ha hb) hp hsm hf₁ hf₂

/-- Limit variational inequality Problem `𝒫'''_V` (`\eqref{vppp}`) over `K'''`. -/
@[expose] def IsRigidSpringVariationalSol (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) : Prop :=
  Quasivariational.IsQuasivariationalSol (rigidSpringSet ha hb)
    (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
    (bodyForceElem ha hb hf₁ hf₂) u

theorem isRigidSpringVariationalSol_def (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u =
      Quasivariational.IsQuasivariationalSol (rigidSpringSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := rfl

@[simp, grind =]
theorem isRigidSpringVariationalSol_iff (p : ℝ → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (u : SpringRodsSpace a b l ha hb) :
    IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u ↔
      Quasivariational.IsQuasivariationalSol (rigidSpringSet ha hb)
        (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
        (bodyForceElem ha hb hf₁ hf₂) u := Iff.rfl

/-- Unique solvability of Problem `𝒫'''_V` (`\eqref{vppp}`). -/
theorem existsUnique_isRigidSpringVariationalSol
    {L_p : ℝ} {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b))) :
    ∃! u : SpringRodsSpace a b l ha hb,
      IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u :=
  existsUnique_springRodsQVIOn ha hb hF₁ hF₂ (rigidSpringSet ha hb)
    (rigidSpringSet_nonempty ha hb) (isClosed_rigidSpringSet ha hb)
    (convex_rigidSpringSet ha hb) hp hsm hf₁ hf₂

private lemma tendsto_springRodsQVIOn
    {L_p : ℝ} {KStar : Set (SpringRodsSpace a b l ha hb)} (hsub : KStar ⊆ admissibleSet ha hb)
    {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {G : SpringRodsSpace a b l ha hb → SpringRodsSpace a b l ha hb}
    (hG : Quasivariational.IsPenaltyOperatorFor (admissibleSet ha hb) KStar G)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {uSeq : ℕ → SpringRodsSpace a b l ha hb}
    (huSeq : ∀ n : ℕ, Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
      (Quasivariational.penalizedOp (elasticityOp ha hb hF₁ hF₂) G (lam n))
      (springFunctional ha hb p) (bodyForceElem ha hb hf₁ hf₂) (uSeq n))
    {uStar : SpringRodsSpace a b l ha hb}
    (huStar : Quasivariational.IsQuasivariationalSol KStar
      (elasticityOp ha hb hF₁ hF₂) (springFunctional ha hb p)
      (bodyForceElem ha hb hf₁ hf₂) uStar) :
    Tendsto uSeq atTop (𝓝 uStar) :=
  Quasivariational.tendsto_isQuasivariationalSol_penalized
    (isClosed_admissibleSet ha hb) (convex_admissibleSet ha hb) hsub
    (stronglyMonotone_elasticityOp ha hb hF₁ hF₂) (lipschitz_elasticityOp ha hb hF₁ hF₂)
    (convexOn_springFunctional ha hb p) (lowerSemicontinuous_springFunctional ha hb p)
    (springFunctional_four_point_le ha hb hp) hsm hG
    hlam_pos hlam_zero tendsto_const_nhds huStar huSeq

/-- **Theorem 5 (`\label{t2}`, Part a)**: strong convergence `u_n → u'` in `V` when `q` satisfies
`\eqref{qc}` and `\eqref{qqq}`(i). -/
theorem tendsto_isPenalizedSpringRodsSol_rigidCompression
    {L_p L_q : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroAbove l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {uSeq : ℕ → SpringRodsSpace a b l ha hb}
    (huSeq : ∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n))
    {u' : SpringRodsSpace a b l ha hb}
    (hu' : IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u') :
    Tendsto uSeq atTop (𝓝 u') :=
  tendsto_springRodsQVIOn ha hb hF₁ hF₂ (rigidCompressionSet_subset_admissibleSet ha hb hl.le)
    hp (isPenaltyOperatorFor_rigidCompressionSet ha hb hq hq_zero) hsm
    hf₁ hf₂ hlam_pos hlam_zero huSeq hu'

/-- Bundled existence, uniqueness, and strong convergence for Theorem 5 (`\label{t2}`, Part a). -/
theorem existsUnique_and_tendsto_rigidCompression
    {L_p L_q : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroAbove l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0)) :
    (∃! u' : SpringRodsSpace a b l ha hb,
        IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u') ∧
      (∀ n : ℕ, ∃! u : SpringRodsSpace a b l ha hb,
        IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ u) ∧
      (∀ (u' : SpringRodsSpace a b l ha hb) (uSeq : ℕ → SpringRodsSpace a b l ha hb),
        IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u' →
        (∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n)) →
        Tendsto uSeq atTop (𝓝 u')) :=
  ⟨existsUnique_isRigidCompressionVariationalSol ha hb hF₁ hF₂ hp hsm hf₁ hf₂,
    fun n ↦ existsUnique_isPenalizedSpringRodsSol ha hb hF₁ hF₂ hl hp hq hsm (hlam_pos n) hf₁ hf₂,
    fun _ _ hu' huSeq ↦
      tendsto_isPenalizedSpringRodsSol_rigidCompression ha hb hF₁ hF₂ hl hp hq hq_zero hsm
        hf₁ hf₂ hlam_pos hlam_zero huSeq hu'⟩

/-- **Theorem 5 (`\label{t2}`, Part b)**: strong convergence `u_n → u''` in `V` when `q` satisfies
`\eqref{qc}` and `\eqref{qqq}`(ii). -/
theorem tendsto_isPenalizedSpringRodsSol_rigidExtension
    {L_p L_q : ℝ} (hl : 0 ≤ l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroBelow l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {uSeq : ℕ → SpringRodsSpace a b l ha hb}
    (huSeq : ∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n))
    {u'' : SpringRodsSpace a b l ha hb}
    (hu'' : IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u'') :
    Tendsto uSeq atTop (𝓝 u'') :=
  tendsto_springRodsQVIOn ha hb hF₁ hF₂ (rigidExtensionSet_subset_admissibleSet ha hb)
    hp (isPenaltyOperatorFor_rigidExtensionSet ha hb hl hq hq_zero) hsm
    hf₁ hf₂ hlam_pos hlam_zero huSeq hu''

/-- Bundled existence, uniqueness, and strong convergence for Theorem 5 (`\label{t2}`, Part b). -/
theorem existsUnique_and_tendsto_rigidExtension
    {L_p L_q : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroBelow l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0)) :
    (∃! u'' : SpringRodsSpace a b l ha hb,
        IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u'') ∧
      (∀ n : ℕ, ∃! u : SpringRodsSpace a b l ha hb,
        IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ u) ∧
      (∀ (u'' : SpringRodsSpace a b l ha hb) (uSeq : ℕ → SpringRodsSpace a b l ha hb),
        IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u'' →
        (∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n)) →
        Tendsto uSeq atTop (𝓝 u'')) :=
  ⟨existsUnique_isRigidExtensionVariationalSol ha hb hF₁ hF₂ hl.le hp hsm hf₁ hf₂,
    fun n ↦ existsUnique_isPenalizedSpringRodsSol ha hb hF₁ hF₂ hl hp hq hsm (hlam_pos n) hf₁ hf₂,
    fun _ _ hu'' huSeq ↦
      tendsto_isPenalizedSpringRodsSol_rigidExtension ha hb hF₁ hF₂ hl.le hp hq hq_zero hsm
        hf₁ hf₂ hlam_pos hlam_zero huSeq hu''⟩

/-- **Theorem 5 (`\label{t2}`, Part c)**: strong convergence `u_n → u'''` in `V` when `q` satisfies
`\eqref{qc}` and `\eqref{qqq}`(iii). -/
theorem tendsto_isPenalizedSpringRodsSol_rigidSpring
    {L_p L_q : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroAtNatLen l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {uSeq : ℕ → SpringRodsSpace a b l ha hb}
    (huSeq : ∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n))
    {u''' : SpringRodsSpace a b l ha hb}
    (hu''' : IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u''') :
    Tendsto uSeq atTop (𝓝 u''') :=
  tendsto_springRodsQVIOn ha hb hF₁ hF₂ (rigidSpringSet_subset_admissibleSet ha hb hl.le)
    hp (isPenaltyOperatorFor_rigidSpringSet ha hb hq hq_zero) hsm
    hf₁ hf₂ hlam_pos hlam_zero huSeq hu'''

/-- Bundled existence, uniqueness, and strong convergence for Theorem 5 (`\label{t2}`, Part c). -/
theorem existsUnique_and_tendsto_rigidSpring
    {L_p L_q : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    {q : ℝ → ℝ} (hq : IsSpringPenaltyFunction l L_q q) (hq_zero : IsPenaltyZeroAtNatLen l q)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0)) :
    (∃! u''' : SpringRodsSpace a b l ha hb,
        IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u''') ∧
      (∀ n : ℕ, ∃! u : SpringRodsSpace a b l ha hb,
        IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ u) ∧
      (∀ (u''' : SpringRodsSpace a b l ha hb) (uSeq : ℕ → SpringRodsSpace a b l ha hb),
        IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u''' →
        (∀ n : ℕ, IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q (lam n) hf₁ hf₂ (uSeq n)) →
        Tendsto uSeq atTop (𝓝 u''')) :=
  ⟨existsUnique_isRigidSpringVariationalSol ha hb hF₁ hF₂ hp hsm hf₁ hf₂,
    fun n ↦ existsUnique_isPenalizedSpringRodsSol ha hb hF₁ hF₂ hl hp hq hsm (hlam_pos n) hf₁ hf₂,
    fun _ _ hu''' huSeq ↦
      tendsto_isPenalizedSpringRodsSol_rigidSpring ha hb hF₁ hF₂ hl hp hq hq_zero hsm
        hf₁ hf₂ hlam_pos hlam_zero huSeq hu'''⟩

/-- Convergence of the double-projection penalty approximation on `(K, K')` to `𝒫'_V`. -/
theorem tendsto_doubleProjCompressionPenaltySol
    {L_p : ℝ} (hl : 0 < l) {p : ℝ → ℝ} (hp : IsSpringLaw l L_p p)
    (hsm : 2 * L_p * maxRodLength a b l < min m₁ m₂)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n) (hlam_zero : Tendsto lam atTop (𝓝 0))
    {uSeq : ℕ → SpringRodsSpace a b l ha hb}
    (huSeq : ∀ n : ℕ, Quasivariational.IsQuasivariationalSol (admissibleSet ha hb)
      (Quasivariational.penalizedOp (elasticityOp ha hb hF₁ hF₂)
        (doubleProjCompressionPenaltyOp ha hb hl.le) (lam n))
      (springFunctional ha hb p) (bodyForceElem ha hb hf₁ hf₂) (uSeq n))
    {u' : SpringRodsSpace a b l ha hb}
    (hu' : IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂ u') :
    Tendsto uSeq atTop (𝓝 u') :=
  tendsto_springRodsQVIOn ha hb hF₁ hF₂ (rigidCompressionSet_subset_admissibleSet ha hb hl.le)
    hp (isPenaltyOperatorFor_doubleProjCompressionPenaltyOp ha hb hl.le) hsm
    hf₁ hf₂ hlam_pos hlam_zero huSeq hu'

end ConvergenceProblems

/-! ### Mechanical boundary conditions `\eqref{2.4a}`–`\eqref{2.4d}` & Section 2 counterexample -/

/-- Penalized strong contact problem (`\eqref{2.1}`–`\eqref{2.3n}` with `\eqref{2.4a}`). -/
@[expose] def IsPenalizedStrongContactSol (a b l lam : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p q f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) : Prop :=
  IsStrongContactSol a b l F₁ F₂ (fun r ↦ p r + (1 / lam) * q r) f₁ f₂ u₁ u₂ σ₁ σ₂

theorem isPenalizedStrongContactSol_def (a b l lam : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p q f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsPenalizedStrongContactSol a b l lam F₁ F₂ p q f₁ f₂ u₁ u₂ σ₁ σ₂ =
      IsStrongContactSol a b l F₁ F₂ (fun r ↦ p r + (1 / lam) * q r) f₁ f₂ u₁ u₂ σ₁ σ₂ := rfl

@[simp, grind =]
theorem isPenalizedStrongContactSol_iff (a b l lam : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p q f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsPenalizedStrongContactSol a b l lam F₁ F₂ p q f₁ f₂ u₁ u₂ σ₁ σ₂ ↔
      IsStrongContactSol a b l F₁ F₂ (fun r ↦ p r + (1 / lam) * q r) f₁ f₂ u₁ u₂ σ₁ σ₂ :=
  Iff.rfl

/-- Variational derivation of Problem `𝒫_V^n` from `\eqref{2.4a}`. -/
theorem isPenalizedSpringRodsSol_of_isPenalizedStrongContactSol
    {a b l m₁ M₁ m₂ M₂ lam : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p q : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hsol : IsPenalizedStrongContactSol a b l lam F₁ F₂ p q f₁ f₂ u₁ u₂ σ₁ σ₂) :
    IsPenalizedSpringRodsSol ha hb hF₁ hF₂ p q lam hf₁ hf₂
      (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
        (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)) := by
  have hvar := isSpringRodsVariationalSol_of_isStrongContactSol ha hb hF₁ hF₂
    (fun r ↦ p r + (1 / lam) * q r) hf₁ hf₂ hu₁ hu₂ hσ₁ hσ₂ hsol
  set u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
    (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)
  refine ⟨hvar.1, fun v hv ↦ ?_⟩
  have hvi := hvar.2 v hv
  rw [Quasivariational.penalizedOp_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, inner_springPenaltyOp_sub_eq, add_sub_assoc,
    springFunctional_sub_self ha hb p u v]
  rw [add_sub_assoc, springFunctional_sub_self ha hb (fun r ↦ p r + (1 / lam) * q r) u v] at hvi
  linarith

/-- Strong contact problem with rigid-in-compression spring (`\eqref{2.4b}`). -/
@[expose] def IsRigidCompressionStrongContactSol (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
  (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
  (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
  (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
  u₁ a = 0 ∧ u₂ b = 0 ∧
  2 * l ≤ 2 * l + u₂ l - u₁ (-l) ∧
  (2 * l < 2 * l + u₂ l - u₁ (-l) →
    σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
  (2 * l + u₂ l - u₁ (-l) = 2 * l →
    σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p (2 * l + u₂ l - u₁ (-l)))

theorem isRigidCompressionStrongContactSol_def (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidCompressionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ =
      ((∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      2 * l ≤ 2 * l + u₂ l - u₁ (-l) ∧
      (2 * l < 2 * l + u₂ l - u₁ (-l) →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (2 * l + u₂ l - u₁ (-l) = 2 * l →
        σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p (2 * l + u₂ l - u₁ (-l)))) := rfl

@[simp, grind =]
theorem isRigidCompressionStrongContactSol_iff (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidCompressionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ ↔
      (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      2 * l ≤ 2 * l + u₂ l - u₁ (-l) ∧
      (2 * l < 2 * l + u₂ l - u₁ (-l) →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (2 * l + u₂ l - u₁ (-l) = 2 * l →
        σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p (2 * l + u₂ l - u₁ (-l))) := Iff.rfl

private theorem rod_ibp_variational_step
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hc₁ : ∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x))
    (hc₂ : ∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x))
    (heq₁ : ∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0)
    (heq₂ : ∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0)
    (ha0 : u₁ a = 0) (hb0 : u₂ b = 0)
    (v : SpringRodsSpace a b l ha hb) :
    let u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
      (RightPinnedH1.ofContDiffOn hb hu₂ hb0)
    ⟪elasticityOp ha hb hF₁ hF₂ u, v - u⟫_ℝ +
        springFunctional ha hb p u v - springFunctional ha hb p u u -
        ⟪bodyForceElem ha hb hf₁ hf₂, v - u⟫_ℝ =
      σ₁ (-l) * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1) -
        σ₂ l * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) +
        p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) := by
  intro u
  set U₁ := LeftPinnedH1.ofContDiffOn ha hu₁ ha0
  set U₂ := RightPinnedH1.ofContDiffOn hb hu₂ hb0
  have hibp₁ := left_rod_ibp_eq ha hσ₁ heq₁ U₁ (WithLp.ofLp v).1
  have hibp₂ := right_rod_ibp_eq hb hσ₂ heq₂ U₂ (WithLp.ofLp v).2
  have hconst₁ : (∫ x in Ioo a (-l),
      F₁ x (TauCeti.W1p.gradient U₁.toW1p x) *
        TauCeti.W1p.gradient ((WithLp.ofLp v).1 - U₁).toW1p x) =
      ∫ x in Ioo a (-l),
        σ₁ x * TauCeti.W1p.gradient ((WithLp.ofLp v).1 - U₁).toW1p x := by
    refine integral_congr_ae ?_
    filter_upwards [LeftPinnedH1.gradient_ofContDiffOn_ae ha hu₁ ha0,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ← hc₁ x hmem]
  have hconst₂ : (∫ x in Ioo l b,
      F₂ x (TauCeti.W1p.gradient U₂.toW1p x) *
        TauCeti.W1p.gradient ((WithLp.ofLp v).2 - U₂).toW1p x) =
      ∫ x in Ioo l b,
        σ₂ x * TauCeti.W1p.gradient ((WithLp.ofLp v).2 - U₂).toW1p x := by
    refine integral_congr_ae ?_
    filter_upwards [RightPinnedH1.gradient_ofContDiffOn_ae hb hu₂ hb0,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ← hc₂ x hmem]
  have hA := inner_elasticityOp_eq ha hb hF₁ hF₂ u (v - u)
  have hf := inner_bodyForceElem_eq ha hb hf₁ hf₂ (v - u)
  have hj := springFunctional_sub_self ha hb p u v
  have hvmu₁ : (WithLp.ofLp (v - u)).1 = (WithLp.ofLp v).1 - U₁ := rfl
  have hvmu₂ : (WithLp.ofLp (v - u)).2 = (WithLp.ofLp v).2 - U₂ := rfl
  have hu₁_eq : (WithLp.ofLp u).1 = U₁ := rfl
  have hu₂_eq : (WithLp.ofLp u).2 = U₂ := rfl
  rw [hu₁_eq, hu₂_eq, hvmu₁, hvmu₂, hconst₁, hconst₂, hibp₁, hibp₂] at hA
  rw [hvmu₁, hvmu₂] at hf
  rw [hu₁_eq, hu₂_eq]
  linarith

/-- Variational derivation of Problem `𝒫'_V` (`\eqref{vp}`) from `\eqref{2.4b}`. -/
theorem isRigidCompressionVariationalSol_of_isRigidCompressionStrongContactSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hsol : IsRigidCompressionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂) :
    IsRigidCompressionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂
      (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
        (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)) := by
  rcases hsol with ⟨hc₁, hc₂, heq₁, heq₂, ha0, hb0, hge, hgt_case, heq_case⟩
  set u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
    (RightPinnedH1.ofContDiffOn hb hu₂ hb0)
  have hθu : springLength ha hb u = 2 * l + u₂ l - u₁ (-l) := by
    simp only [u, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
      RightPinnedH1.leftEndEval_ofContDiffOn]; ring
  refine ⟨by rw [mem_rigidCompressionSet_iff, hθu]; exact hge, fun v hv ↦ ?_⟩
  rw [mem_rigidCompressionSet_iff] at hv
  have hσ_eq : σ₁ (-l) = σ₂ l := by
    rcases (hθu ▸ hge : 2 * l ≤ springLength ha hb u).lt_or_eq with hlt | heq
    · have hgt' : 2 * l < 2 * l + u₂ l - u₁ (-l) := by linarith
      exact (hgt_case hgt').1.trans (hgt_case hgt').2.symm
    · exact (heq_case (by linarith)).1
  have hσ_le : σ₁ (-l) ≤ -p (springLength ha hb u) := by
    rcases (hθu ▸ hge : 2 * l ≤ springLength ha hb u).lt_or_eq with hlt | heq
    · have hgt' : 2 * l < 2 * l + u₂ l - u₁ (-l) := by linarith
      rw [hθu, (hgt_case hgt').1]
    · rw [hθu]; exact (heq_case (by linarith)).2
  have hσ_open : 2 * l < springLength ha hb u → σ₁ (-l) = -p (springLength ha hb u) := by
    intro hlt; have hgt' : 2 * l < 2 * l + u₂ l - u₁ (-l) := by linarith
    rw [hθu, (hgt_case hgt').1]
  have hbnd := contact_boundary_ineq ha hb p u v (by linarith) hv hσ_eq hσ_le hσ_open
  have hstep := rod_ibp_variational_step ha hb hF₁ hF₂ p hf₁ hf₂ hu₁ hu₂ hσ₁ hσ₂
    hc₁ hc₂ heq₁ heq₂ ha0 hb0 v
  dsimp only at hstep; linarith

/-- Strong contact problem with rigid-in-extension spring (`\eqref{2.4c}` with the Signorini
tensile reaction `σ₁(-l) = σ₂(l) ≥ -p(θ(u))` at `θ(u) = 2l`). -/
@[expose] def IsRigidExtensionStrongContactSol (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
  (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
  (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
  (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
  u₁ a = 0 ∧ u₂ b = 0 ∧
  0 ≤ 2 * l + u₂ l - u₁ (-l) ∧ 2 * l + u₂ l - u₁ (-l) ≤ 2 * l ∧
  (2 * l + u₂ l - u₁ (-l) < 2 * l →
    σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
  (2 * l + u₂ l - u₁ (-l) = 2 * l →
    σ₁ (-l) = σ₂ l ∧ -p (2 * l + u₂ l - u₁ (-l)) ≤ σ₁ (-l))

theorem isRigidExtensionStrongContactSol_def (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidExtensionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ =
      ((∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      0 ≤ 2 * l + u₂ l - u₁ (-l) ∧ 2 * l + u₂ l - u₁ (-l) ≤ 2 * l ∧
      (2 * l + u₂ l - u₁ (-l) < 2 * l →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (2 * l + u₂ l - u₁ (-l) = 2 * l →
        σ₁ (-l) = σ₂ l ∧ -p (2 * l + u₂ l - u₁ (-l)) ≤ σ₁ (-l))) := rfl

@[simp, grind =]
theorem isRigidExtensionStrongContactSol_iff (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (p f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidExtensionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂ ↔
      (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      0 ≤ 2 * l + u₂ l - u₁ (-l) ∧ 2 * l + u₂ l - u₁ (-l) ≤ 2 * l ∧
      (2 * l + u₂ l - u₁ (-l) < 2 * l →
        σ₁ (-l) = -p (2 * l + u₂ l - u₁ (-l)) ∧ σ₂ l = -p (2 * l + u₂ l - u₁ (-l))) ∧
      (2 * l + u₂ l - u₁ (-l) = 2 * l →
        σ₁ (-l) = σ₂ l ∧ -p (2 * l + u₂ l - u₁ (-l)) ≤ σ₁ (-l)) := Iff.rfl

/-- Variational derivation of Problem `𝒫''_V` (`\eqref{vpp}`) from `\eqref{2.4c}`. -/
theorem isRigidExtensionVariationalSol_of_isRigidExtensionStrongContactSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hsol : IsRigidExtensionStrongContactSol a b l F₁ F₂ p f₁ f₂ u₁ u₂ σ₁ σ₂) :
    IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂
      (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
        (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)) := by
  rcases hsol with ⟨hc₁, hc₂, heq₁, heq₂, ha0, hb0, hge0, hle2l, hlt_case, heq_case⟩
  set u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
    (RightPinnedH1.ofContDiffOn hb hu₂ hb0)
  have hθu : springLength ha hb u = 2 * l + u₂ l - u₁ (-l) := by
    simp only [u, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
      RightPinnedH1.leftEndEval_ofContDiffOn]; ring
  refine ⟨by rw [mem_rigidExtensionSet_iff, hθu]; exact ⟨hge0, hle2l⟩, fun v hv ↦ ?_⟩
  rw [mem_rigidExtensionSet_iff] at hv
  have hσ_eq : σ₁ (-l) = σ₂ l := by
    rcases hle2l.lt_or_eq with hlt | heq
    · exact (hlt_case hlt).1.trans (hlt_case hlt).2.symm
    · exact (heq_case heq).1
  have hdiff : rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1 -
      (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) =
      springLength ha hb u - springLength ha hb v := by
    simp only [springLength_def]; ring
  have hwork : σ₁ (-l) * (rightEndEval ha (WithLp.ofLp v).1 - rightEndEval ha (WithLp.ofLp u).1) -
      σ₂ l * (leftEndEval hb (WithLp.ofLp v).2 - leftEndEval hb (WithLp.ofLp u).2) +
      p (springLength ha hb u) * (springLength ha hb u - springLength ha hb v) =
      (σ₁ (-l) + p (springLength ha hb u)) *
        (springLength ha hb u - springLength ha hb v) := by
    rw [← hσ_eq, ← mul_sub, hdiff]; ring
  have hbnd_nonneg : 0 ≤ (σ₁ (-l) + p (springLength ha hb u)) *
      (springLength ha hb u - springLength ha hb v) := by
    rcases hle2l.lt_or_eq with hlt | heq
    · rw [hθu, (hlt_case hlt).1]; simp
    · have hge_p : -p (springLength ha hb u) ≤ σ₁ (-l) := by rw [hθu]; exact (heq_case heq).2
      have hθ_ge : springLength ha hb v ≤ springLength ha hb u := by linarith [hv.2]
      exact mul_nonneg (by linarith) (by linarith)
  have hstep := rod_ibp_variational_step ha hb hF₁ hF₂ p hf₁ hf₂ hu₁ hu₂ hσ₁ hσ₂
    hc₁ hc₂ heq₁ heq₂ ha0 hb0 v
  dsimp only at hstep; linarith

/-- Counterexample showing that the printed inequality `σ₁(-l) = σ₂(l) ≤ -p(θ(u))` at
`θ(u) = 2l` in `\eqref{2.4c}` fails to imply `IsRigidExtensionVariationalSol`. -/
theorem not_isRigidExtensionVariationalSol_of_le_at_natLen :
    ∃ (a b l m₁ M₁ m₂ M₂ L_p : ℝ) (ha : a < -l) (hb : l < b)
      (F₁ F₂ : ℝ → ℝ → ℝ) (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
      (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ) (_hp : IsSpringLaw l L_p p)
      (f₁ f₂ : ℝ → ℝ) (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
      (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
      (u₁ u₂ σ₁ σ₂ : ℝ → ℝ)
      (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
      (_hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (_hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
      (ha0 : u₁ a = 0) (hb0 : u₂ b = 0),
      (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      2 * l + u₂ l - u₁ (-l) = 2 * l ∧
      σ₁ (-l) = σ₂ l ∧ σ₁ (-l) ≤ -p (2 * l + u₂ l - u₁ (-l)) ∧
      ¬ IsRigidExtensionVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂
        (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
          (RightPinnedH1.ofContDiffOn hb hu₂ hb0)) := by
  have ha : (-2 : ℝ) < -(1 : ℝ) := by norm_num
  have hb : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hF₁ := isElasticityLawOn_linearElasticityLaw (a := -2) (c := -(1 : ℝ)) zero_lt_one
  have hF₂ := isElasticityLawOn_linearElasticityLaw (a := (1 : ℝ)) (c := 2) zero_lt_one
  have hp := isSpringLaw_piecewiseLinearSpring (l := 1) zero_lt_one zero_lt_one
  let f₁ : ℝ → ℝ := fun _ ↦ 1
  let f₂ : ℝ → ℝ := fun _ ↦ -1
  let u₁ : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * (x + 2) * (x + 1)
  let u₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x - 2) * (x - 1)
  let σ₁ : ℝ → ℝ := fun x ↦ -x - 3 / 2
  let σ₂ : ℝ → ℝ := fun x ↦ x - 3 / 2
  have hu₁ : ContDiffOn ℝ 1 u₁ (Icc (-2) (-1)) :=
    ((contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)).mul
      (contDiffOn_id.add contDiffOn_const))
  have hu₂ : ContDiffOn ℝ 1 u₂ (Icc 1 2) :=
    ((contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).mul
      (contDiffOn_id.sub contDiffOn_const))
  have hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc (-2) (-1)) := contDiffOn_id.neg.sub contDiffOn_const
  have hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc 1 2) := contDiffOn_id.sub contDiffOn_const
  have hf₁ : MemLp f₁ 2 (volume.restrict (Ioo (-2) (-1))) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (-2 : ℝ) (-1))) := ⟨by simp⟩
    exact memLp_const 1
  have hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 1 2)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (1 : ℝ) 2)) := ⟨by simp⟩
    exact memLp_const (-1)
  have hdu₁ (x : ℝ) : deriv u₁ x = σ₁ x :=
    (((hasDerivAt_id x).add_const (2 : ℝ) |>.const_mul (-(1 / 2 : ℝ))).mul
      ((hasDerivAt_id x).add_const (1 : ℝ))).congr_deriv (by dsimp [σ₁]; ring) |>.deriv
  have hdu₂ (x : ℝ) : deriv u₂ x = σ₂ x :=
    (((hasDerivAt_id x).sub_const (2 : ℝ) |>.const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_id x).sub_const (1 : ℝ))).congr_deriv (by dsimp [σ₂]; ring) |>.deriv
  have hdσ₁ (x : ℝ) : deriv σ₁ x = -1 :=
    ((hasDerivAt_id x).neg.sub_const (3 / 2 : ℝ)).congr_deriv (by ring) |>.deriv
  have hdσ₂ (x : ℝ) : deriv σ₂ x = 1 :=
    ((hasDerivAt_id x).sub_const (3 / 2 : ℝ)).congr_deriv (by ring) |>.deriv
  have ha0 : u₁ (-2) = 0 := by norm_num [u₁]
  have hb0 : u₂ 2 = 0 := by norm_num [u₂]
  refine ⟨-2, 2, 1, 1, 1, 1, 1, max 1 1, ha, hb, linearElasticityLaw 1, linearElasticityLaw 1,
    hF₁, hF₂, piecewiseLinearSpring 1 1 1, hp, f₁, f₂, hf₁, hf₂,
    u₁, u₂, σ₁, σ₂, hu₁, hu₂, hσ₁, hσ₂, ha0, hb0,
    fun x _ ↦ by simp [linearElasticityLaw_apply, hdu₁ x],
    fun x _ ↦ by simp [linearElasticityLaw_apply, hdu₂ x],
    fun x _ ↦ by simp [f₁, hdσ₁ x], fun x _ ↦ by simp [f₂, hdσ₂ x],
    by norm_num [u₁, u₂], by norm_num [σ₁, σ₂],
    by simp [σ₁, piecewiseLinearSpring_apply]; norm_num, ?_⟩
  intro hsol
  let v₁ : LeftPinnedH1 (-2) (-1) ha :=
    LeftPinnedH1.ofContDiffOn ha (contDiffOn_id.add (contDiffOn_const (c := 2))) (by norm_num)
  let v : SpringRodsSpace (-2) 2 1 ha hb := mkPair v₁ 0
  have hv_mem : v ∈ rigidExtensionSet ha hb := by
    rw [mem_rigidExtensionSet_iff]
    have hθv : springLength ha hb v = 1 := by
      simp only [v, v₁, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
        leftEndEval_zero]; norm_num
    exact ⟨by linarith, by linarith⟩
  have hvi := hsol.2 v hv_mem
  have hstep := rod_ibp_variational_step ha hb hF₁ hF₂ (piecewiseLinearSpring 1 1 1)
    hf₁ hf₂ hu₁ hu₂ hσ₁ hσ₂
    (fun x _ ↦ by simp [linearElasticityLaw_apply, hdu₁ x])
    (fun x _ ↦ by simp [linearElasticityLaw_apply, hdu₂ x])
    (fun x _ ↦ by simp [f₁, hdσ₁ x]) (fun x _ ↦ by simp [f₂, hdσ₂ x])
    ha0 hb0 v
  dsimp only at hstep
  set u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
    (RightPinnedH1.ofContDiffOn hb hu₂ hb0)
  have hθu : springLength ha hb u = 2 := by
    simp only [u, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
      RightPinnedH1.leftEndEval_ofContDiffOn]; norm_num [u₁, u₂]
  have hp0 : piecewiseLinearSpring 1 1 1 (springLength ha hb u) = 0 := by
    rw [hθu]; simp [piecewiseLinearSpring_apply]
  have hev_u1 : rightEndEval ha (WithLp.ofLp u).1 = 0 := by
    change rightEndEval ha (LeftPinnedH1.ofContDiffOn ha hu₁ ha0) = 0
    simp only [LeftPinnedH1.rightEndEval_ofContDiffOn]; norm_num [u₁]
  have hev_u2 : leftEndEval hb (WithLp.ofLp u).2 = 0 := by
    change leftEndEval hb (RightPinnedH1.ofContDiffOn hb hu₂ hb0) = 0
    simp only [RightPinnedH1.leftEndEval_ofContDiffOn]; norm_num [u₂]
  have hev_v1 : rightEndEval ha (WithLp.ofLp v).1 = 1 := by
    change rightEndEval ha v₁ = 1
    simp only [v₁, LeftPinnedH1.rightEndEval_ofContDiffOn]; norm_num
  have hev_v2 : leftEndEval hb (WithLp.ofLp v).2 = 0 := leftEndEval_zero hb
  rw [hp0, zero_mul, add_zero, hev_u1, hev_u2, hev_v1, hev_v2] at hstep
  have hσ1_val : σ₁ (-1) = -1 / 2 := by norm_num [σ₁]
  have hσ2_val : σ₂ 1 = -1 / 2 := by norm_num [σ₂]
  rw [hσ1_val, hσ2_val] at hstep
  linarith

/-- Strong contact problem with rigid spring in both compression and extension (`\eqref{2.4d}`). -/
@[expose] def IsRigidSpringStrongContactSol (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
  (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
  (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
  (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
  u₁ a = 0 ∧ u₂ b = 0 ∧
  2 * l + u₂ l - u₁ (-l) = 2 * l ∧
  σ₁ (-l) = 0 ∧ σ₂ l = 0

theorem isRigidSpringStrongContactSol_def (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidSpringStrongContactSol a b l F₁ F₂ f₁ f₂ u₁ u₂ σ₁ σ₂ =
      ((∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      2 * l + u₂ l - u₁ (-l) = 2 * l ∧
      σ₁ (-l) = 0 ∧ σ₂ l = 0) := rfl

@[simp, grind =]
theorem isRigidSpringStrongContactSol_iff (a b l : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ) :
    IsRigidSpringStrongContactSol a b l F₁ F₂ f₁ f₂ u₁ u₂ σ₁ σ₂ ↔
      (∀ x ∈ Ioo a (-l), σ₁ x = F₁ x (deriv u₁ x)) ∧
      (∀ x ∈ Ioo l b, σ₂ x = F₂ x (deriv u₂ x)) ∧
      (∀ x ∈ Ioo a (-l), deriv σ₁ x + f₁ x = 0) ∧
      (∀ x ∈ Ioo l b, deriv σ₂ x + f₂ x = 0) ∧
      u₁ a = 0 ∧ u₂ b = 0 ∧
      2 * l + u₂ l - u₁ (-l) = 2 * l ∧
      σ₁ (-l) = 0 ∧ σ₂ l = 0 := Iff.rfl

/-- Variational derivation of Problem `𝒫'''_V` (`\eqref{vppp}`) from `\eqref{2.4d}`. -/
theorem isRigidSpringVariationalSol_of_isRigidSpringStrongContactSol
    {a b l m₁ M₁ m₂ M₂ : ℝ} (ha : a < -l) (hb : l < b)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : IsElasticityLawOn a (-l) m₁ M₁ F₁)
    (hF₂ : IsElasticityLawOn l b m₂ M₂ F₂) (p : ℝ → ℝ)
    {f₁ f₂ u₁ u₂ σ₁ σ₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo a (-l))))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo l b)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (Icc a (-l))) (hu₂ : ContDiffOn ℝ 1 u₂ (Icc l b))
    (hσ₁ : ContDiffOn ℝ 1 σ₁ (Icc a (-l))) (hσ₂ : ContDiffOn ℝ 1 σ₂ (Icc l b))
    (hsol : IsRigidSpringStrongContactSol a b l F₁ F₂ f₁ f₂ u₁ u₂ σ₁ σ₂) :
    IsRigidSpringVariationalSol ha hb hF₁ hF₂ p hf₁ hf₂
      (mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ hsol.2.2.2.2.1)
        (RightPinnedH1.ofContDiffOn hb hu₂ hsol.2.2.2.2.2.1)) := by
  rcases hsol with ⟨hc₁, hc₂, heq₁, heq₂, ha0, hb0, hlen, hσ1_zero, hσ2_zero⟩
  set u := mkPair (LeftPinnedH1.ofContDiffOn ha hu₁ ha0)
    (RightPinnedH1.ofContDiffOn hb hu₂ hb0)
  have hθu : springLength ha hb u = 2 * l := by
    simp only [u, springLength_mkPair, LeftPinnedH1.rightEndEval_ofContDiffOn,
      RightPinnedH1.leftEndEval_ofContDiffOn]; linarith
  refine ⟨hθu, fun v hv ↦ ?_⟩
  rw [mem_rigidSpringSet_iff] at hv
  have hstep := rod_ibp_variational_step ha hb hF₁ hF₂ p hf₁ hf₂ hu₁ hu₂ hσ₁ hσ₂
    hc₁ hc₂ heq₁ heq₂ ha0 hb0 v
  dsimp only at hstep
  rw [hσ1_zero, hσ2_zero, hθu, hv] at hstep
  linarith

/-- Section 2 necessity counterexample wrapper: if the force sequence `f_n` does
not converge to `f` (`f_n = 1` while `f = 0`), solutions `u_n = 1` of the penalized problem fail
to converge to the limit solution `u* = 0`. -/
theorem not_tendsto_penalized_of_const_force_offset :
    Quasivariational.IsPenaltyOperatorFor (Set.univ : Set ℝ) (Set.univ : Set ℝ)
        (Quasivariational.doubleProjPenalty (Set.univ : Set ℝ) univ_nonempty isClosed_univ
          convex_univ (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ) ∧
      (∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      Quasivariational.IsQuasivariationalSol (Set.univ : Set ℝ) id (fun _ _ ↦ 0) 0 (0 : ℝ) ∧
      (∀ n : ℕ, Quasivariational.IsQuasivariationalSol (Set.univ : Set ℝ)
        (Quasivariational.penalizedOp id
          (Quasivariational.doubleProjPenalty (Set.univ : Set ℝ) univ_nonempty isClosed_univ
            convex_univ (Set.univ : Set ℝ) univ_nonempty isClosed_univ convex_univ)
          (1 / ((n : ℝ) + 1)))
        (fun _ _ ↦ 0) 1 (1 : ℝ)) ∧
      ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
  Quasivariational.not_tendsto_penalized_of_const_force_offset

end Papers.arxiv_2309_04365

end
