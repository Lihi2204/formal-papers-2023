module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitoriano Ruas, "Fine error bounds for
   approximate asymmetric saddle point problems", arXiv:2307.03742,
   https://arxiv.org/abs/2307.03742. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import Papers.arxiv_2307_03742.Preparatory

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Weak Coercivity of Asymmetric Saddle-Point Bilinear Forms

This module formalizes Section 3 of Vitoriano Ruas, *Fine error bounds for approximate asymmetric
saddle point problems* (`arXiv:2307.03742`):

1. **Asymmetric saddle-point bilinear form**: `asymmetricSaddleForm a b d` on the Hilbert product
   spaces `WithLp 2 (P × U)` and `WithLp 2 (Q × V)`, defined by
   `c((p, u), (q, v)) = a(p, q) + b(u, q) + d(p, v)`, together with its sharp continuity bound
   `‖c‖ ≤ ((1 + √5) / 2) * max ‖a‖ (max ‖b‖ ‖d‖)`.
2. **Associated Riesz operators**: `opB b : Q →L[ℝ] U` and `opD d : P →L[ℝ] V` satisfying
   `⟪u, opB b q⟫_ℝ = b u q` and `⟪opD d p, v⟫_ℝ = d p v`, with `‖opB b‖ ≤ ‖b‖`, `‖opD d‖ ≤ ‖d‖`,
   and `‖(opD d).adjoint‖ ≤ ‖d‖`.
3. **Explicit weak-coercivity stability constant**: `nuConst` and `gammaConst`, and the main
   weak-coercivity and well-posedness theorem `weak_coercivity_asymmetric_saddle` showing that the
   three inf–sup conditions on `a` (on `ker (opD d) × ker (opB b)`), `b` (on `U × Q`), and `d.flip`
   (on `V × P`) with constants `α, β, δ > 0` imply weak coercivity of `asymmetricSaddleForm a b d`
   with constant `gammaConst ‖a‖ α β δ > 0`.
4. **Non-vacuity witness**: `exists_asymmetricSaddle_nonvacuity_witness` demonstrating joint
   satisfiability of all hypotheses on a genuinely asymmetric finite-dimensional Hilbert system.

## Main declarations

- `Papers.«arxiv-2307.03742».asymmetricSaddleForm`
- `Papers.«arxiv-2307.03742».abs_asymmetricSaddleForm_le`
- `Papers.«arxiv-2307.03742».norm_asymmetricSaddleForm_le`
- `Papers.«arxiv-2307.03742».opB`
- `Papers.«arxiv-2307.03742».opD`
- `Papers.«arxiv-2307.03742».nuConst`
- `Papers.«arxiv-2307.03742».gammaConst`
- `Papers.«arxiv-2307.03742».asymmetricSaddleForm_satisfiesInfSupWith`
- `Papers.«arxiv-2307.03742».weak_coercivity_asymmetric_saddle`
- `Papers.«arxiv-2307.03742».weak_coercivity_asymmetric_saddle_sSup`
- `Papers.«arxiv-2307.03742».exists_asymmetricSaddle_nonvacuity_witness`
- `Papers.«arxiv-2307.03742».exists_not_norm_asymmetricSaddleForm_le_max`

## Source correspondence

- `main.tex` (`arXiv:2307.03742`):
  - `\label{bilinearformc}` (`main.tex:172-174`): `asymmetricSaddleForm`
  - `\label{cc}` (`main.tex:176-177`, `main.tex:198-201`): `abs_asymmetricSaddleForm_le`,
    `norm_asymmetricSaddleForm_le`, `exists_not_norm_asymmetricSaddleForm_le_max`
  - `\label{operators}` (`main.tex:179-194`): `opB`, `opD`, `inner_opB_eq`, `inner_opD_eq`,
    `inner_adjoint_opD_eq`, `norm_opB_le`, `norm_opD_le`, `norm_adjoint_opD_le`
  - `\label{deltac}`, `\label{gamma}` (`main.tex:276-285`): `nuConst`, `gammaConst`
  - `\label{theo,infsups}`, `\label{wcc}`, `\label{infsups}`, `\label{conormc}`
    (`main.tex:208-293`): `asymmetricSaddleForm_satisfiesInfSupWith`,
    `weak_coercivity_asymmetric_saddle`, `weak_coercivity_asymmetric_saddle_sSup`
-/

public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace Papers.arxiv_2307_03742

section BilinearForm

variable {P Q U V : Type*}
  [SeminormedAddCommGroup P] [NormedSpace ℝ P]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The asymmetric saddle-point bilinear form `c((p, u), (q, v)) = a(p, q) + b(u, q) + d(p, v)`
on `WithLp 2 (P × U) × WithLp 2 (Q × V)`. -/
def asymmetricSaddleForm (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) :
    WithLp 2 (P × U) →L[ℝ] WithLp 2 (Q × V) →L[ℝ] ℝ :=
  a.bilinearComp (WithLp.fstL 2 ℝ P U) (WithLp.fstL 2 ℝ Q V) +
    b.bilinearComp (WithLp.sndL 2 ℝ P U) (WithLp.fstL 2 ℝ Q V) +
    d.bilinearComp (WithLp.fstL 2 ℝ P U) (WithLp.sndL 2 ℝ Q V)

/-- Definitional unfolding of `asymmetricSaddleForm`. -/
lemma asymmetricSaddleForm_def (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) :
    asymmetricSaddleForm a b d =
      a.bilinearComp (WithLp.fstL 2 ℝ P U) (WithLp.fstL 2 ℝ Q V) +
        b.bilinearComp (WithLp.sndL 2 ℝ P U) (WithLp.fstL 2 ℝ Q V) +
        d.bilinearComp (WithLp.fstL 2 ℝ P U) (WithLp.sndL 2 ℝ Q V) := by rfl

/-- Evaluation of `asymmetricSaddleForm` on product vectors. -/
@[simp, grind =]
lemma asymmetricSaddleForm_apply (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) (w : WithLp 2 (P × U)) (z : WithLp 2 (Q × V)) :
    asymmetricSaddleForm a b d w z = a w.fst z.fst + b w.snd z.fst + d w.fst z.snd := by
  simp [asymmetricSaddleForm_def]

/-- Evaluation of `asymmetricSaddleForm` on explicit `WithLp.toLp 2` pairs. -/
lemma asymmetricSaddleForm_toLp (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) (p : P) (u : U) (q : Q) (v : V) :
    asymmetricSaddleForm a b d (WithLp.toLp 2 (p, u)) (WithLp.toLp 2 (q, v)) =
      a p q + b u q + d p v := by
  simp

private lemma golden_poly_id {φ x₁ x₂ y₁ y₂ : ℝ} (hφ_sq : φ ^ 2 = φ + 1) :
    φ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) -
      (x₁ * y₁ + x₂ * y₁ + x₁ * y₂) ^ 2 =
    (φ - 1) * y₁ ^ 2 * (x₁ - φ * x₂) ^ 2 +
      (φ - 1) * x₁ ^ 2 * (y₁ - φ * y₂) ^ 2 +
      (2 - φ) * (x₁ * y₁ - (φ + 1) * x₂ * y₂) ^ 2 := by
  linear_combination
    ((x₁ * y₁ - x₂ * y₂) ^ 2 + (1 - φ) * (x₁ ^ 2 * y₂ ^ 2 + x₂ ^ 2 * y₁ ^ 2) +
      (φ + 1) * x₂ ^ 2 * y₂ ^ 2 + 2 * x₁ * x₂ * y₁ ^ 2 + 2 * x₁ ^ 2 * y₁ * y₂) * hφ_sq

private lemma golden_quad_ineq {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    x₁ * y₁ + x₂ * y₁ + x₁ * y₂ ≤
      ((1 + Real.sqrt 5) / 2) * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    dsimp [φ]
    linarith
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp [φ]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * h5
  have hsq_diff :
      (x₁ * y₁ + x₂ * y₁ + x₁ * y₂) ^ 2 ≤
        φ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    have hsum_sq :
        0 ≤ (φ - 1) * y₁ ^ 2 * (x₁ - φ * x₂) ^ 2 +
          (φ - 1) * x₁ ^ 2 * (y₁ - φ * y₂) ^ 2 +
          (2 - φ) * (x₁ * y₁ - (φ + 1) * x₂ * y₂) ^ 2 := by
      have hφ1 : 0 ≤ φ - 1 := by
        have : 1 ≤ Real.sqrt 5 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        dsimp [φ]
        linarith
      have hφ2 : 0 ≤ 2 - φ := by
        have : Real.sqrt 5 ≤ 3 := by
          have h9 : Real.sqrt 9 = 3 := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [← h9]
          exact Real.sqrt_le_sqrt (by norm_num)
        dsimp [φ]
        linarith
      positivity
    have hid := golden_poly_id (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) hφ_sq
    linarith
  have hrhs_eq :
      (φ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2)) ^ 2 =
        φ ^ 2 * (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hlhs_nn : 0 ≤ x₁ * y₁ + x₂ * y₁ + x₁ * y₂ := by positivity
  have hrhs_nn : 0 ≤ φ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
    positivity
  nlinarith [sq_nonneg (φ * Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) -
    (x₁ * y₁ + x₂ * y₁ + x₁ * y₂))]

/-- Sharp continuity bound on `asymmetricSaddleForm` with golden-ratio factor `(1 + √5) / 2`. -/
theorem abs_asymmetricSaddleForm_le (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) (w : WithLp 2 (P × U)) (z : WithLp 2 (Q × V)) :
    |asymmetricSaddleForm a b d w z| ≤
      ((1 + Real.sqrt 5) / 2) * max ‖a‖ (max ‖b‖ ‖d‖) * ‖w‖ * ‖z‖ := by
  set M := max ‖a‖ (max ‖b‖ ‖d‖)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg a) (le_max_left _ _)
  have haM : ‖a‖ ≤ M := le_max_left _ _
  have hbM : ‖b‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdM : ‖d‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hw_norm : ‖w‖ = Real.sqrt (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2) :=
    WithLp.prod_norm_eq_of_L2 w
  have hz_norm : ‖z‖ = Real.sqrt (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) :=
    WithLp.prod_norm_eq_of_L2 z
  have h1 :
      |asymmetricSaddleForm a b d w z| ≤
        M * (‖w.fst‖ * ‖z.fst‖ + ‖w.snd‖ * ‖z.fst‖ + ‖w.fst‖ * ‖z.snd‖) := by
    rw [asymmetricSaddleForm_apply]
    have ha : |a w.fst z.fst| ≤ M * (‖w.fst‖ * ‖z.fst‖) := by
      have h := a.le_opNorm₂ w.fst z.fst
      rw [Real.norm_eq_abs] at h
      calc |a w.fst z.fst| ≤ ‖a‖ * ‖w.fst‖ * ‖z.fst‖ := h
        _ ≤ M * ‖w.fst‖ * ‖z.fst‖ := by gcongr
        _ = M * (‖w.fst‖ * ‖z.fst‖) := by ring
    have hb : |b w.snd z.fst| ≤ M * (‖w.snd‖ * ‖z.fst‖) := by
      have h := b.le_opNorm₂ w.snd z.fst
      rw [Real.norm_eq_abs] at h
      calc |b w.snd z.fst| ≤ ‖b‖ * ‖w.snd‖ * ‖z.fst‖ := h
        _ ≤ M * ‖w.snd‖ * ‖z.fst‖ := by gcongr
        _ = M * (‖w.snd‖ * ‖z.fst‖) := by ring
    have hd : |d w.fst z.snd| ≤ M * (‖w.fst‖ * ‖z.snd‖) := by
      have h := d.le_opNorm₂ w.fst z.snd
      rw [Real.norm_eq_abs] at h
      calc |d w.fst z.snd| ≤ ‖d‖ * ‖w.fst‖ * ‖z.snd‖ := h
        _ ≤ M * ‖w.fst‖ * ‖z.snd‖ := by gcongr
        _ = M * (‖w.fst‖ * ‖z.snd‖) := by ring
    calc |a w.fst z.fst + b w.snd z.fst + d w.fst z.snd|
        ≤ |a w.fst z.fst + b w.snd z.fst| + |d w.fst z.snd| := abs_add_le _ _
      _ ≤ |a w.fst z.fst| + |b w.snd z.fst| + |d w.fst z.snd| := by
          gcongr; exact abs_add_le _ _
      _ ≤ M * (‖w.fst‖ * ‖z.fst‖) + M * (‖w.snd‖ * ‖z.fst‖) + M * (‖w.fst‖ * ‖z.snd‖) := by
          linarith
      _ = M * (‖w.fst‖ * ‖z.fst‖ + ‖w.snd‖ * ‖z.fst‖ + ‖w.fst‖ * ‖z.snd‖) := by ring
  have h2 := golden_quad_ineq (norm_nonneg w.fst) (norm_nonneg w.snd)
    (norm_nonneg z.fst) (norm_nonneg z.snd)
  rw [hw_norm, hz_norm]
  calc |asymmetricSaddleForm a b d w z|
      ≤ M * (‖w.fst‖ * ‖z.fst‖ + ‖w.snd‖ * ‖z.fst‖ + ‖w.fst‖ * ‖z.snd‖) := h1
    _ ≤ M * (((1 + Real.sqrt 5) / 2) * Real.sqrt (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2) *
          Real.sqrt (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hM_nn
    _ = ((1 + Real.sqrt 5) / 2) * M * Real.sqrt (‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2) *
          Real.sqrt (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by ring

/-- Operator-norm bound on `asymmetricSaddleForm`. -/
theorem norm_asymmetricSaddleForm_le (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ)
    (d : P →L[ℝ] V →L[ℝ] ℝ) :
    ‖asymmetricSaddleForm a b d‖ ≤ ((1 + Real.sqrt 5) / 2) * max ‖a‖ (max ‖b‖ ‖d‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have h1 : 0 ≤ (1 + Real.sqrt 5) / 2 := by positivity
    have h2 : 0 ≤ max ‖a‖ (max ‖b‖ ‖d‖) := le_trans (norm_nonneg a) (le_max_left _ _)
    exact mul_nonneg h1 h2) fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have h1 : 0 ≤ (1 + Real.sqrt 5) / 2 := by positivity
    have h2 : 0 ≤ max ‖a‖ (max ‖b‖ ‖d‖) := le_trans (norm_nonneg a) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg h1 h2) (norm_nonneg w)) fun z ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_asymmetricSaddleForm_le a b d w z

end BilinearForm

section RieszOperators

variable {P Q U V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace Q] in
/-- The continuous linear operator `B : Q →L[ℝ] U` induced by `b : U →L[ℝ] Q →L[ℝ] ℝ` via
`⟪u, B q⟫_ℝ = b u q`. -/
def opB (b : U →L[ℝ] Q →L[ℝ] ℝ) : Q →L[ℝ] U :=
  ((InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp b.flip

omit [CompleteSpace Q] in
/-- Definitional unfolding of `opB`. -/
lemma opB_def (b : U →L[ℝ] Q →L[ℝ] ℝ) :
    opB b =
      ((InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        b.flip := by rfl

omit [CompleteSpace Q] in
/-- Riesz inner-product identity `⟪u, opB b q⟫_ℝ = b u q`. -/
@[simp]
lemma inner_opB_eq (b : U →L[ℝ] Q →L[ℝ] ℝ) (u : U) (q : Q) :
    ⟪u, opB b q⟫_ℝ = b u q := by
  rw [real_inner_comm]
  change ⟪(InnerProductSpace.toDual ℝ U).symm (b.flip q), u⟫_ℝ = b u q
  exact InnerProductSpace.toDual_symm_apply

omit [CompleteSpace Q] in
/-- Operator-norm bound `‖opB b‖ ≤ ‖b‖`. -/
theorem norm_opB_le (b : U →L[ℝ] Q →L[ℝ] ℝ) : ‖opB b‖ ≤ ‖b‖ := by
  refine (opB b).opNorm_le_bound (norm_nonneg b) fun q ↦ ?_
  have h1 : ‖opB b q‖ = ‖b.flip q‖ :=
    (InnerProductSpace.toDual ℝ U).symm.norm_map (b.flip q)
  rw [h1]
  calc ‖b.flip q‖ ≤ ‖b.flip‖ * ‖q‖ := b.flip.le_opNorm q
    _ = ‖b‖ * ‖q‖ := by rw [b.opNorm_flip]

omit [CompleteSpace P] in
/-- The continuous linear operator `D : P →L[ℝ] V` induced by `d : P →L[ℝ] V →L[ℝ] ℝ` via
`⟪D p, v⟫_ℝ = d p v`. -/
def opD (d : P →L[ℝ] V →L[ℝ] ℝ) : P →L[ℝ] V :=
  ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp d

omit [CompleteSpace P] in
/-- Definitional unfolding of `opD`. -/
lemma opD_def (d : P →L[ℝ] V →L[ℝ] ℝ) :
    opD d =
      ((InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        d := by rfl

omit [CompleteSpace P] in
/-- Riesz inner-product identity `⟪opD d p, v⟫_ℝ = d p v`. -/
@[simp]
lemma inner_opD_eq (d : P →L[ℝ] V →L[ℝ] ℝ) (p : P) (v : V) :
    ⟪opD d p, v⟫_ℝ = d p v := by
  change ⟪(InnerProductSpace.toDual ℝ V).symm (d p), v⟫_ℝ = d p v
  exact InnerProductSpace.toDual_symm_apply

/-- Adjoint Riesz inner-product identity `⟪p, (opD d).adjoint v⟫_ℝ = d p v`. -/
@[simp]
lemma inner_adjoint_opD_eq (d : P →L[ℝ] V →L[ℝ] ℝ) (p : P) (v : V) :
    ⟪p, (opD d).adjoint v⟫_ℝ = d p v := by
  rw [ContinuousLinearMap.adjoint_inner_right, inner_opD_eq]

/-- Norm identity `‖(opD d).adjoint v‖ = ‖d.flip v‖`. -/
lemma norm_adjoint_opD_apply (d : P →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    ‖(opD d).adjoint v‖ = ‖d.flip v‖ := by
  have heq : (opD d).adjoint v = (InnerProductSpace.toDual ℝ P).symm (d.flip v) := by
    refine ext_inner_left ℝ fun p ↦ ?_
    rw [inner_adjoint_opD_eq, real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (y := d.flip v) (x := p)).symm
  rw [heq, (InnerProductSpace.toDual ℝ P).symm.norm_map]

omit [CompleteSpace P] in
/-- Operator-norm bound `‖opD d‖ ≤ ‖d‖`. -/
theorem norm_opD_le (d : P →L[ℝ] V →L[ℝ] ℝ) : ‖opD d‖ ≤ ‖d‖ := by
  refine (opD d).opNorm_le_bound (norm_nonneg d) fun p ↦ ?_
  have h1 : ‖opD d p‖ = ‖d p‖ :=
    (InnerProductSpace.toDual ℝ V).symm.norm_map (d p)
  rw [h1]
  exact d.le_opNorm p

/-- Operator-norm bound `‖(opD d).adjoint‖ ≤ ‖d‖`. -/
theorem norm_adjoint_opD_le (d : P →L[ℝ] V →L[ℝ] ℝ) : ‖(opD d).adjoint‖ ≤ ‖d‖ := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_opD_le d

end RieszOperators

section Constants

/-- Intermediate stability constant `ν = α * δ / √((‖a‖ + δ) ^ 2 + α ^ 2)`. -/
def nuConst (normA α δ : ℝ) : ℝ :=
  α * δ / Real.sqrt ((normA + δ) ^ 2 + α ^ 2)

/-- Definitional unfolding of `nuConst`. -/
lemma nuConst_def (normA α δ : ℝ) :
    nuConst normA α δ = α * δ / Real.sqrt ((normA + δ) ^ 2 + α ^ 2) := by rfl

/-- Weak-coercivity stability constant `γ = β * ν / √((ν + ‖a‖) ^ 2 + β ^ 2)`. -/
def gammaConst (normA α β δ : ℝ) : ℝ :=
  β * nuConst normA α δ / Real.sqrt ((nuConst normA α δ + normA) ^ 2 + β ^ 2)

/-- Definitional unfolding of `gammaConst`. -/
lemma gammaConst_def (normA α β δ : ℝ) :
    gammaConst normA α β δ =
      β * nuConst normA α δ / Real.sqrt ((nuConst normA α δ + normA) ^ 2 + β ^ 2) := by rfl

/-- Positivity of `nuConst` for `0 ≤ normA`, `0 < α`, and `0 < δ`. -/
theorem nuConst_pos {normA α δ : ℝ} (hA : 0 ≤ normA) (hα : 0 < α) (hδ : 0 < δ) :
    0 < nuConst normA α δ := by
  rw [nuConst_def]
  refine div_pos (mul_pos hα hδ) (Real.sqrt_pos.mpr ?_)
  positivity

/-- Positivity of `gammaConst` for `0 ≤ normA`, `0 < α`, `0 < β`, and `0 < δ`. -/
theorem gammaConst_pos {normA α β δ : ℝ} (hA : 0 ≤ normA) (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    0 < gammaConst normA α β δ := by
  have hν : 0 < nuConst normA α δ := nuConst_pos hA hα hδ
  rw [gammaConst_def]
  refine div_pos (mul_pos hβ hν) (Real.sqrt_pos.mpr ?_)
  positivity

end Constants

section WeakCoercivity

variable {P Q U V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma exists_unit_vector_ge_norm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) {β : ℝ} (hB : B.SatisfiesInfSupWith β)
    {e : E} (he : e ≠ 0) :
    ∃ f : F, ‖f‖ = 1 ∧ β * ‖e‖ ≤ B e f := by
  let w : F := (InnerProductSpace.toDual ℝ F).symm (B e)
  have hw_norm : ‖w‖ = ‖B e‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map (B e)
  have hw_pos : 0 < ‖w‖ := by
    rw [hw_norm]
    exact lt_of_lt_of_le (mul_pos hB.pos (norm_pos_iff.mpr he)) (hB.mul_norm_le e)
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · rw [map_smul, smul_eq_mul]
    have hinner : B e w = ‖w‖ ^ 2 := by
      have h1 : ⟪w, w⟫_ℝ = B e w := InnerProductSpace.toDual_symm_apply
      rw [← h1, real_inner_self_eq_norm_sq]
    rw [hinner, inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hw_pos.ne', hw_norm]
    exact hB.mul_norm_le e

/-- Quantitative inf–sup stability of `asymmetricSaddleForm a b d` with explicit constant
`gammaConst ‖a‖ α β δ` under the three subsystem inf–sup conditions. -/
theorem asymmetricSaddleForm_satisfiesInfSupWith
    (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (d : P →L[ℝ] V →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : b.SatisfiesInfSupWith β)
    (hd : d.flip.SatisfiesInfSupWith δ) :
    (asymmetricSaddleForm a b d).SatisfiesInfSupWith (gammaConst ‖a‖ α β δ) := by
  set γ := gammaConst ‖a‖ α β δ
  set ν := nuConst ‖a‖ α δ
  have hγ_pos : 0 < γ := gammaConst_pos (norm_nonneg a) ha.pos hb.pos hd.pos
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hγ_pos, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · set p : P := w.fst
    set u : U := w.snd
    let R : Submodule ℝ P := (opD d).ker
    let S : Submodule ℝ Q := (opB b).ker
    have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
    have : CompleteSpace Rᗮ := FiniteDimensional.completeSpace ℝ Rᗮ
    let r : R := ⟨R.starProjection p, R.starProjection_apply_mem p⟩
    let m : Rᗮ := ⟨Rᗮ.starProjection p, Rᗮ.starProjection_apply_mem p⟩
    have hrm_add : (r : P) + (m : P) = p := by
      change R.starProjection p + Rᗮ.starProjection p = p
      rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
    have hrm_orth : ⟪(r : P), (m : P)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal r.2 m.2
    have hp_sq : ‖p‖ ^ 2 = ‖r‖ ^ 2 + ‖m‖ ^ 2 := by
      rw [← hrm_add, norm_add_sq_real, hrm_orth]
      simp [Submodule.norm_coe]
    have hp_norm : ‖p‖ = Real.sqrt (‖r‖ ^ 2 + ‖m‖ ^ 2) := by
      rw [← hp_sq, Real.sqrt_sq (norm_nonneg p)]
    have hw_sq : ‖w‖ ^ 2 = ‖r‖ ^ 2 + ‖m‖ ^ 2 + ‖u‖ ^ 2 := by
      have hw2 : ‖w‖ ^ 2 = ‖p‖ ^ 2 + ‖u‖ ^ 2 := by
        rw [WithLp.prod_norm_eq_of_L2]
        have hnn : 0 ≤ ‖p‖ ^ 2 + ‖u‖ ^ 2 := by positivity
        simp [p, u, Real.sq_sqrt hnn]
      linarith
    have hw_norm : ‖w‖ = Real.sqrt (‖r‖ ^ 2 + ‖m‖ ^ 2 + ‖u‖ ^ 2) := by
      rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
    have hbound1 : β * ‖u‖ - ‖a‖ * ‖p‖ ≤ ‖asymmetricSaddleForm a b d w‖ := by
      rcases eq_or_ne u 0 with hu0 | hu_ne
      · rw [hu0, norm_zero, mul_zero, zero_sub]
        have hnn : 0 ≤ ‖a‖ * ‖p‖ := by positivity
        linarith [norm_nonneg (asymmetricSaddleForm a b d w)]
      · obtain ⟨q₁, hq₁_norm, hbq₁⟩ := exists_unit_vector_ge_norm b hb hu_ne
        let z₁ : WithLp 2 (Q × V) := WithLp.toLp 2 (q₁, (0 : V))
        have hz₁_norm : ‖z₁‖ = 1 := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [z₁, hq₁_norm]
        have hap : -‖a‖ * ‖p‖ ≤ a p q₁ := by
          have habs : |a p q₁| ≤ ‖a‖ * ‖p‖ := by
            have h := a.le_opNorm₂ p q₁
            rw [Real.norm_eq_abs, hq₁_norm, mul_one] at h
            exact h
          linarith [neg_abs_le (a p q₁)]
        have hc1 : β * ‖u‖ - ‖a‖ * ‖p‖ ≤ asymmetricSaddleForm a b d w z₁ := by
          have hw_eq : w = WithLp.toLp 2 (p, u) := rfl
          rw [hw_eq]
          simp only [z₁, asymmetricSaddleForm_toLp, map_zero, add_zero]
          linarith
        calc β * ‖u‖ - ‖a‖ * ‖p‖ ≤ asymmetricSaddleForm a b d w z₁ := hc1
          _ ≤ |asymmetricSaddleForm a b d w z₁| := le_abs_self _
          _ ≤ ‖asymmetricSaddleForm a b d w‖ * ‖z₁‖ := by
              rw [← Real.norm_eq_abs]
              exact (asymmetricSaddleForm a b d w).le_opNorm z₁
          _ = ‖asymmetricSaddleForm a b d w‖ := by rw [hz₁_norm, mul_one]
    have hbound2 : δ * ‖m‖ ≤ ‖asymmetricSaddleForm a b d w‖ := by
      rcases eq_or_ne m 0 with hm0 | hm_ne
      · rw [hm0, norm_zero, mul_zero]
        exact norm_nonneg _
      · have hadj_bound : ∀ v : V, δ * ‖v‖ ≤ ‖(opD d).adjoint v‖ := fun v ↦ by
          rw [norm_adjoint_opD_apply]
          exact hd.mul_norm_le v
        have hm_orth_ker : (m : P) ∈ (opD d).adjoint.adjoint.kerᗮ := by
          rw [ContinuousLinearMap.adjoint_adjoint]
          exact m.2
        have hDm_ge : δ * ‖m‖ ≤ ‖opD d m.1‖ := by
          have h := adjoint_infSup_on_ker_adjoint_orth (opD d).adjoint hadj_bound hm_orth_ker
          rw [ContinuousLinearMap.adjoint_adjoint] at h
          exact h
        have hDm_pos : 0 < ‖opD d m.1‖ :=
          lt_of_lt_of_le (mul_pos hd.pos (norm_pos_iff.mpr hm_ne)) hDm_ge
        let v₂ : V := ‖opD d m.1‖⁻¹ • opD d m.1
        have hv₂_norm : ‖v₂‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hDm_pos),
            inv_mul_cancel₀ hDm_pos.ne']
        have hdm_eq : d m.1 v₂ = ‖opD d m.1‖ := by
          rw [← inner_opD_eq, inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
            mul_div_cancel_left₀ _ hDm_pos.ne']
        have hdr_zero : d r.1 v₂ = 0 := by
          rw [← inner_opD_eq]
          have hker : opD d r.1 = 0 := LinearMap.mem_ker.mp r.2
          rw [hker, inner_zero_left]
        let z₂ : WithLp 2 (Q × V) := WithLp.toLp 2 ((0 : Q), v₂)
        have hz₂_norm : ‖z₂‖ = 1 := by
          rw [WithLp.prod_norm_eq_of_L2]
          simp [z₂, hv₂_norm]
        have hc2 : δ * ‖m‖ ≤ asymmetricSaddleForm a b d w z₂ := by
          have hdp : d p v₂ = d r.1 v₂ + d m.1 v₂ := by
            rw [← hrm_add, map_add, add_apply]
          have hw_eq : w = WithLp.toLp 2 (p, u) := rfl
          rw [hw_eq]
          simp only [z₂, asymmetricSaddleForm_toLp, map_zero, zero_add]
          rw [hdp, hdr_zero, zero_add, hdm_eq]
          exact hDm_ge
        calc δ * ‖m‖ ≤ asymmetricSaddleForm a b d w z₂ := hc2
          _ ≤ |asymmetricSaddleForm a b d w z₂| := le_abs_self _
          _ ≤ ‖asymmetricSaddleForm a b d w‖ * ‖z₂‖ := by
              rw [← Real.norm_eq_abs]
              exact (asymmetricSaddleForm a b d w).le_opNorm z₂
          _ = ‖asymmetricSaddleForm a b d w‖ := by rw [hz₂_norm, mul_one]
    have hbound3 : α * ‖r‖ - ‖a‖ * ‖m‖ ≤ ‖asymmetricSaddleForm a b d w‖ := by
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · rw [hr0, norm_zero, mul_zero, zero_sub]
        have hnn : 0 ≤ ‖a‖ * ‖m‖ := by positivity
        linarith [norm_nonneg (asymmetricSaddleForm a b d w)]
      · obtain ⟨s₃, hs₃_norm, has₃⟩ := exists_unit_vector_ge_norm
          (a.bilinearComp R.subtypeL S.subtypeL) ha hr_ne
        let z₃ : WithLp 2 (Q × V) := WithLp.toLp 2 ((s₃ : Q), (0 : V))
        have hz₃_norm : ‖z₃‖ = 1 := by
          rw [WithLp.prod_norm_eq_of_L2]
          have hs3' : ‖(s₃ : Q)‖ = 1 := hs₃_norm
          simp [z₃, hs3']
        have hbus3 : b u s₃.1 = 0 := by
          rw [← inner_opB_eq]
          have hker : opB b s₃.1 = 0 := LinearMap.mem_ker.mp s₃.2
          rw [hker, inner_zero_right]
        have ham : -‖a‖ * ‖m‖ ≤ a m.1 s₃.1 := by
          have habs : |a m.1 s₃.1| ≤ ‖a‖ * ‖m‖ := by
            have h := a.le_opNorm₂ m.1 s₃.1
            have hs3' : ‖(s₃ : Q)‖ = 1 := hs₃_norm
            rw [Real.norm_eq_abs, hs3', mul_one, Submodule.norm_coe] at h
            exact h
          linarith [neg_abs_le (a m.1 s₃.1)]
        have hc3 : α * ‖r‖ - ‖a‖ * ‖m‖ ≤ asymmetricSaddleForm a b d w z₃ := by
          have hap : a p s₃.1 = a r.1 s₃.1 + a m.1 s₃.1 := by
            rw [← hrm_add, map_add, add_apply]
          have hw_eq : w = WithLp.toLp 2 (p, u) := rfl
          rw [hw_eq]
          simp only [z₃, asymmetricSaddleForm_toLp, map_zero, add_zero]
          rw [hap, hbus3, add_zero]
          have has3' : α * ‖r‖ ≤ a r.1 s₃.1 := has₃
          linarith
        calc α * ‖r‖ - ‖a‖ * ‖m‖ ≤ asymmetricSaddleForm a b d w z₃ := hc3
          _ ≤ |asymmetricSaddleForm a b d w z₃| := le_abs_self _
          _ ≤ ‖asymmetricSaddleForm a b d w‖ * ‖z₃‖ := by
              rw [← Real.norm_eq_abs]
              exact (asymmetricSaddleForm a b d w).le_opNorm z₃
          _ = ‖asymmetricSaddleForm a b d w‖ := by rw [hz₃_norm, mul_one]
    have hstep1 : ν * ‖p‖ ≤ ‖asymmetricSaddleForm a b d w‖ := by
      have hν_eq : ν = α * δ / Real.sqrt (α ^ 2 + (‖a‖ + δ) ^ 2) := by
        rw [show ν = nuConst ‖a‖ α δ from rfl, nuConst_def, add_comm (α ^ 2)]
      rw [hp_norm, hν_eq]
      exact (dupire_max_ineq ha.pos (norm_nonneg a) hd.pos (norm_nonneg r) (norm_nonneg m)).trans
        (max_le hbound3 hbound2)
    have hstep2 : γ * ‖w‖ ≤ ‖asymmetricSaddleForm a b d w‖ := by
      have hw_from_pu : ‖w‖ = Real.sqrt (‖u‖ ^ 2 + ‖p‖ ^ 2) := by
        rw [hw_norm, hp_sq]
        ring_nf
      have hγ_eq : γ = β * ν / Real.sqrt (β ^ 2 + (‖a‖ + ν) ^ 2) := by
        rw [show γ = gammaConst ‖a‖ α β δ from rfl, gammaConst_def,
          add_comm (β ^ 2), add_comm ‖a‖ ν]
      rw [hw_from_pu, hγ_eq]
      exact (dupire_max_ineq hb.pos (norm_nonneg a)
        (nuConst_pos (norm_nonneg a) ha.pos hd.pos) (norm_nonneg u) (norm_nonneg p)).trans
        (max_le hbound1 hstep1)
    exact hstep2

/-- **Weak Coercivity and Well-Posedness of Asymmetric Saddle-Point Forms.** On finite-dimensional
real Hilbert spaces `P, Q, U, V` with `finrank ℝ P = finrank ℝ Q` and `finrank ℝ U = finrank ℝ V`
(which together with `hb` and `hd` automatically ensures
`finrank ℝ (opD d).ker = finrank ℝ (opB b).ker`), the three inf–sup conditions on `a`, `b`, and
`d.flip` imply weak coercivity with constant `gammaConst ‖a‖ α β δ > 0` and invertibility of
`asymmetricSaddleForm a b d : WithLp 2 (P × U) →L[ℝ] StrongDual ℝ (WithLp 2 (Q × V))`. -/
theorem weak_coercivity_asymmetric_saddle
    (hPQ : finrank ℝ P = finrank ℝ Q) (hUV : finrank ℝ U = finrank ℝ V)
    (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (d : P →L[ℝ] V →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : b.SatisfiesInfSupWith β)
    (hd : d.flip.SatisfiesInfSupWith δ) :
    (asymmetricSaddleForm a b d).SatisfiesInfSupWith (gammaConst ‖a‖ α β δ) ∧
      (asymmetricSaddleForm a b d).IsInvertible := by
  have hcoerc := asymmetricSaddleForm_satisfiesInfSupWith a b d ha hb hd
  have hdim_sum :
      finrank ℝ (WithLp 2 (P × U)) = finrank ℝ (WithLp 2 (Q × V)) := by
    have h1 : finrank ℝ (WithLp 2 (P × U)) = finrank ℝ P + finrank ℝ U := by
      rw [(WithLp.linearEquiv 2 ℝ (P × U)).finrank_eq, Module.finrank_prod]
    have h2 : finrank ℝ (WithLp 2 (Q × V)) = finrank ℝ Q + finrank ℝ V := by
      rw [(WithLp.linearEquiv 2 ℝ (Q × V)).finrank_eq, Module.finrank_prod]
    linarith [hPQ, hUV]
  exact ⟨hcoerc, (asymmetricSaddleForm a b d).isInvertible_of_satisfiesInfSupWith_of_finrank_eq
    hcoerc hdim_sum⟩

/-- Unit-sphere supremum formulation of weak coercivity matching the classical variational
inf–sup inequality on `Z \ {0}`. -/
theorem weak_coercivity_asymmetric_saddle_sSup
    (a : P →L[ℝ] Q →L[ℝ] ℝ) (b : U →L[ℝ] Q →L[ℝ] ℝ) (d : P →L[ℝ] V →L[ℝ] ℝ)
    {α β δ : ℝ}
    (ha : (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL).SatisfiesInfSupWith α)
    (hb : b.SatisfiesInfSupWith β)
    (hd : d.flip.SatisfiesInfSupWith δ)
    (w : WithLp 2 (P × U)) :
    gammaConst ‖a‖ α β δ * ‖w‖ ≤
      sSup ((fun z : {z : WithLp 2 (Q × V) // z ≠ 0} ↦
        asymmetricSaddleForm a b d w z.1 / ‖z.1‖) '' Set.univ) := by
  have hcoerc := asymmetricSaddleForm_satisfiesInfSupWith a b d ha hb hd
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [norm_zero, mul_zero, map_zero, zero_apply, zero_div, Set.image_univ]
    exact Real.sSup_nonneg (by rintro _ ⟨z, rfl⟩; exact le_rfl)
  · obtain ⟨z₀, hz₀_norm, hz₀_ge⟩ :=
      exists_unit_vector_ge_norm (asymmetricSaddleForm a b d) hcoerc hw
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz₀_norm
      exact zero_ne_one hz₀_norm
    have hbdd :
        BddAbove ((fun z : {z : WithLp 2 (Q × V) // z ≠ 0} ↦
          asymmetricSaddleForm a b d w z.1 / ‖z.1‖) '' Set.univ) := by
      refine ⟨‖asymmetricSaddleForm a b d w‖, ?_⟩
      rintro _ ⟨z, -, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr z.2)]
      calc asymmetricSaddleForm a b d w z.1
          ≤ |asymmetricSaddleForm a b d w z.1| := le_abs_self _
        _ ≤ ‖asymmetricSaddleForm a b d w‖ * ‖z.1‖ := by
            rw [← Real.norm_eq_abs]
            exact (asymmetricSaddleForm a b d w).le_opNorm z.1
    have hle :
        asymmetricSaddleForm a b d w z₀ / ‖z₀‖ ≤
          sSup ((fun z : {z : WithLp 2 (Q × V) // z ≠ 0} ↦
            asymmetricSaddleForm a b d w z.1 / ‖z.1‖) '' Set.univ) :=
      le_csSup hbdd ⟨⟨z₀, hz₀_ne⟩, Set.mem_univ _, rfl⟩
    rw [hz₀_norm, div_one] at hle
    exact hz₀_ge.trans hle

end WeakCoercivity

section NonVacuityAndErrata

/-- Concrete non-vacuity witness on `P = Q = EuclideanSpace ℝ (Fin 2)` and `U = V = ℝ`:
with `a(p, q) = p 0 * q 1`, `b(u, q) = u * q 0`, and `d(p, v) = 2 * p 1 * v`
(genuinely asymmetric since `b` has unit norm and `d` has norm `2`), all dimension and inf–sup
hypotheses of `weak_coercivity_asymmetric_saddle` hold jointly with `α = 1`, `β = 1`, `δ = 2`. -/
theorem exists_asymmetricSaddle_nonvacuity_witness :
    let P := EuclideanSpace ℝ (Fin 2)
    let U := ℝ
    let a : P →L[ℝ] P →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
    let b : U →L[ℝ] P →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    let d : P →L[ℝ] U →L[ℝ] ℝ :=
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (ContinuousLinearMap.id ℝ ℝ)
    finrank ℝ (opD d).ker = finrank ℝ (opB b).ker ∧
      (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL).SatisfiesInfSupWith 1 ∧
      b.SatisfiesInfSupWith 1 ∧
      d.flip.SatisfiesInfSupWith 2 ∧
      0 < gammaConst ‖a‖ 1 1 2 := by
  intro P U a b d
  let e₀ : P := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : P := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, he₀_0, he₀_1]
      norm_num
    nlinarith [norm_nonneg e₀, sq_nonneg (‖e₀‖ - 1)]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, he₁_0, he₁_1]
      norm_num
    nlinarith [norm_nonneg e₁, sq_nonneg (‖e₁‖ - 1)]
  have hkerD : (opD d).ker = ℝ ∙ e₀ := by
    ext p
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hp ↦ ⟨p 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hp1 : p 1 = 0 := by
        have h0 : d p 1 = 0 := by
          have hp' : opD d p = 0 := hp
          rw [← inner_opD_eq, hp', inner_zero_left]
        change (2 * p 1) * 1 = 0 at h0
        linarith
      ext i
      fin_cases i
      · change p.ofLp 0 * e₀.ofLp 0 = p.ofLp 0
        rw [he₀_0, mul_one]
      · change p.ofLp 0 * e₀.ofLp 1 = p.ofLp 1
        rw [he₀_1, hp1, mul_zero]
    · subst hc
      change opD d (c • e₀) = 0
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_opD_eq, inner_zero_left]
      change (2 * (c * e₀ 1)) * v = 0
      simp [he₀_1]
  have hkerB : (opB b).ker = ℝ ∙ e₁ := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hq ↦ ⟨q 1, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hq0 : q 0 = 0 := by
        have h0 : b 1 q = 0 := by
          have hq' : opB b q = 0 := hq
          rw [← inner_opB_eq, hq', inner_zero_right]
        change 1 * q 0 = 0 at h0
        linarith
      ext i
      fin_cases i
      · change q.ofLp 1 * e₁.ofLp 0 = q.ofLp 0
        rw [he₁_0, hq0, mul_zero]
      · change q.ofLp 1 * e₁.ofLp 1 = q.ofLp 1
        rw [he₁_1, mul_one]
    · subst hc
      change opB b (c • e₁) = 0
      refine ext_inner_left ℝ fun u ↦ ?_
      rw [inner_opB_eq, inner_zero_right]
      change u * (c * e₁ 0) = 0
      simp [he₁_0]
  have hdim_ker : finrank ℝ (opD d).ker = finrank ℝ (opB b).ker := by
    rw [hkerD, hkerB, finrank_span_singleton (by
      intro h0
      have h1 : e₀ 0 = (0 : P) 0 := congrFun (congrArg WithLp.ofLp h0) 0
      simp [he₀_0] at h1), finrank_span_singleton (by
      intro h0
      have h1 : e₁ 1 = (0 : P) 1 := congrFun (congrArg WithLp.ofLp h0) 1
      simp [he₁_1] at h1)]
  have he₁_kerB : e₁ ∈ (opB b).ker := by
    rw [hkerB]
    exact Submodule.subset_span rfl
  have ha_infsup :
      (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun r ↦ ?_⟩
    have hr_mem : r.1 ∈ ℝ ∙ e₀ := hkerD ▸ r.2
    rcases Submodule.mem_span_singleton.mp hr_mem with ⟨c, hc⟩
    let s₁ : (opB b).ker := ⟨e₁, he₁_kerB⟩
    have hs₁_norm : ‖s₁‖ = 1 := he₁_norm
    have hr_norm : ‖r‖ = |c| := by
      change ‖r.1‖ = |c|
      rw [← hc, norm_smul, he₀_norm, Real.norm_eq_abs, mul_one]
    have hval :
        |(a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL r) s₁| = |c| := by
      change |a r.1 e₁| = |c|
      rw [← hc]
      change |(c * e₀ 0) * e₁ 1| = |c|
      simp [he₀_0, he₁_1]
    have hle :
        |(a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL r) s₁| ≤
          ‖a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL r‖ * ‖s₁‖ := by
      rw [← Real.norm_eq_abs]
      exact (a.bilinearComp (opD d).ker.subtypeL (opB b).ker.subtypeL r).le_opNorm s₁
    rw [one_mul, hr_norm, ← hval]
    simpa [hs₁_norm] using hle
  have hb_infsup : b.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    have hval : |b u e₀| = |u| := by
      change |u * e₀ 0| = |u|
      simp [he₀_0]
    have hle : |b u e₀| ≤ ‖b u‖ * ‖e₀‖ := by
      rw [← Real.norm_eq_abs]
      exact (b u).le_opNorm e₀
    rw [one_mul, Real.norm_eq_abs, ← hval]
    simpa [he₀_norm] using hle
  have hd_infsup : d.flip.SatisfiesInfSupWith 2 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨by norm_num, fun v ↦ ?_⟩
    have hval : |d.flip v e₁| = 2 * |v| := by
      change |(2 * e₁ 1) * v| = 2 * |v|
      simp [he₁_1, abs_mul]
    have hle : |d.flip v e₁| ≤ ‖d.flip v‖ * ‖e₁‖ := by
      rw [← Real.norm_eq_abs]
      exact (d.flip v).le_opNorm e₁
    rw [Real.norm_eq_abs, ← hval]
    simpa [he₁_norm] using hle
  exact ⟨hdim_ker, ha_infsup, hb_infsup, hd_infsup,
    gammaConst_pos (norm_nonneg a) zero_lt_one zero_lt_one (by norm_num)⟩

/-- Counterexample to `‖c‖ ≤ max[‖a‖, ‖b‖, ‖d‖]`: on `P = Q = U = V = ℝ` with unit multiplication
bilinear forms `a = b = d = mul ℝ ℝ`, `max ‖a‖ (max ‖b‖ ‖d‖) = 1` whereas
`c((1, 1), (1, 1)) = 3 > 2 = 1 * ‖(1, 1)‖ * ‖(1, 1)‖`. -/
theorem exists_not_norm_asymmetricSaddleForm_le_max :
    let m : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    max ‖m‖ (max ‖m‖ ‖m‖) * ‖w‖ * ‖w‖ < asymmetricSaddleForm m m m w w := by
  intro m w
  have hm_norm : ‖m‖ = 1 := by simp [m]
  have hw_sq : ‖w‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [w]
    norm_num
  have hc_val : asymmetricSaddleForm m m m w w = 3 := by
    simp [w, m]
    norm_num
  rw [hm_norm, max_self, max_self]
  nlinarith [hw_sq, hc_val]

end NonVacuityAndErrata

end Papers.arxiv_2307_03742

end
