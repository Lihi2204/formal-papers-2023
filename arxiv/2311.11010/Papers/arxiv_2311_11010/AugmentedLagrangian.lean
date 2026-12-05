module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2311_11010.PenaltyMethod
public import Papers.arxiv_2311_11010.WaveOperator

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proximal Augmented Lagrangian Regularization, MOALM, and IR-WRI Equivalence

This module formalizes Section 3.3 ("Regularization by the AL method") and Appendix C ("IR-WRI
method") of Ali Gholami, *Full Waveform Inversion and Lagrange Multipliers* (`arXiv:2311.11010v1`),
under standard Lean axioms:

1. **Proximal Lagrangian, dual ascent, and Augmented Lagrangian elimination
   (`alProximalLagrangian`, `augmentedLagrangian`, `alDualUpdate`)**: completing the square in the
   primal multiplier around a prior multiplier `w`, exact elimination to the standard Augmented
   Lagrangian, completing the square wrt the extended source `alExtendedSource`, unique
   maximization over the multiplier, and exact partial Fréchet gradients (`HasGradientAt` and
   `gradient`).
2. **Block AL saddle-point linear system and global saddle optimality (`alExtendedSource`,
   `IsAlSaddleSol`)**: $2 \times 2$ block matrix representation via `penaltySaddleMatrix` with the
   extended source $b^* - \mu^{-1} w$, and unconditional three-way equivalence (for $\mu > 0$)
   between `IsSaddlePointOn`, vanishing multiplier/wavefield gradients, and `IsAlSaddleSol`.
3. **Wavefield-oriented AL (`irwriWavefield`, `irwriMultiplier`, `irwriModelNext`,
   `irwriDualNext`) vs. multiplier-oriented AL (`moalmMultiplier`, `moalmWavefield`,
   `moalmModelNext`, `moalmDualNext`)**: closed-form Schur uniqueness, exact four-component iterate
   equivalence, three-source wavefield decomposition, and zero-prior (`w = 0`) reduction to the
   quadratic penalty method.
4. **ADMM / IR-WRI alternating characterization and statement repair (`irwriAdmmModelObj`,
   `IsAdmmIrwriStep`, `irwriPrintedModelObj`, `exists_printed_irwri_m_subproblem_discrepancy`)**:
   equivalence of ADMM on `augmentedLagrangian` with `IRWRI` / `MOALM` at step length
   $\alpha = \mu^{-1}$, together with a concrete causal 1D acoustic wave counterexample witnessing
   the discrepancy in the literal un-updated inner-product term printed in Appendix C.

## Main declarations

* `Papers.arxiv_2311_11010.alProximalLagrangian`,
  `Papers.arxiv_2311_11010.augmentedLagrangian`, `Papers.arxiv_2311_11010.alDualUpdate`,
  `Papers.arxiv_2311_11010.alExtendedSource`,
  `Papers.arxiv_2311_11010.alProximalLagrangian_eq_augmentedLagrangian_sub`,
  `Papers.arxiv_2311_11010.isGreatest_alProximalLagrangian_multiplier`
* `Papers.arxiv_2311_11010.IsAlSaddleSol`,
  `Papers.arxiv_2311_11010.isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol`,
  `Papers.arxiv_2311_11010.alProximalLagrangian_saddlePoint_tfae`
* `Papers.arxiv_2311_11010.irwriWavefield`, `Papers.arxiv_2311_11010.irwriMultiplier`,
  `Papers.arxiv_2311_11010.irwriModelNext`, `Papers.arxiv_2311_11010.irwriDualNext`,
  `Papers.arxiv_2311_11010.moalmMultiplier`, `Papers.arxiv_2311_11010.moalmWavefield`,
  `Papers.arxiv_2311_11010.moalmModelNext`, `Papers.arxiv_2311_11010.moalmDualNext`,
  `Papers.arxiv_2311_11010.moalmWavefield_eq_three_source`
* `Papers.arxiv_2311_11010.irwriAdmmModelObj`, `Papers.arxiv_2311_11010.IsAdmmIrwriStep`,
  `Papers.arxiv_2311_11010.isAdmmIrwriStep_tfae`,
  `Papers.arxiv_2311_11010.irwriPrintedModelObj`,
  `Papers.arxiv_2311_11010.exists_printed_irwri_m_subproblem_discrepancy`

## Source correspondence

Read against `2023_multiplier.tex` (`arXiv:2311.11010v1`):
* `\label{LAL}`, `\label{AL_obj}`: `alProximalLagrangian`, `augmentedLagrangian`,
  `alDualUpdate`, `alProximalLagrangian_eq_augmentedLagrangian_sub`,
  `augmentedLagrangian_eq_extended_source_sub`, `isGreatest_alProximalLagrangian_multiplier`,
  partial `HasGradientAt`/`gradient` theorems.
* `\label{AL}`: `alExtendedSource`, `IsAlSaddleSol`,
  `isAlSaddleSol_iff_penaltySaddleMatrix_mulVec`,
  `isSaddlePointOn_alProximalLagrangian_iff_gradients_eq_zero`,
  `isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol`,
  `alProximalLagrangian_saddlePoint_tfae`, `existsUnique_isSaddlePointOn_alProximalLagrangian`.
* `\label{IRWRI}`, `\label{IRWRIa}`–`\label{IRWRId}`: `irwriWavefield`, `irwriMultiplier`,
  `irwriModelNext`, `irwriDualNext`.
* `\label{MOALM}`, `\label{MOALMa}`–`\label{MOALMd}`: `moalmMultiplier`, `moalmWavefield`,
  `moalmModelNext`, `moalmDualNext`, `irwriMultiplier_eq_moalmMultiplier`,
  `irwriWavefield_eq_moalmWavefield`, `irwriModelNext_eq_moalmModelNext`,
  `irwriDualNext_eq_moalmDualNext`, `moalmWavefield_eq_three_source`, zero-prior (`w = 0`)
  reductions.
* `\label{IRWRI_w}`, `\label{IRWRI_lambda}`: `irwriAdmmModelObj`,
  `IsAdmmIrwriStep`, `forall_augmentedLagrangian_le_iff_eq_irwriWavefield`,
  `isAdmmIrwriStep_irwriWavefield_irwriModelNext_irwriDualNext`, `isAdmmIrwriStep_iff_eq_irwri`,
  `isAdmmIrwriStep_tfae`.

## Formalization Notes

In Appendix C `\eqref{IRWRI_m}` (`2023_multiplier.tex`, line 906,
`arXiv:2311.11010v1`), the ADMM model-update subproblem prints
$\arg\min_m \frac{\mu}{2}\|A(m) u^+ - b\|_2^2 + \langle w, A(m) u - b^* \rangle$ with the
un-updated wavefield `u` in the inner-product term instead of the updated wavefield `u^+` required
by ADMM on `\eqref{AL_obj}` and by equivalence with `\eqref{IRWRIc}` at $\alpha = \mu^{-1}$.
`irwriAdmmModelObj` and `IsAdmmIrwriStep` formalize the repaired ADMM subproblem using `u^+` in
both terms, while `irwriPrintedModelObj` and `exists_printed_irwri_m_subproblem_discrepancy`
exhibit a concrete heterogeneous causal 1D acoustic wave instance where the literal printed
objective has a strictly different unique global minimizer. See `README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2311_11010

/-! ### 1. Proximal Lagrangian, Dual Ascent, and Augmented Lagrangian Elimination -/

section ProximalAndAugmentedLagrangian

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Proximal-regularized FWI Lagrangian around a prior multiplier estimate `w`:
$\mathcal{L}_{\mu,\mathrm{prox}}(m, w, u, v) = \mathcal{L}(m, u, v) - \frac{1}{2\mu}\|v - w\|_2^2$.
-/
noncomputable def alProximalLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) : ℝ :=
  fwiLagrangian Dtt L0 P bStar dStar m u v - (1 / (2 * μ)) * ‖v - w‖ ^ 2

/-- Definitional unfolding of `alProximalLagrangian`. -/
theorem alProximalLagrangian_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m w u v =
      fwiLagrangian Dtt L0 P bStar dStar m u v - (1 / (2 * μ)) * ‖v - w‖ ^ 2 := by rfl

/-- Standard Augmented Lagrangian function obtained by eliminating the primal multiplier:
$\mathcal{L}_{\mathrm{AL}}(m, u, w) = \frac{1}{2}\|P u - d^*\|_2^2 +
\frac{\mu}{2}\|A(m) u - b^*\|_2^2 + \langle w, A(m) u - b^* \rangle$. -/
noncomputable def augmentedLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) : ℝ :=
  (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
    (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - bStar‖ ^ 2 +
      ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ

/-- Definitional unfolding of `augmentedLagrangian`. -/
theorem augmentedLagrangian_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m u w =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - bStar‖ ^ 2 +
          ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ := by rfl

/-- Decomposition of `augmentedLagrangian` as `penaltyObjective` plus the multiplier pairing. -/
theorem augmentedLagrangian_eq_penaltyObjective_add_inner (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m u w =
      penaltyObjective Dtt L0 P bStar dStar μ m u +
        ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ := by
  rw [augmentedLagrangian_def, penaltyObjective_def]

/-- Dual-ascent multiplier update $w^+ = w + \mu (A(m^+) u^+ - b^*)$. -/
noncomputable def alDualUpdate (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (μ : ℝ) (w : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T)) :
    EuclideanSpace ℝ (X × T) :=
  w + μ • ((waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar)

/-- Definitional unfolding of `alDualUpdate`. -/
theorem alDualUpdate_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T))
    (μ : ℝ) (w : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    alDualUpdate Dtt L0 bStar μ w mPlus uPlus =
      w + μ • ((waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus - bStar) := by rfl

/-- Space–time coordinate evaluation of `alDualUpdate`. -/
@[simp, grind =] theorem alDualUpdate_apply (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (μ : ℝ) (w : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T)) (xt : X × T) :
    alDualUpdate Dtt L0 bStar μ w mPlus uPlus xt =
      w xt + μ * ((waveMatrix Dtt L0 mPlus).toEuclideanLin uPlus xt - bStar xt) := by rfl

/-- Extended physical-plus-prior volume source $\tilde b = b^* - \mu^{-1} w$. -/
noncomputable def alExtendedSource {X' T' : Type*} (bStar w : EuclideanSpace ℝ (X' × T'))
    (μ : ℝ) : EuclideanSpace ℝ (X' × T') :=
  bStar - μ⁻¹ • w

/-- Definitional unfolding of `alExtendedSource`. -/
theorem alExtendedSource_def {X' T' : Type*} (bStar w : EuclideanSpace ℝ (X' × T')) (μ : ℝ) :
    alExtendedSource bStar w μ = bStar - μ⁻¹ • w := by rfl

/-- Space–time coordinate evaluation of `alExtendedSource`. -/
@[simp, grind =] theorem alExtendedSource_apply {X' T' : Type*}
    (bStar w : EuclideanSpace ℝ (X' × T')) (μ : ℝ) (xt : X' × T') :
    alExtendedSource bStar w μ xt = bStar xt - μ⁻¹ * w xt := by rfl

/-- With zero prior multiplier (`w = 0`), `alExtendedSource` reduces to `bStar`. -/
@[simp, grind =] theorem alExtendedSource_zero_prior {X' T' : Type*}
    (bStar : EuclideanSpace ℝ (X' × T')) (μ : ℝ) :
    alExtendedSource bStar 0 μ = bStar := by
  rw [alExtendedSource_def, smul_zero, sub_zero]

/-- With zero prior multiplier (`w = 0`), `alProximalLagrangian` reduces to
`penaltyDampedLagrangian`. -/
@[simp, grind =] theorem alProximalLagrangian_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m 0 u v =
      penaltyDampedLagrangian Dtt L0 P bStar dStar μ m u v := by
  rw [alProximalLagrangian_def, penaltyDampedLagrangian_def, sub_zero]

/-- With zero prior multiplier (`w = 0`), `augmentedLagrangian` reduces to `penaltyObjective`. -/
@[simp, grind =] theorem augmentedLagrangian_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m u 0 =
      penaltyObjective Dtt L0 P bStar dStar μ m u := by
  rw [augmentedLagrangian_eq_penaltyObjective_add_inner, inner_zero_left, add_zero]

/-- **Completing the square in `alProximalLagrangian` wrt the primal multiplier `v`**: for
`μ ≠ 0`, maximizing over `v` centers the quadratic penalty at $w + \mu(A(m) u - b^*)$ and leaves
`augmentedLagrangian`. -/
theorem alProximalLagrangian_eq_augmentedLagrangian_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m w u v =
      augmentedLagrangian Dtt L0 P bStar dStar μ m u w -
        (1 / (2 * μ)) *
          ‖v - (w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar))‖ ^ 2 := by
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  let δv := v - w
  rw [alProximalLagrangian_def, fwiLagrangian_def, augmentedLagrangian_def]
  have hv : v = w + δv := by dsimp [δv]; abel
  have hsub : v - (w + μ • r) = δv - μ • r := by dsimp [δv]; abel
  change (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + ⟪v, r⟫_ℝ - (1 / (2 * μ)) * ‖δv‖ ^ 2 =
    (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + (μ / 2) * ‖r‖ ^ 2 + ⟪w, r⟫_ℝ -
      (1 / (2 * μ)) * ‖v - (w + μ • r)‖ ^ 2
  rw [hsub, hv, inner_add_left, norm_sub_sq_real δv (μ • r), inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hμ]; ring

/-- **Completing the square in `augmentedLagrangian` wrt the prior multiplier `w`**: for `μ ≠ 0`,
absorbing `w` into the extended source $b^* - \mu^{-1} w$ shifts the penalty objective by
$-\frac{1}{2\mu}\|w\|_2^2$. -/
theorem augmentedLagrangian_eq_extended_source_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m u w =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - (bStar - μ⁻¹ • w)‖ ^ 2 -
          (1 / (2 * μ)) * ‖w‖ ^ 2 := by
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  rw [augmentedLagrangian_def]
  have hr : (waveMatrix Dtt L0 m).toEuclideanLin u - (bStar - μ⁻¹ • w) = r + μ⁻¹ • w := by
    dsimp [r]; abel
  change (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + (μ / 2) * ‖r‖ ^ 2 + ⟪w, r⟫_ℝ =
    (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
      (μ / 2) * ‖(waveMatrix Dtt L0 m).toEuclideanLin u - (bStar - μ⁻¹ • w)‖ ^ 2 -
        (1 / (2 * μ)) * ‖w‖ ^ 2
  rw [hr, norm_add_sq_real r (μ⁻¹ • w), inner_smul_right, real_inner_comm r w, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hμ]; ring

/-- Reduction of `augmentedLagrangian` to `penaltyObjective` at `alExtendedSource bStar w μ`
for `μ ≠ 0`. -/
theorem augmentedLagrangian_eq_penaltyObjective_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m u w =
      penaltyObjective Dtt L0 P (alExtendedSource bStar w μ) dStar μ m u -
        (1 / (2 * μ)) * ‖w‖ ^ 2 := by
  rw [augmentedLagrangian_eq_extended_source_sub Dtt L0 P bStar dStar hμ m u w,
    penaltyObjective_def, alExtendedSource_def]

/-- Reduction of `alProximalLagrangian` to `penaltyDampedLagrangian` at
`alExtendedSource bStar w μ` for `μ ≠ 0`. -/
theorem alProximalLagrangian_eq_penaltyDampedLagrangian_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m w u v =
      penaltyDampedLagrangian Dtt L0 P (alExtendedSource bStar w μ) dStar μ m u v -
        (1 / (2 * μ)) * ‖w‖ ^ 2 := by
  rw [alProximalLagrangian_eq_augmentedLagrangian_sub Dtt L0 P bStar dStar hμ m w u v,
    augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ m u w,
    penaltyDampedLagrangian_eq_penaltyObjective_sub Dtt L0 P (alExtendedSource bStar w μ) dStar
      hμ m u v]
  have hvec : v - (w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)) =
      v - μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - alExtendedSource bStar w μ) := by
    simp only [alExtendedSource_def, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]; abel
  rw [hvec]; ring

/-- Evaluating `alProximalLagrangian` at $v = w + \mu (A(m) u - b^*)$ yields
`augmentedLagrangian`. -/
theorem alProximalLagrangian_optimal_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w u : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m w u
        (w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar)) =
      augmentedLagrangian Dtt L0 P bStar dStar μ m u w := by
  rw [alProximalLagrangian_eq_augmentedLagrangian_sub Dtt L0 P bStar dStar hμ m w u]; simp

/-- For `0 < μ`, maximizing `alProximalLagrangian` over the primal multiplier `v` attains
`augmentedLagrangian`. -/
theorem isGreatest_alProximalLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w u : EuclideanSpace ℝ (X × T)) :
    IsGreatest (Set.range fun v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v)
      (augmentedLagrangian Dtt L0 P bStar dStar μ m u w) := by
  refine ⟨⟨w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar),
    alProximalLagrangian_optimal_multiplier Dtt L0 P bStar dStar hμ.ne' m w u⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  dsimp only
  rw [alProximalLagrangian_eq_augmentedLagrangian_sub Dtt L0 P bStar dStar hμ.ne' m w u v]
  have hnonneg :
      0 ≤ (1 / (2 * μ)) *
        ‖v - (w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar))‖ ^ 2 := by positivity
  linarith

/-- For `0 < μ`, `alProximalLagrangian` attains `augmentedLagrangian` iff
$v = w + \mu (A(m) u - b^*)$. -/
theorem alProximalLagrangian_eq_augmentedLagrangian_iff (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    alProximalLagrangian Dtt L0 P bStar dStar μ m w u v =
        augmentedLagrangian Dtt L0 P bStar dStar μ m u w ↔
      v = w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) := by
  rw [alProximalLagrangian_eq_augmentedLagrangian_sub Dtt L0 P bStar dStar hμ.ne' m w u v,
    sub_eq_self, mul_eq_zero]
  simp [hμ.ne', sub_eq_zero]

/-- Exact Fréchet gradient of `alProximalLagrangian` with respect to the primal multiplier `v`:
$\nabla_v \mathcal{L}_{\mu,\mathrm{prox}}(m, w, u, v) = (A(m) u - b^*) - \mu^{-1} (v - w)$. -/
theorem hasGradientAt_alProximalLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun v' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v')
      (((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) - μ⁻¹ • (v - w)) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hL := (hasGradientAt_fwiLagrangian_multiplier Dtt L0 P bStar dStar m u v).hasFDerivAt
  have hnorm : HasFDerivAt (fun v' : EuclideanSpace ℝ (X × T) ↦ (1 / (2 * μ)) * ‖v' - w‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) (μ⁻¹ • (v - w))) v := by
    have hcomp := ((hasStrictFDerivAt_norm_sq (v - w)).hasFDerivAt.comp v
      ((hasFDerivAt_id v).sub_const w)).const_smul (1 / (2 * μ))
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    by_cases hμ : μ = 0
    · simp [hμ]
    · field_simp [hμ]
  simpa only [alProximalLagrangian_def, map_sub] using hL.fun_sub hnorm

/-- Partial `gradient` of `alProximalLagrangian` with respect to the primal multiplier `v`. -/
@[simp] theorem gradient_alProximalLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun v' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v') v =
      ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) - μ⁻¹ • (v - w) :=
  (hasGradientAt_alProximalLagrangian_multiplier Dtt L0 P bStar dStar μ m w u v).gradient

/-- Exact Fréchet gradient of `alProximalLagrangian` with respect to the model `m`:
$\nabla_m \mathcal{L}_{\mu,\mathrm{prox}}(m, w, u, v) = \langle v, D_{tt} u \rangle_t$. -/
theorem hasGradientAt_alProximalLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun m' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m' w u v)
      (timeInner v (Dtt.toEuclideanLin u)) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [alProximalLagrangian_def] using
    (hasGradientAt_fwiLagrangian_model Dtt L0 P bStar dStar m u v).hasFDerivAt.sub_const
      ((1 / (2 * μ)) * ‖v - w‖ ^ 2)

/-- Partial `gradient` of `alProximalLagrangian` with respect to the model `m`. -/
@[simp] theorem gradient_alProximalLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m' w u v) m =
      timeInner v (Dtt.toEuclideanLin u) :=
  (hasGradientAt_alProximalLagrangian_model Dtt L0 P bStar dStar μ m w u v).gradient

/-- Exact Fréchet gradient of `augmentedLagrangian` with respect to the multiplier `w`:
$\nabla_w \mathcal{L}_{\mathrm{AL}}(m, u, w) = A(m) u - b^*$. -/
theorem hasGradientAt_augmentedLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun w' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u w')
      ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  have hinn : HasFDerivAt (fun w' : EuclideanSpace ℝ (X × T) ↦ ⟪w', r⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) r) w := by
    have hclm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) r).hasFDerivAt (x := w)
    refine hclm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' ↦ ?_)
    simp [real_inner_comm]
  simpa only [augmentedLagrangian_eq_penaltyObjective_add_inner] using
    hinn.const_add (penaltyObjective Dtt L0 P bStar dStar μ m u)

/-- Partial `gradient` of `augmentedLagrangian` with respect to the multiplier `w`. -/
@[simp] theorem gradient_augmentedLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    gradient (fun w' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u w') w =
      (waveMatrix Dtt L0 m).toEuclideanLin u - bStar :=
  (hasGradientAt_augmentedLagrangian_multiplier Dtt L0 P bStar dStar μ m u w).gradient

/-- Dual-ascent interpretation of `alDualUpdate` as a step of size `μ` along
$\nabla_w \mathcal{L}_{\mathrm{AL}}(m^+, u^+, w)$. -/
theorem alDualUpdate_eq_add_smul_gradient (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (w : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (uPlus : EuclideanSpace ℝ (X × T)) :
    alDualUpdate Dtt L0 bStar μ w mPlus uPlus =
      w + μ • gradient (fun w' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ mPlus uPlus w') w := by
  rw [alDualUpdate_def, gradient_augmentedLagrangian_multiplier]

/-- Exact Fréchet gradient of `augmentedLagrangian` with respect to the model `m`:
$\nabla_m \mathcal{L}_{\mathrm{AL}}(m, u, w) = \mu\,\langle A(m) u - b^*, D_{tt} u \rangle_t +
\langle w, D_{tt} u \rangle_t$. -/
theorem hasGradientAt_augmentedLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun m' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m' u w)
      (μ • timeInner ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) (Dtt.toEuclideanLin u) +
        timeInner w (Dtt.toEuclideanLin u)) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_penaltyObjective_model Dtt L0 P bStar dStar μ m u).hasFDerivAt
  have h2 : HasFDerivAt (fun m' ↦ ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin u - bStar⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ X) (timeInner w (Dtt.toEuclideanLin u))) m := by
    have hL := (hasGradientAt_fwiLagrangian_model Dtt L0 P bStar dStar m u w).hasFDerivAt
    have heq : (fun m' ↦ ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin u - bStar⟫_ℝ) =
        fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u w -
          (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 := by
      ext m'; rw [fwiLagrangian_def]; ring
    rw [heq]
    exact hL.sub_const _
  simpa only [augmentedLagrangian_eq_penaltyObjective_add_inner, map_add] using h1.fun_add h2

/-- Partial `gradient` of `augmentedLagrangian` with respect to the model `m`. -/
@[simp] theorem gradient_augmentedLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m' u w) m =
      μ • timeInner ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) (Dtt.toEuclideanLin u) +
        timeInner w (Dtt.toEuclideanLin u) :=
  (hasGradientAt_augmentedLagrangian_model Dtt L0 P bStar dStar μ m u w).gradient

/-- Envelope identity matching the model gradient of `augmentedLagrangian` with that of
`alProximalLagrangian` at $v = w + \mu (A(m) u - b^*)$. -/
theorem gradient_augmentedLagrangian_model_eq_gradient_alProximalLagrangian
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m' u w) m =
      gradient (fun m' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m' w u
        (w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar))) m := by
  rw [gradient_augmentedLagrangian_model, gradient_alProximalLagrangian_model, timeInner_add_left,
    timeInner_smul_left, add_comm]

end ProximalAndAugmentedLagrangian

/-! ### 2. Block AL Saddle-Point System and Global Saddle Optimality -/

section AlSaddleAndIterations

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- Exact Fréchet gradient of `alProximalLagrangian` with respect to the wavefield `u`:
$\nabla_u \mathcal{L}_{\mu,\mathrm{prox}}(m, w, u, v) = P^\top (P u - d^*) + A(m)^\top v$. -/
theorem hasGradientAt_alProximalLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun u' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u' v)
      (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [alProximalLagrangian_def] using
    (hasGradientAt_fwiLagrangian_wavefield Dtt L0 P bStar dStar m u v).hasFDerivAt.sub_const
      ((1 / (2 * μ)) * ‖v - w‖ ^ 2)

/-- Partial `gradient` of `alProximalLagrangian` with respect to the wavefield `u`. -/
@[simp] theorem gradient_alProximalLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u' v) u =
      Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v :=
  (hasGradientAt_alProximalLagrangian_wavefield Dtt L0 P bStar dStar μ m w u v).gradient

/-- Exact Fréchet gradient of `augmentedLagrangian` with respect to the wavefield `u`:
$\nabla_u \mathcal{L}_{\mathrm{AL}}(m, u, w) = P^\top (P u - d^*) +
\mu\,A(m)^\top (A(m) u - b^*) + A(m)^\top w$. -/
theorem hasGradientAt_augmentedLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun u' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u' w)
      (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
          ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_penaltyObjective_wavefield Dtt L0 P bStar dStar μ m u).hasFDerivAt
  let LA : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ (X × T) :=
    (waveMatrix Dtt L0 m).toEuclideanLin.toContinuousLinearMap
  have h2 : HasFDerivAt (fun u' ↦ ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u' - bStar⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T))
        ((waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w)) u := by
    have hclm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) w).hasFDerivAt.comp u
      (LA.hasFDerivAt.sub_const bStar)
    refine hclm.congr_fderiv ?_
    ext δu
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, LA,
      LinearMap.coe_toContinuousLinearMap']
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  simpa only [augmentedLagrangian_eq_penaltyObjective_add_inner, map_add] using h1.fun_add h2

/-- Partial `gradient` of `augmentedLagrangian` with respect to the wavefield `u`. -/
@[simp] theorem gradient_augmentedLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u' w) u =
      Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin
          ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w :=
  (hasGradientAt_augmentedLagrangian_wavefield Dtt L0 P bStar dStar μ m u w).gradient

/-- Normal-equation form of the wavefield gradient of `augmentedLagrangian`. -/
theorem gradient_augmentedLagrangian_wavefield_eq_waveNormalMatrix_sub
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (u w : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u' w) u =
      (waveNormalMatrix P (waveMatrix Dtt L0 m) μ).toEuclideanLin u -
        (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar -
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w) := by
  rw [gradient_augmentedLagrangian_wavefield, ← gradient_penaltyObjective_wavefield,
    gradient_penaltyObjective_wavefield_eq_waveNormalMatrix_sub]
  abel

/-- Coupled primal–dual AL saddle-point equations
$A(m) u^+ - \mu^{-1} v^+ = b^* - \mu^{-1} w$ and $P^\top (P u^+ - d^*) + A(m)^\top v^+ = 0$. -/
def IsAlSaddleSol (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = alExtendedSource bStar w μ ∧
    Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
      (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0

/-- Definitional unfolding of `IsAlSaddleSol`. -/
theorem isAlSaddleSol_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus =
      ((waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = alExtendedSource bStar w μ ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0) := by rfl

/-- Equivalence characterization of `IsAlSaddleSol`. -/
@[simp, grind =] theorem isAlSaddleSol_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {m : EuclideanSpace ℝ X} {w uPlus vPlus : EuclideanSpace ℝ (X × T)} :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus ↔
      (waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus = alExtendedSource bStar w μ ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin vPlus = 0 := Iff.rfl

/-- Exact reduction of `IsAlSaddleSol` to `IsPenaltySaddleSol` with `alExtendedSource bStar w μ`. -/
theorem isAlSaddleSol_iff_isPenaltySaddleSol (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus ↔
      IsPenaltySaddleSol Dtt L0 P (alExtendedSource bStar w μ) dStar μ m uPlus vPlus := by
  rw [isAlSaddleSol_iff, isPenaltySaddleSol_iff]

/-- Equivalence between `IsAlSaddleSol` and the $2 \times 2$ block matrix-vector equation driven by
`penaltySaddleMatrix` and `alExtendedSource`. -/
theorem isAlSaddleSol_iff_penaltySaddleMatrix_mulVec (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus ↔
      penaltySaddleMatrix Dtt L0 P μ m *ᵥ Sum.elim uPlus.ofLp vPlus.ofLp =
        Sum.elim (alExtendedSource bStar w μ).ofLp (Pᵀ.toEuclideanLin dStar).ofLp := by
  rw [isAlSaddleSol_iff_isPenaltySaddleSol, isPenaltySaddleSol_iff_penaltySaddleMatrix_mulVec]

private lemma isSaddlePointOn_sub_const_iff {E F : Type*} (g : E → F → ℝ) (c : ℝ) (a : E) (b : F) :
    IsSaddlePointOn Set.univ Set.univ (fun u v ↦ g u v - c) a b ↔
      IsSaddlePointOn Set.univ Set.univ g a b :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    sub_le_sub_iff_right c

/-- Equivalence between `IsAlSaddleSol` and joint vanishing of the multiplier and wavefield partial
gradients of `alProximalLagrangian`. -/
theorem isAlSaddleSol_iff_gradients_eq_zero (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus ↔
      gradient (fun v' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u' vPlus) uPlus = 0 := by
  rw [isAlSaddleSol_iff, alExtendedSource_def, gradient_alProximalLagrangian_multiplier,
    gradient_alProximalLagrangian_wavefield]
  refine and_congr ?_ Iff.rfl
  rw [smul_sub, sub_eq_zero]
  exact ⟨fun h ↦ by
    calc (waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar
        = ((waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus) - (bStar - μ⁻¹ • w) +
            (μ⁻¹ • vPlus - μ⁻¹ • w) := by abel
      _ = μ⁻¹ • vPlus - μ⁻¹ • w := by rw [h, sub_self, zero_add],
    fun h ↦ by
      calc (waveMatrix Dtt L0 m).toEuclideanLin uPlus - μ⁻¹ • vPlus
          = ((waveMatrix Dtt L0 m).toEuclideanLin uPlus - bStar) - (μ⁻¹ • vPlus - μ⁻¹ • w) +
              (bStar - μ⁻¹ • w) := by abel
        _ = bStar - μ⁻¹ • w := by rw [h, sub_self, zero_add]⟩

/-- For `0 < μ`, `(uPlus, vPlus)` is a global saddle point of `alProximalLagrangian` iff it solves
`IsAlSaddleSol` (even without `IsUnit (waveMatrix Dtt L0 m)`). -/
theorem isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 < μ)
    (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) uPlus vPlus ↔
      IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus := by
  have hfun : (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) =
      fun u v ↦ penaltyDampedLagrangian Dtt L0 P (alExtendedSource bStar w μ) dStar μ m u v -
        (1 / (2 * μ)) * ‖w‖ ^ 2 := by
    ext u v
    exact alProximalLagrangian_eq_penaltyDampedLagrangian_sub Dtt L0 P bStar dStar hμ.ne' m w u v
  rw [hfun, isSaddlePointOn_sub_const_iff,
    isSaddlePointOn_penaltyDampedLagrangian_iff_isPenaltySaddleSol Dtt L0 P
      (alExtendedSource bStar w μ) dStar hμ m uPlus vPlus,
    ← isAlSaddleSol_iff_isPenaltySaddleSol]

omit [DecidableEq D] in
/-- For `0 < μ`, `(uPlus, vPlus)` is a global saddle point of `alProximalLagrangian` on
`Set.univ × Set.univ` iff both partial gradients wrt `v` and `u` vanish (without `IsUnit A`). -/
theorem isSaddlePointOn_alProximalLagrangian_iff_gradients_eq_zero
    (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ} (hμ : 0 < μ)
    (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) uPlus vPlus ↔
      gradient (fun v' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u' vPlus) uPlus = 0 := by
  classical
  exact (isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol Dtt L0 P bStar dStar hμ m w
    uPlus vPlus).trans (isAlSaddleSol_iff_gradients_eq_zero Dtt L0 P bStar dStar μ m w uPlus vPlus)

/-- **Three-way AL saddle-point optimality equivalence** for `0 < μ`. -/
theorem alProximalLagrangian_saddlePoint_tfae (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : 0 < μ) (m : EuclideanSpace ℝ X) (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    List.TFAE [
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) uPlus vPlus,
      gradient (fun v' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w uPlus v') vPlus = 0 ∧
        gradient (fun u' ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u' vPlus) uPlus = 0,
      IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus] := by
  tfae_have 1 ↔ 2 :=
    isSaddlePointOn_alProximalLagrangian_iff_gradients_eq_zero Dtt L0 P bStar dStar hμ m w
      uPlus vPlus
  tfae_have 3 ↔ 2 :=
    isAlSaddleSol_iff_gradients_eq_zero Dtt L0 P bStar dStar μ m w uPlus vPlus
  tfae_finish

/-! ### 3. Wavefield-Oriented AL (IR-WRI) vs. Multiplier-Oriented AL (MOALM) -/

/-- Wavefield-oriented AL normal-equation wavefield update
$u^+ = (P^\top P + \mu A(m)^\top A(m))^{-1} (P^\top d^* + \mu A(m)^\top b^* - A(m)^\top w)$. -/
noncomputable def irwriWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  (waveNormalMatrix P (waveMatrix Dtt L0 m) μ)⁻¹.toEuclideanLin
    (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar -
      (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w)

/-- Definitional unfolding of `irwriWavefield`. -/
theorem irwriWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriWavefield Dtt L0 P bStar dStar μ m w =
      (waveNormalMatrix P (waveMatrix Dtt L0 m) μ)⁻¹.toEuclideanLin
        (Pᵀ.toEuclideanLin dStar + μ • (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin bStar -
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin w) := by rfl

/-- Wavefield-oriented AL primal multiplier update $\lambda^+ = w + \mu (A(m) u^+ - b^*)$. -/
noncomputable def irwriMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w) - bStar)

/-- Definitional unfolding of `irwriMultiplier`. -/
theorem irwriMultiplier_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriMultiplier Dtt L0 P bStar dStar μ m w =
      w + μ • ((waveMatrix Dtt L0 m).toEuclideanLin
        (irwriWavefield Dtt L0 P bStar dStar μ m w) - bStar) := by rfl

/-- Wavefield-oriented AL model update with step length `α`. -/
noncomputable def irwriModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt α m (irwriWavefield Dtt L0 P bStar dStar μ m w)
    (irwriMultiplier Dtt L0 P bStar dStar μ m w)

/-- Definitional unfolding of `irwriModelNext`. -/
theorem irwriModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriModelNext Dtt L0 P bStar dStar α μ m w =
      fwiModelUpdate Dtt α m (irwriWavefield Dtt L0 P bStar dStar μ m w)
        (irwriMultiplier Dtt L0 P bStar dStar μ m w) := by rfl

/-- Wavefield-oriented AL prior-multiplier dual update. -/
noncomputable def irwriDualNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  alDualUpdate Dtt L0 bStar μ w (irwriModelNext Dtt L0 P bStar dStar α μ m w)
    (irwriWavefield Dtt L0 P bStar dStar μ m w)

/-- Definitional unfolding of `irwriDualNext`. -/
theorem irwriDualNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriDualNext Dtt L0 P bStar dStar α μ m w =
      alDualUpdate Dtt L0 bStar μ w (irwriModelNext Dtt L0 P bStar dStar α μ m w)
        (irwriWavefield Dtt L0 P bStar dStar μ m w) := by rfl

/-- Multiplier-oriented AL data-space Schur primal multiplier update. -/
noncomputable def moalmMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ * (dataSchurMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
    (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar +
      μ⁻¹ • (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin w)

/-- Definitional unfolding of `moalmMultiplier`. -/
theorem moalmMultiplier_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmMultiplier Dtt L0 P bStar dStar μ m w =
      ((waveMatrix Dtt L0 m)⁻¹ᵀ * Pᵀ *
        (dataSchurMatrix P (waveMatrix Dtt L0 m) μ)⁻¹).toEuclideanLin
        (dStar - (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin bStar +
          μ⁻¹ • (P * (waveMatrix Dtt L0 m)⁻¹).toEuclideanLin w) := by rfl

/-- Multiplier-oriented AL forward wavefield update
$u^+ = A(m)^{-1} (b^* + \mu^{-1} \lambda^+ - \mu^{-1} w)$. -/
noncomputable def moalmWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
    (bStar + μ⁻¹ • moalmMultiplier Dtt L0 P bStar dStar μ m w - μ⁻¹ • w)

/-- Definitional unfolding of `moalmWavefield`. -/
theorem moalmWavefield_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmWavefield Dtt L0 P bStar dStar μ m w =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
        (bStar + μ⁻¹ • moalmMultiplier Dtt L0 P bStar dStar μ m w - μ⁻¹ • w) := by rfl

/-- Multiplier-oriented AL model update with step length `α`. -/
noncomputable def moalmModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ X :=
  fwiModelUpdate Dtt α m (moalmWavefield Dtt L0 P bStar dStar μ m w)
    (moalmMultiplier Dtt L0 P bStar dStar μ m w)

/-- Definitional unfolding of `moalmModelNext`. -/
theorem moalmModelNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmModelNext Dtt L0 P bStar dStar α μ m w =
      fwiModelUpdate Dtt α m (moalmWavefield Dtt L0 P bStar dStar μ m w)
        (moalmMultiplier Dtt L0 P bStar dStar μ m w) := by rfl

/-- Multiplier-oriented AL prior-multiplier dual update. -/
noncomputable def moalmDualNext (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ (X × T) :=
  alDualUpdate Dtt L0 bStar μ w (moalmModelNext Dtt L0 P bStar dStar α μ m w)
    (moalmWavefield Dtt L0 P bStar dStar μ m w)

/-- Definitional unfolding of `moalmDualNext`. -/
theorem moalmDualNext_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (α μ : ℝ)
    (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmDualNext Dtt L0 P bStar dStar α μ m w =
      alDualUpdate Dtt L0 bStar μ w (moalmModelNext Dtt L0 P bStar dStar α μ m w)
        (moalmWavefield Dtt L0 P bStar dStar μ m w) := by rfl

/-- **Extended-source reduction of `irwriWavefield` to `wmiWavefield`** for `μ ≠ 0`. -/
theorem irwriWavefield_eq_wmiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriWavefield Dtt L0 P bStar dStar μ m w =
      wmiWavefield Dtt L0 P (alExtendedSource bStar w μ) dStar μ m := by
  rw [irwriWavefield_def, wmiWavefield_def, alExtendedSource_def]
  congr 1
  rw [map_sub, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]; abel

/-- **Extended-source reduction of `irwriMultiplier` to `wmiMultiplier`** for `μ ≠ 0`. -/
theorem irwriMultiplier_eq_wmiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriMultiplier Dtt L0 P bStar dStar μ m w =
      wmiMultiplier Dtt L0 P (alExtendedSource bStar w μ) dStar μ m := by
  rw [irwriMultiplier_def, wmiMultiplier_def,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ m w]
  simp only [alExtendedSource_def, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]; abel

/-- **Extended-source reduction of `irwriModelNext` to `wmiModelNext`** for `μ ≠ 0`. -/
theorem irwriModelNext_eq_wmiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    irwriModelNext Dtt L0 P bStar dStar α μ m w =
      wmiModelNext Dtt L0 P (alExtendedSource bStar w μ) dStar α μ m := by
  rw [irwriModelNext_def, wmiModelNext_def,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ m w,
    irwriMultiplier_eq_wmiMultiplier Dtt L0 P bStar dStar hμ m w]

/-- **Extended-source reduction of `moalmMultiplier` to `mwiMultiplier`**. -/
theorem moalmMultiplier_eq_mwiMultiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmMultiplier Dtt L0 P bStar dStar μ m w =
      mwiMultiplier Dtt L0 P (alExtendedSource bStar w μ) dStar μ m := by
  rw [moalmMultiplier_def, mwiMultiplier_def, alExtendedSource_def]
  congr 1
  rw [map_sub, map_smul]; abel

/-- **Extended-source reduction of `moalmWavefield` to `mwiWavefield`**. -/
theorem moalmWavefield_eq_mwiWavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmWavefield Dtt L0 P bStar dStar μ m w =
      mwiWavefield Dtt L0 P (alExtendedSource bStar w μ) dStar μ m := by
  rw [moalmWavefield_def, mwiWavefield_def, moalmMultiplier_eq_mwiMultiplier, alExtendedSource_def,
    add_sub_right_comm]

/-- **Extended-source reduction of `moalmModelNext` to `mwiModelNext`**. -/
theorem moalmModelNext_eq_mwiModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α μ : ℝ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmModelNext Dtt L0 P bStar dStar α μ m w =
      mwiModelNext Dtt L0 P (alExtendedSource bStar w μ) dStar α μ m := by
  rw [moalmModelNext_def, mwiModelNext_def, moalmWavefield_eq_mwiWavefield,
    moalmMultiplier_eq_mwiMultiplier]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `(irwriWavefield, moalmMultiplier)` solves
`IsAlSaddleSol`. -/
theorem isAlSaddleSol_irwriWavefield_moalmMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w
      (irwriWavefield Dtt L0 P bStar dStar μ m w)
      (moalmMultiplier Dtt L0 P bStar dStar μ m w) := by
  rw [isAlSaddleSol_iff_isPenaltySaddleSol,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w,
    moalmMultiplier_eq_mwiMultiplier]
  exact isPenaltySaddleSol_wmiWavefield_mwiMultiplier P (alExtendedSource bStar w μ) dStar hμ hA

/-- **Closed-form solution and uniqueness of `IsAlSaddleSol`** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem isAlSaddleSol_iff_eq_irwriWavefield_moalmMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsAlSaddleSol Dtt L0 P bStar dStar μ m w uPlus vPlus ↔
      uPlus = irwriWavefield Dtt L0 P bStar dStar μ m w ∧
        vPlus = moalmMultiplier Dtt L0 P bStar dStar μ m w := by
  rw [isAlSaddleSol_iff_isPenaltySaddleSol,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w,
    moalmMultiplier_eq_mwiMultiplier]
  exact isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier P (alExtendedSource bStar w μ) dStar
    hμ hA uPlus vPlus

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `(irwriWavefield, moalmMultiplier)` is a
global saddle point of `alProximalLagrangian`. -/
theorem isSaddlePointOn_alProximalLagrangian_irwriWavefield_moalmMultiplier
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ}
    {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
      (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v)
      (irwriWavefield Dtt L0 P bStar dStar μ m w)
      (moalmMultiplier Dtt L0 P bStar dStar μ m w) :=
  (isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol Dtt L0 P bStar dStar hμ m w _ _).mpr
    (isAlSaddleSol_irwriWavefield_moalmMultiplier P bStar dStar hμ hA w)

/-- Global saddle-point characterization of `alProximalLagrangian` for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem isSaddlePointOn_alProximalLagrangian_iff_eq {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) uPlus vPlus ↔
      uPlus = irwriWavefield Dtt L0 P bStar dStar μ m w ∧
        vPlus = moalmMultiplier Dtt L0 P bStar dStar μ m w :=
  (isSaddlePointOn_alProximalLagrangian_iff_isAlSaddleSol Dtt L0 P bStar dStar hμ m w
    uPlus vPlus).trans
    (isAlSaddleSol_iff_eq_irwriWavefield_moalmMultiplier P bStar dStar hμ hA w uPlus vPlus)

omit [DecidableEq D] in
/-- **Unique global saddle point of `alProximalLagrangian`** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem existsUnique_isSaddlePointOn_alProximalLagrangian {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    ∃! uv : EuclideanSpace ℝ (X × T) × EuclideanSpace ℝ (X × T),
      IsSaddlePointOn Set.univ Set.univ
        (fun u v ↦ alProximalLagrangian Dtt L0 P bStar dStar μ m w u v) uv.1 uv.2 := by
  classical
  refine ⟨(irwriWavefield Dtt L0 P bStar dStar μ m w, moalmMultiplier Dtt L0 P bStar dStar μ m w),
    isSaddlePointOn_alProximalLagrangian_irwriWavefield_moalmMultiplier P bStar dStar hμ hA w, ?_⟩
  rintro ⟨u, v⟩ huv
  obtain ⟨rfl, rfl⟩ :=
    (isSaddlePointOn_alProximalLagrangian_iff_eq P bStar dStar hμ hA w u v).mp huv
  rfl

/-- **Exact primal-multiplier equivalence between IR-WRI and MOALM** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem irwriMultiplier_eq_moalmMultiplier {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    irwriMultiplier Dtt L0 P bStar dStar μ m w = moalmMultiplier Dtt L0 P bStar dStar μ m w := by
  rw [irwriMultiplier_eq_wmiMultiplier Dtt L0 P bStar dStar hμ.ne' m w,
    moalmMultiplier_eq_mwiMultiplier]
  exact wmiMultiplier_eq_mwiMultiplier P (alExtendedSource bStar w μ) dStar hμ hA

/-- **Exact wavefield equivalence between IR-WRI and MOALM** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem irwriWavefield_eq_moalmWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    irwriWavefield Dtt L0 P bStar dStar μ m w = moalmWavefield Dtt L0 P bStar dStar μ m w := by
  rw [irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w,
    moalmWavefield_eq_mwiWavefield]
  exact wmiWavefield_eq_mwiWavefield P (alExtendedSource bStar w μ) dStar hμ hA

/-- **Exact model-update equivalence between IR-WRI and MOALM** for `0 < μ`, invertible
`waveMatrix Dtt L0 m`, and arbitrary step length `α`. -/
theorem irwriModelNext_eq_moalmModelNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    irwriModelNext Dtt L0 P bStar dStar α μ m w =
      moalmModelNext Dtt L0 P bStar dStar α μ m w := by
  rw [irwriModelNext_eq_wmiModelNext Dtt L0 P bStar dStar α hμ.ne' m w,
    moalmModelNext_eq_mwiModelNext]
  exact wmiModelNext_eq_mwiModelNext P (alExtendedSource bStar w μ) dStar α hμ hA

/-- **Exact dual-update equivalence between IR-WRI and MOALM** for `0 < μ`, invertible
`waveMatrix Dtt L0 m`, and arbitrary step length `α`. -/
theorem irwriDualNext_eq_moalmDualNext {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α : ℝ) {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    irwriDualNext Dtt L0 P bStar dStar α μ m w =
      moalmDualNext Dtt L0 P bStar dStar α μ m w := by
  rw [irwriDualNext_def, moalmDualNext_def,
    irwriModelNext_eq_moalmModelNext P bStar dStar α hμ hA w,
    irwriWavefield_eq_moalmWavefield P bStar dStar hμ hA w]

/-- **Three-source wavefield decomposition of `moalmWavefield`** into the primary physical source
wavefield $A(m)^{-1} b^*$, the secondary low-order scattering wavefield
$\mu^{-1} A(m)^{-1} \lambda^+$, and the tertiary high-order scattering correction
$-\mu^{-1} A(m)^{-1} w$. -/
theorem moalmWavefield_eq_three_source (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    moalmWavefield Dtt L0 P bStar dStar μ m w =
      (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin bStar +
        μ⁻¹ • (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin
          (moalmMultiplier Dtt L0 P bStar dStar μ m w) -
        μ⁻¹ • (waveMatrix Dtt L0 m)⁻¹.toEuclideanLin w := by
  rw [moalmWavefield_def, map_sub, map_add, map_smul, map_smul]

/-- With zero prior multiplier (`w = 0`), `irwriWavefield` reduces to `wmiWavefield`. -/
@[simp, grind =] theorem irwriWavefield_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    irwriWavefield Dtt L0 P bStar dStar μ m 0 = wmiWavefield Dtt L0 P bStar dStar μ m := by
  rw [irwriWavefield_def, wmiWavefield_def, map_zero, sub_zero]

/-- With zero prior multiplier (`w = 0`), `irwriMultiplier` reduces to `wmiMultiplier`. -/
@[simp, grind =] theorem irwriMultiplier_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    irwriMultiplier Dtt L0 P bStar dStar μ m 0 = wmiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [irwriMultiplier_def, wmiMultiplier_def, irwriWavefield_zero_prior, zero_add]

/-- With zero prior multiplier (`w = 0`), `irwriModelNext` reduces to `wmiModelNext`. -/
@[simp, grind =] theorem irwriModelNext_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α μ : ℝ) (m : EuclideanSpace ℝ X) :
    irwriModelNext Dtt L0 P bStar dStar α μ m 0 = wmiModelNext Dtt L0 P bStar dStar α μ m := by
  rw [irwriModelNext_def, wmiModelNext_def, irwriWavefield_zero_prior, irwriMultiplier_zero_prior]

/-- With zero prior multiplier (`w = 0`), `moalmMultiplier` reduces to `mwiMultiplier`. -/
@[simp, grind =] theorem moalmMultiplier_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    moalmMultiplier Dtt L0 P bStar dStar μ m 0 = mwiMultiplier Dtt L0 P bStar dStar μ m := by
  rw [moalmMultiplier_eq_mwiMultiplier, alExtendedSource_zero_prior]

/-- With zero prior multiplier (`w = 0`), `moalmWavefield` reduces to `mwiWavefield`. -/
@[simp, grind =] theorem moalmWavefield_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m : EuclideanSpace ℝ X) :
    moalmWavefield Dtt L0 P bStar dStar μ m 0 = mwiWavefield Dtt L0 P bStar dStar μ m := by
  rw [moalmWavefield_eq_mwiWavefield, alExtendedSource_zero_prior]

/-- With zero prior multiplier (`w = 0`), `moalmModelNext` reduces to `mwiModelNext`. -/
@[simp, grind =] theorem moalmModelNext_zero_prior (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (α μ : ℝ) (m : EuclideanSpace ℝ X) :
    moalmModelNext Dtt L0 P bStar dStar α μ m 0 = mwiModelNext Dtt L0 P bStar dStar α μ m := by
  rw [moalmModelNext_eq_mwiModelNext, alExtendedSource_zero_prior]

end AlSaddleAndIterations

/-! ### 4. ADMM / IR-WRI Alternating Characterization and Statement Discrepancy -/

section AdmmIrwriDefs

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Repaired ADMM model-update objective for `augmentedLagrangian` at the updated wavefield `uPlus`:
$\mathcal{J}_{\mathrm{ADMM}}(m') = \frac{\mu}{2}\|A(m') u^+ - b^*\|_2^2 +
\langle w, A(m') u^+ - b^* \rangle$. -/
noncomputable def irwriAdmmModelObj (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w uPlus : EuclideanSpace ℝ (X × T)) (μ : ℝ) (m' : EuclideanSpace ℝ X) : ℝ :=
  (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2 +
    ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar⟫_ℝ

/-- Definitional unfolding of `irwriAdmmModelObj`. -/
theorem irwriAdmmModelObj_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w uPlus : EuclideanSpace ℝ (X × T)) (μ : ℝ) (m' : EuclideanSpace ℝ X) :
    irwriAdmmModelObj Dtt L0 bStar w uPlus μ m' =
      (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2 +
        ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar⟫_ℝ := by rfl

/-- Exact decomposition of `augmentedLagrangian` at `(m', uPlus, w)` into the `m'`-independent data
misfit plus `irwriAdmmModelObj`. -/
theorem augmentedLagrangian_eq_add_irwriAdmmModelObj (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (μ : ℝ) (m' : EuclideanSpace ℝ X) (uPlus w : EuclideanSpace ℝ (X × T)) :
    augmentedLagrangian Dtt L0 P bStar dStar μ m' uPlus w =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin uPlus - dStar‖ ^ 2 +
        irwriAdmmModelObj Dtt L0 bStar w uPlus μ m' := by
  rw [augmentedLagrangian_def, irwriAdmmModelObj_def]; ring

/-- Completing-the-square reduction of `irwriAdmmModelObj` to the extended-source wave-equation
residual norm for `μ ≠ 0`. -/
theorem irwriAdmmModelObj_eq_extended_source_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w uPlus : EuclideanSpace ℝ (X × T)) {μ : ℝ} (hμ : μ ≠ 0) (m' : EuclideanSpace ℝ X) :
    irwriAdmmModelObj Dtt L0 bStar w uPlus μ m' =
      (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - alExtendedSource bStar w μ‖ ^ 2 -
        (1 / (2 * μ)) * ‖w‖ ^ 2 := by
  let r := (waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar
  rw [irwriAdmmModelObj_def, alExtendedSource_def]
  have hr : (waveMatrix Dtt L0 m').toEuclideanLin uPlus - (bStar - μ⁻¹ • w) = r + μ⁻¹ • w := by
    dsimp [r]; abel
  change (μ / 2) * ‖r‖ ^ 2 + ⟪w, r⟫_ℝ =
    (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - (bStar - μ⁻¹ • w)‖ ^ 2 -
      (1 / (2 * μ)) * ‖w‖ ^ 2
  rw [hr, norm_add_sq_real r (μ⁻¹ • w), inner_smul_right, real_inner_comm r w, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hμ]; ring

/-- Alternating Direction Method of Multipliers (ADMM) / IR-WRI step `(uPlus, mPlus, wPlus)` on
`augmentedLagrangian`: minimize over `u`, then minimize `irwriAdmmModelObj` over `m'`, and update
the dual multiplier via `alDualUpdate`. -/
def IsAdmmIrwriStep (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w uPlus : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) (wPlus : EuclideanSpace ℝ (X × T)) : Prop :=
  (∀ u, augmentedLagrangian Dtt L0 P bStar dStar μ m uPlus w ≤
      augmentedLagrangian Dtt L0 P bStar dStar μ m u w) ∧
    (∀ m', irwriAdmmModelObj Dtt L0 bStar w uPlus μ mPlus ≤
      irwriAdmmModelObj Dtt L0 bStar w uPlus μ m') ∧
    wPlus = alDualUpdate Dtt L0 bStar μ w mPlus uPlus

/-- Definitional unfolding of `IsAdmmIrwriStep`. -/
theorem isAdmmIrwriStep_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) (μ : ℝ)
    (m : EuclideanSpace ℝ X) (w uPlus : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) (wPlus : EuclideanSpace ℝ (X × T)) :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w uPlus mPlus wPlus =
      ((∀ u, augmentedLagrangian Dtt L0 P bStar dStar μ m uPlus w ≤
          augmentedLagrangian Dtt L0 P bStar dStar μ m u w) ∧
        (∀ m', irwriAdmmModelObj Dtt L0 bStar w uPlus μ mPlus ≤
          irwriAdmmModelObj Dtt L0 bStar w uPlus μ m') ∧
        wPlus = alDualUpdate Dtt L0 bStar μ w mPlus uPlus) := by rfl

/-- Equivalence characterization of `IsAdmmIrwriStep`. -/
@[simp, grind =] theorem isAdmmIrwriStep_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {μ : ℝ} {m : EuclideanSpace ℝ X} {w uPlus : EuclideanSpace ℝ (X × T)}
    {mPlus : EuclideanSpace ℝ X} {wPlus : EuclideanSpace ℝ (X × T)} :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w uPlus mPlus wPlus ↔
      (∀ u, augmentedLagrangian Dtt L0 P bStar dStar μ m uPlus w ≤
          augmentedLagrangian Dtt L0 P bStar dStar μ m u w) ∧
        (∀ m', irwriAdmmModelObj Dtt L0 bStar w uPlus μ mPlus ≤
          irwriAdmmModelObj Dtt L0 bStar w uPlus μ m') ∧
        wPlus = alDualUpdate Dtt L0 bStar μ w mPlus uPlus := Iff.rfl

/-- Exact reduction of `IsAdmmIrwriStep` (for `μ ≠ 0`) to `IsWriStep` with `alExtendedSource` plus
`alDualUpdate`. -/
theorem isAdmmIrwriStep_iff_isWriStep (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m : EuclideanSpace ℝ X) (w uPlus : EuclideanSpace ℝ (X × T))
    (mPlus : EuclideanSpace ℝ X) (wPlus : EuclideanSpace ℝ (X × T)) :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w uPlus mPlus wPlus ↔
      IsWriStep Dtt L0 P (alExtendedSource bStar w μ) dStar μ m uPlus mPlus ∧
        wPlus = alDualUpdate Dtt L0 bStar μ w mPlus uPlus := by
  rw [isAdmmIrwriStep_iff, isWriStep_iff, ← and_assoc]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · refine forall_congr' fun u ↦ ?_
    rw [augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ m uPlus w,
      augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ m u w,
      sub_le_sub_iff_right]
  · refine forall_congr' fun m' ↦ ?_
    rw [irwriAdmmModelObj_eq_extended_source_sub Dtt L0 bStar w uPlus hμ mPlus,
      irwriAdmmModelObj_eq_extended_source_sub Dtt L0 bStar w uPlus hμ m', sub_le_sub_iff_right]

/-- Literal printed model-update objective with an un-updated wavefield `u` in the inner-product
term: $\frac{\mu}{2}\|A(m') u^+ - b^*\|_2^2 + \langle w, A(m') u - b^* \rangle$. -/
noncomputable def irwriPrintedModelObj (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w u uPlus : EuclideanSpace ℝ (X × T)) (μ : ℝ) (m' : EuclideanSpace ℝ X) : ℝ :=
  (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2 +
    ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin u - bStar⟫_ℝ

/-- Definitional unfolding of `irwriPrintedModelObj`. -/
theorem irwriPrintedModelObj_def (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w u uPlus : EuclideanSpace ℝ (X × T)) (μ : ℝ) (m' : EuclideanSpace ℝ X) :
    irwriPrintedModelObj Dtt L0 bStar w u uPlus μ m' =
      (μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uPlus - bStar‖ ^ 2 +
        ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin u - bStar⟫_ℝ := by rfl

/-- When `u = uPlus`, `irwriPrintedModelObj` agrees with `irwriAdmmModelObj`. -/
@[simp, grind =] theorem irwriPrintedModelObj_same_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (bStar w uPlus : EuclideanSpace ℝ (X × T)) (μ : ℝ) (m' : EuclideanSpace ℝ X) :
    irwriPrintedModelObj Dtt L0 bStar w uPlus uPlus μ m' =
      irwriAdmmModelObj Dtt L0 bStar w uPlus μ m' := by rfl

end AdmmIrwriDefs

section AdmmIrwriEquivalence

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- For `0 < μ` and invertible `waveMatrix Dtt L0 m`, `irwriWavefield` globally minimizes
`u ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u w`. -/
theorem isLeast_augmentedLagrangian_wavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    IsLeast (Set.range fun u ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m u w)
      (augmentedLagrangian Dtt L0 P bStar dStar μ m
        (irwriWavefield Dtt L0 P bStar dStar μ m w) w) := by
  refine ⟨⟨irwriWavefield Dtt L0 P bStar dStar μ m w, rfl⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m _ w,
    augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m u w,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w, sub_le_sub_iff_right]
  exact (isLeast_penaltyObjective_wavefield P (alExtendedSource bStar w μ) dStar hμ hA).2 ⟨u, rfl⟩

/-- **Unique minimizer of the IR-WRI wavefield subproblem** for `0 < μ` and invertible
`waveMatrix Dtt L0 m`. -/
theorem forall_augmentedLagrangian_le_iff_eq_irwriWavefield {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w uPlus : EuclideanSpace ℝ (X × T)) :
    (∀ u, augmentedLagrangian Dtt L0 P bStar dStar μ m uPlus w ≤
        augmentedLagrangian Dtt L0 P bStar dStar μ m u w) ↔
      uPlus = irwriWavefield Dtt L0 P bStar dStar μ m w := by
  have hcongr : (∀ u, augmentedLagrangian Dtt L0 P bStar dStar μ m uPlus w ≤
      augmentedLagrangian Dtt L0 P bStar dStar μ m u w) ↔
      ∀ u, penaltyObjective Dtt L0 P (alExtendedSource bStar w μ) dStar μ m uPlus ≤
        penaltyObjective Dtt L0 P (alExtendedSource bStar w μ) dStar μ m u :=
    forall_congr' fun u ↦ by
      rw [augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m uPlus w,
        augmentedLagrangian_eq_penaltyObjective_sub Dtt L0 P bStar dStar hμ.ne' m u w,
        sub_le_sub_iff_right]
  rw [hcongr,
    forall_penaltyObjective_le_iff_eq_wmiWavefield P (alExtendedSource bStar w μ) dStar hμ hA uPlus,
    irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w]

/-- Exact spatial quadratic excess of `irwriAdmmModelObj` around
`irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w` for `μ ≠ 0`. -/
theorem irwriAdmmModelObj_sub_irwriModelNext (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} (hμ : μ ≠ 0) (m m' : EuclideanSpace ℝ X) (w : EuclideanSpace ℝ (X × T)) :
    let u0 := irwriWavefield Dtt L0 P bStar dStar μ m w
    let m0 := irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w
    irwriAdmmModelObj Dtt L0 bStar w u0 μ m' - irwriAdmmModelObj Dtt L0 bStar w u0 μ m0 =
      (μ / 2) * ∑ x : X, (m' x - m0 x) ^ 2 *
        timeInner (Dtt.toEuclideanLin u0) (Dtt.toEuclideanLin u0) x := by
  intro u0 m0
  let bExt := alExtendedSource bStar w μ
  have hm0 : m0 = fwiModelUpdate Dtt 1 m u0 ((waveMatrix Dtt L0 m).toEuclideanLin u0 - bExt) := by
    dsimp [m0, u0, bExt]
    rw [irwriModelNext_eq_wmiModelNext Dtt L0 P bStar dStar μ⁻¹ hμ m w, wmiModelNext_def,
      wmiMultiplier_def, irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ m w,
      fwiModelUpdate_smul_multiplier, inv_mul_cancel₀ hμ]
  rw [irwriAdmmModelObj_eq_extended_source_sub Dtt L0 bStar w u0 hμ m',
    irwriAdmmModelObj_eq_extended_source_sub Dtt L0 bStar w u0 hμ m0]
  have hid := norm_waveMatrix_sub_sq_eq_fwiModelUpdate_add Dtt L0 bExt m m' u0
  dsimp only at hid
  rw [← hm0] at hid
  change ((μ / 2) * ‖(waveMatrix Dtt L0 m').toEuclideanLin u0 - bExt‖ ^ 2 -
      (1 / (2 * μ)) * ‖w‖ ^ 2) -
    ((μ / 2) * ‖(waveMatrix Dtt L0 m0).toEuclideanLin u0 - bExt‖ ^ 2 -
      (1 / (2 * μ)) * ‖w‖ ^ 2) =
    (μ / 2) * ∑ x : X, (m' x - m0 x) ^ 2 *
      timeInner (Dtt.toEuclideanLin u0) (Dtt.toEuclideanLin u0) x
  rw [hid]; ring

/-- **Unconditional validity of the ADMM / IR-WRI step** for `0 < μ` and invertible
`waveMatrix Dtt L0 m` (including at unilluminated spatial grid points). -/
theorem isAdmmIrwriStep_irwriWavefield_irwriModelNext_irwriDualNext
    {Dtt L0 : Matrix (X × T) (X × T) ℝ} (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) {μ : ℝ}
    {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    (w : EuclideanSpace ℝ (X × T)) :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w
      (irwriWavefield Dtt L0 P bStar dStar μ m w)
      (irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w)
      (irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w) := by
  rw [isAdmmIrwriStep_iff_isWriStep Dtt L0 P bStar dStar hμ.ne' m w, irwriDualNext_def]
  refine ⟨?_, rfl⟩
  rw [irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w,
    irwriModelNext_eq_wmiModelNext Dtt L0 P bStar dStar μ⁻¹ hμ.ne' m w]
  exact isWriStep_wmiWavefield_wmiModelNext P (alExtendedSource bStar w μ) dStar hμ hA

/-- **Exact characterization of ADMM / IR-WRI under positive temporal illumination**. -/
theorem isAdmmIrwriStep_iff_eq_irwri {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    {w : EuclideanSpace ℝ (X × T)}
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w))
        (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w)) x)
    (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (wPlus : EuclideanSpace ℝ (X × T)) :
    IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w uPlus mPlus wPlus ↔
      uPlus = irwriWavefield Dtt L0 P bStar dStar μ m w ∧
        mPlus = irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
        wPlus = irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w := by
  rw [isAdmmIrwriStep_iff_isWriStep Dtt L0 P bStar dStar hμ.ne' m w]
  have hillum' : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin
          (wmiWavefield Dtt L0 P (alExtendedSource bStar w μ) dStar μ m))
        (Dtt.toEuclideanLin (wmiWavefield Dtt L0 P (alExtendedSource bStar w μ) dStar μ m)) x := by
    rwa [← irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w]
  rw [isWriStep_iff_eq_wmiWavefield_wmiModelNext P (alExtendedSource bStar w μ) dStar hμ hA
    hillum' uPlus mPlus,
    ← irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar hμ.ne' m w,
    ← irwriModelNext_eq_wmiModelNext Dtt L0 P bStar dStar μ⁻¹ hμ.ne' m w, irwriDualNext_def]
  exact ⟨fun ⟨⟨hu, hm⟩, hw⟩ ↦ ⟨hu, hm, by rw [hw, ← hu, ← hm]⟩,
    fun ⟨hu, hm, hw⟩ ↦ ⟨⟨hu, hm⟩, by rw [hw, hu, hm]⟩⟩

/-- **Three-way equivalence of ADMM on `augmentedLagrangian`, IR-WRI, and MOALM at
$\alpha = \mu^{-1}$** under strictly positive temporal illumination energy. -/
theorem isAdmmIrwriStep_tfae {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {μ : ℝ} {m : EuclideanSpace ℝ X} (hμ : 0 < μ) (hA : IsUnit (waveMatrix Dtt L0 m))
    {w : EuclideanSpace ℝ (X × T)}
    (hillum : ∀ x : X,
      0 < timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w))
        (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar μ m w)) x)
    (uPlus : EuclideanSpace ℝ (X × T)) (mPlus : EuclideanSpace ℝ X)
    (wPlus : EuclideanSpace ℝ (X × T)) :
    List.TFAE [
      IsAdmmIrwriStep Dtt L0 P bStar dStar μ m w uPlus mPlus wPlus,
      uPlus = irwriWavefield Dtt L0 P bStar dStar μ m w ∧
        mPlus = irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
        wPlus = irwriDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w,
      uPlus = moalmWavefield Dtt L0 P bStar dStar μ m w ∧
        mPlus = moalmModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w ∧
        wPlus = moalmDualNext Dtt L0 P bStar dStar μ⁻¹ μ m w] := by
  tfae_have 1 ↔ 2 := isAdmmIrwriStep_iff_eq_irwri P bStar dStar hμ hA hillum uPlus mPlus wPlus
  tfae_have 2 ↔ 3 := by
    rw [irwriWavefield_eq_moalmWavefield P bStar dStar hμ hA w,
      irwriModelNext_eq_moalmModelNext P bStar dStar μ⁻¹ hμ hA w,
      irwriDualNext_eq_moalmDualNext P bStar dStar μ⁻¹ hμ hA w]
  tfae_finish

end AdmmIrwriEquivalence

section CausalIrwriDiscrepancy

/-- **Concrete causal 1D acoustic wave counterexample witnessing the discrepancy between
`irwriPrintedModelObj` and ADMM on `augmentedLagrangian`**: on the 2-grid-point, 2-time-step
heterogeneous causal wave benchmark with sparse 1-receiver sampling, there exist strictly positive
heterogeneous `m`, nonzero `u` and `w`, physical source `bStar`, data `dStar`, penalty `μ > 0`, and
`mTypo` such that `mAdmm := irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w` is the strict unique
global minimizer of `m' ↦ augmentedLagrangian Dtt L0 P bStar dStar μ m' uPlus w` (and
`irwriAdmmModelObj`), whereas `mTypo` is the strict unique global minimizer of
`irwriPrintedModelObj Dtt L0 bStar w u uPlus μ` and `mTypo ≠ mAdmm`. -/
theorem exists_printed_irwri_m_subproblem_discrepancy :
    let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
    let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
    let P := receiverSamplingMatrix (T := Fin 2) (fun _ : Fin 1 ↦ (0 : Fin 2))
    ∃ (m mTypo : EuclideanSpace ℝ (Fin 2)) (bStar u w : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (dStar : EuclideanSpace ℝ (Fin 1 × Fin 2)) (μ : ℝ),
      let uPlus := irwriWavefield Dtt L0 P bStar dStar μ m w
      let mAdmm := irwriModelNext Dtt L0 P bStar dStar μ⁻¹ μ m w
      0 < μ ∧ m 0 ≠ m 1 ∧ (∀ x, 0 < m x) ∧ u ≠ 0 ∧ w ≠ 0 ∧ IsUnit (waveMatrix Dtt L0 m) ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) ∧
        (∀ m', m' ≠ mAdmm →
          augmentedLagrangian Dtt L0 P bStar dStar μ mAdmm uPlus w <
            augmentedLagrangian Dtt L0 P bStar dStar μ m' uPlus w) ∧
        (∀ m', m' ≠ mAdmm →
          irwriAdmmModelObj Dtt L0 bStar w uPlus μ mAdmm <
            irwriAdmmModelObj Dtt L0 bStar w uPlus μ m') ∧
        (∀ m', m' ≠ mTypo →
          irwriPrintedModelObj Dtt L0 bStar w u uPlus μ mTypo <
            irwriPrintedModelObj Dtt L0 bStar w u uPlus μ m') ∧
        mTypo ≠ mAdmm ∧
        irwriPrintedModelObj Dtt L0 bStar w u uPlus μ mTypo <
          irwriPrintedModelObj Dtt L0 bStar w u uPlus μ mAdmm := by
  intro Dtt L0 P
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let uTarget : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt.2 = 0 then 1 else 0
  let u : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt = (1, 0) then 1 else 0
  let w : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt = (0, 0) then 1 else 0
  let A := waveMatrix Dtt L0 m
  have hm_pos : ∀ x : Fin 2, 0 < m x := fun x ↦ by fin_cases x <;> norm_num [m]
  have hUnitC : IsUnit (causalWaveMatrix 2 2 1 1 m) :=
    isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one fun x ↦ (hm_pos x).le
  have hUnitA : IsUnit A := by rwa [causalWaveMatrix_def, acousticWaveMatrix_def] at hUnitC
  let bStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := A.toEuclideanLin uTarget + w
  let dStar : EuclideanSpace ℝ (Fin 1 × Fin 2) := P.toEuclideanLin uTarget
  let mTypo : EuclideanSpace ℝ (Fin 2) := fwiModelUpdate Dtt 1 m uTarget (-w)
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h1 : u (1, 0) = 1 := by simp [u]
    have h0 : u (1, 0) = 0 := by simp [h]
    linarith
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h1 : w (0, 0) = 1 := by simp [w]
    have h0 : w (0, 0) = 0 := by simp [h]
    linarith
  have hbExt : alExtendedSource bStar w 1 = A.toEuclideanLin uTarget := by
    rw [alExtendedSource_def, inv_one, one_smul]; dsimp [bStar]; abel
  have hsaddle : IsPenaltySaddleSol Dtt L0 P (alExtendedSource bStar w 1) dStar 1 m uTarget 0 := by
    rw [isPenaltySaddleSol_iff, hbExt]; simp [A, dStar]
  obtain ⟨huTarget, hv0⟩ := (isPenaltySaddleSol_iff_eq_wmiWavefield_mwiMultiplier P
    (alExtendedSource bStar w 1) dStar zero_lt_one hUnitA uTarget 0).mp hsaddle
  have huPlus_eq : irwriWavefield Dtt L0 P bStar dStar 1 m w = uTarget := by
    rw [irwriWavefield_eq_wmiWavefield Dtt L0 P bStar dStar one_ne_zero m w]; exact huTarget.symm
  have hmAdmm_eq : irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w = m := by
    rw [irwriModelNext_def, huPlus_eq, irwriMultiplier_eq_moalmMultiplier P bStar dStar
      zero_lt_one hUnitA w, moalmMultiplier_eq_mwiMultiplier, ← hv0, fwiModelUpdate_zero_multiplier]
  have hillum_t : ∀ x : Fin 2,
      0 < timeInner (Dtt.toEuclideanLin uTarget) (Dtt.toEuclideanLin uTarget) x := fun x ↦ by
    rw [timeInner_self_pos_iff]; refine ⟨0, ?_⟩
    have hval : Dtt.toEuclideanLin uTarget (x, 0) = 1 := by
      simp [Dtt, uTarget, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hval]; exact one_ne_zero
  have hsum_pos : ∀ {m₁ m₂ : EuclideanSpace ℝ (Fin 2)}, m₁ ≠ m₂ →
      0 < ∑ x : Fin 2, (m₁ x - m₂ x) ^ 2 *
        timeInner (Dtt.toEuclideanLin uTarget) (Dtt.toEuclideanLin uTarget) x := by
    intro m₁ m₂ hne
    have hex : ∃ x : Fin 2, m₁ x ≠ m₂ x := by
      by_contra hall; push Not at hall; exact hne (by ext x; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (sq_nonneg _) (hillum_t x).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos ?_ (hillum_t x₀)⟩
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hx₀)
  have hadmm_strict : ∀ m', m' ≠ irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w →
      irwriAdmmModelObj Dtt L0 bStar w (irwriWavefield Dtt L0 P bStar dStar 1 m w) 1
        (irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w) <
      irwriAdmmModelObj Dtt L0 bStar w (irwriWavefield Dtt L0 P bStar dStar 1 m w) 1 m' := by
    intro m' hne
    have hexcess := irwriAdmmModelObj_sub_irwriModelNext Dtt L0 P bStar dStar one_ne_zero m m' w
    dsimp only at hexcess
    have hpos : 0 < (1 / 2 : ℝ) * ∑ x : Fin 2,
        (m' x - (irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w) x) ^ 2 *
          timeInner (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar 1 m w))
            (Dtt.toEuclideanLin (irwriWavefield Dtt L0 P bStar dStar 1 m w)) x := by
      rw [huPlus_eq]; exact mul_pos (by norm_num) (hsum_pos hne)
    linarith
  have haug_strict : ∀ m', m' ≠ irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w →
      augmentedLagrangian Dtt L0 P bStar dStar 1 (irwriModelNext Dtt L0 P bStar dStar 1⁻¹ 1 m w)
        (irwriWavefield Dtt L0 P bStar dStar 1 m w) w <
      augmentedLagrangian Dtt L0 P bStar dStar 1 m'
        (irwriWavefield Dtt L0 P bStar dStar 1 m w) w := by
    intro m' hne
    rw [augmentedLagrangian_eq_add_irwriAdmmModelObj, augmentedLagrangian_eq_add_irwriAdmmModelObj]
    linarith [hadmm_strict m' hne]
  have hw_orth : ∀ m' : EuclideanSpace ℝ (Fin 2),
      ⟪w, (waveMatrix Dtt L0 m').toEuclideanLin u - bStar⟫_ℝ =
        ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ := by
    intro m'
    have hsub : (waveMatrix Dtt L0 m').toEuclideanLin u - bStar =
        ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) +
          spaceMul (m' - m) (Dtt.toEuclideanLin u) := by
      rw [← waveMatrix_toEuclideanLin_sub]; abel
    rw [hsub, inner_add_right, inner_spaceMul_right]
    have hti0 : timeInner w (Dtt.toEuclideanLin u) = 0 := by
      ext x; rw [timeInner_apply]; fin_cases x
      · have hdu : ∀ t : Fin 2, Dtt.toEuclideanLin u (0, t) = 0 := fun t ↦ by
          fin_cases t <;> simp [Dtt, u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        simp [hdu]
      · have hw1 : ∀ t : Fin 2, w (1, t) = 0 := fun t ↦ by fin_cases t <;> simp [w]
        simp [hw1]
    rw [hti0, inner_zero_left, add_zero]
  have hprinted_strict : ∀ m', m' ≠ mTypo →
      irwriPrintedModelObj Dtt L0 bStar w u uTarget 1 mTypo <
        irwriPrintedModelObj Dtt L0 bStar w u uTarget 1 m' := by
    intro m' hne
    rw [irwriPrintedModelObj_def, irwriPrintedModelObj_def, hw_orth m', hw_orth mTypo]
    have hr : (waveMatrix Dtt L0 m).toEuclideanLin uTarget - bStar = -w := by
      dsimp [A, bStar]; abel
    have hid := norm_waveMatrix_sub_sq_eq_fwiModelUpdate_add Dtt L0 bStar m m' uTarget
    dsimp only at hid
    rw [hr] at hid
    change (1 / 2 : ℝ) * ‖(waveMatrix Dtt L0 mTypo).toEuclideanLin uTarget - bStar‖ ^ 2 +
        ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ <
      (1 / 2 : ℝ) * ‖(waveMatrix Dtt L0 m').toEuclideanLin uTarget - bStar‖ ^ 2 +
        ⟪w, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ
    have hpos := hsum_pos hne
    linarith
  have hmTypo_ne : mTypo ≠ m := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    dsimp [mTypo] at h0
    rw [fwiModelUpdate_apply, one_mul, sub_eq_self, div_eq_zero_iff] at h0
    have hnum : timeInner (-w) (Dtt.toEuclideanLin uTarget) 0 = -1 := by
      have hd0 : Dtt.toEuclideanLin uTarget (0, 0) = 1 := by
        simp [Dtt, uTarget, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [timeInner_apply, Fin.sum_univ_two, PiLp.neg_apply, PiLp.neg_apply, hd0]
      simp [w]
    rcases h0 with h0 | h0
    · linarith
    · exact (hillum_t 0).ne' h0
  refine ⟨m, mTypo, bStar, u, w, dStar, 1, zero_lt_one, by norm_num [m], hm_pos, hu_ne, hw_ne,
    hUnitA, by rwa [huPlus_eq], haug_strict, hadmm_strict, ?_, ?_, ?_⟩
  · intro m' hne; rw [huPlus_eq]; exact hprinted_strict m' hne
  · rw [hmAdmm_eq]; exact hmTypo_ne
  · rw [huPlus_eq, hmAdmm_eq]; exact hprinted_strict m hmTypo_ne.symm

end CausalIrwriDiscrepancy

end Papers.arxiv_2311_11010
