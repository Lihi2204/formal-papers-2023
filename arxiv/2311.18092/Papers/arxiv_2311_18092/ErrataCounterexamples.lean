module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2311_18092.Defs

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2311.18092v1`

This module constructs three rational counterexamples on the canonical carriers of `Defs.lean`
(`EuclideanSpace ℝ (Fin 1)`, `Matrix (Fin 1) (Fin 1) ℝ`, `matrixStdGaussian 1 1`,
`levelMeasure 1 1`, and `psiInterp`), verifying all standing hypotheses of the source statements
and isolating each of the three algebraic discrepancies in `arXiv:2311.18092v1` (`nflgscompxy.tex`).

## Main declarations

- `Papers.arxiv_2311_18092.unitFamily1`, `Papers.arxiv_2311_18092.unitFamily2`: canonical
  unit-norm vector families in `EuclideanSpace ℝ (Fin 1)`.
- `Papers.arxiv_2311_18092.phi02Prop2Printed`: unscaled literal expression for the two-level
  same-row residual omitting the factor `(s - 1)`.
- Counterexample 1 (sign of $\phi_{02}^{(r)}$): `standing_assumptions_cex1`,
  `psiInterp_cex1_eq_zero`, `hasDerivAt_psiInterp_cex1`, `deriv_psiInterp_cex1_eq_zero`,
  `printed_rhs_cex1_eq_neg_one`, `deriv_psiInterp_cex1_ne_printed_rhs`,
  `deriv_psiInterp_cex1_eq_repaired_rhs`.
- Counterexample 2 (normalization of $\gamma_{02}^{(r)}$): `standing_assumptions_cex2`,
  `psiInterp_cex2_eq_const`, `hasDerivAt_psiInterp_cex2`, `deriv_psiInterp_cex2_eq_zero`,
  `sum_gamma02Printed_cex2_eq_half`, `sum_gamma02Printed_cex2_ne_one`,
  `sum_gamma02_cex2_eq_one`, `printed_rhs_cex2_eq_neg_three_quarters`,
  `deriv_psiInterp_cex2_ne_printed_rhs`,
  `sign_repaired_unnormalized_rhs_cex2_eq_neg_quarter`,
  `deriv_psiInterp_cex2_ne_sign_repaired_unnormalized_rhs`,
  `deriv_psiInterp_cex2_eq_repaired_rhs`.
- Counterexample 3 (omitted $(s - 1)$ factor on $\phi_{02}^{(2)}$): `standing_assumptions_cex3`,
  `psiInterp_cex3_eq_zero`, `hasDerivAt_psiInterp_cex3`, `deriv_psiInterp_cex3_eq_zero`,
  `printed_prop2_rhs_cex3_eq_neg_half`, `deriv_psiInterp_cex3_ne_printed_prop2_rhs`,
  `neg_printed_prop2_rhs_cex3_eq_half`, `deriv_psiInterp_cex3_ne_neg_printed_prop2_rhs`,
  `deriv_psiInterp_cex3_eq_repaired_rhs`.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - `\label{eq:cpt8}` (line 1215), `\label{thm:thm1}` (line 1219), `\label{eq:lev2cpt8}`
    (line 2651), `\label{thm:thm2}` (line 2656), `\label{eq:thm3eq5}` (line 3434),
    `\label{thm:thm3}` (line 3401): sign of $\phi_{02}^{(r)}$ in the $t$-derivative of $\psi$.
  - `\label{eq:genAanal19e1}` (line 645), `\label{eq:lev2genAanal19e}` (line 1618),
    `\label{eq:rthlev2genanal25}` (line 3112), `\label{eq:thm3eq4}` (line 3424): normalization of
    the same-row two-replica weight $\gamma_{02}^{(r)}$.
  - `\label{eq:lev2cpt8}` (line 2651), `\label{thm:thm2}` (line 2656): prefactor $(s - 1)$ on
    $\phi_{02}^{(2)}$.

## Formalization Notes

1. In `\label{eq:cpt8}`, and `\label{eq:thm3eq5}`, $\phi_{02}^{(r)}$ is
   written with a positive sign `+(s - 1)(1 - p_0) ...`; at $r = 1$, $l = 1$, $p = q = 0$,
   $m = [1, 1, 0]$, $\beta = 1$, $s = 2$, $t = 1/2$, $\psi$ vanishes identically (`deriv = 0`),
   whereas the printed right-hand side evaluates to `-1` (`deriv_psiInterp_cex1_ne_printed_rhs`)
   and the minus-sign form `phi02Term` evaluates to `0` (`deriv_psiInterp_cex1_eq_repaired_rhs`).
2. In `\label{eq:genAanal19e1}`, and
   `\label{eq:thm3eq4}`, $\gamma_{02}^{(r)}$ is written with $\gamma_0(i_1, i_2) \gamma_0(i_1, p_2)$
   (`gamma02Printed`); at $r = 1$, $l = 2$, $p = q = 0$, $m = [1, 1, 0]$, $\beta = 1$, $s = 2$,
   $t = 1/2$, `gamma02Printed` sums to `1/2` rather than `1`, $\psi(t) = \frac{1}{2}\log 8$ is
   constant in $t$ (`deriv = 0`), the printed right-hand side equals `-3/4`, the sign-adjusted
   unnormalized right-hand side equals `-1/4`, and the normalized `phi02Term` right-hand side
   equals `0`.
3. In `\label{eq:lev2cpt8}`, $\phi_{02}^{(2)}$ omits the factor $(s - 1)$ (`phi02Prop2Printed`); at
   $r = 2$, $l = 1$, $p = q = 0$, $m = [1, 1, 1, 0]$, $\beta = 1$, $s = 1$, $t = 1/2$, $\psi$
   vanishes identically (`deriv = 0`), whereas the unscaled expression gives `-1/2` (or `+1/2`
   with negated sign) and `phi02Term` gives `0`.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Witness families and unscaled residual functional -/

/-- One-element family in `EuclideanSpace ℝ (Fin 1)` mapping `0` to `EuclideanSpace.single 0 1`. -/
noncomputable abbrev unitFamily1 : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- Two-element constant family in `EuclideanSpace ℝ (Fin 1)` mapping both indices to
`EuclideanSpace.single 0 1`. -/
noncomputable abbrev unitFamily2 : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

/-- Unscaled literal expression for the same-row two-replica residual term omitting the `(s - 1)`
prefactor, retained for counterexample verification. -/
noncomputable def phi02Prop2Printed {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (1 - p 0) *
    expectOuter p q fun G U ↦
      ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ *
          (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ))

lemma phi02Prop2Printed_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02Prop2Printed x y p q mVec β s t =
      (1 - p 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ *
              (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

/-! ### 2. Private evaluation helpers for zero-variance levels and constant unit families -/

private noncomputable abbrev unitConst (I : Type*) : I → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

private lemma boltzmannWeight_eq {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    boltzmannWeight x y β t G U i₁ i₂ = Real.exp (β * bilinearProcess x y t G U i₁ i₂) := rfl

private lemma innerPartition_eq {I₁ I₂ : Type*} [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) :
    innerPartition x y β t G U i₁ = ∑ i₂ : I₂, boltzmannWeight x y β t G U i₁ i₂ := rfl

private lemma partitionZ_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    partitionZ x y β s t G U = ∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s := rfl

private lemma phiOp_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (k : ℕ) (hk : k < r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    phiOp x y p q mVec β s t k hk F G U =
      ∫ uk : LevelSample m n,
        ((zetaCascade x y p q mVec β s t k hk.le G
            (Function.update U ⟨k, Nat.lt_succ_of_lt hk⟩ uk)) ^
            (mVec (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (r + 1)).succ /
              mVec (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (r + 1)).castSucc) /
          zetaCascade x y p q mVec β s t (k + 1) hk G U) *
          F G (Function.update U ⟨k, Nat.lt_succ_of_lt hk⟩ uk)
        ∂(levelMeasure m n p q ⟨k, Nat.lt_succ_of_lt hk⟩) := rfl

private lemma phiChain_succ_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (a b : ℕ) (hb : b + 1 ≤ r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    phiChain x y p q mVec β s t a (b + 1) hb F =
      if a ≤ b then
        phiOp x y p q mVec β s t b hb
          (phiChain x y p q mVec β s t a b (Nat.le_of_succ_le hb) F)
      else F := rfl

private lemma gamma0_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    gamma0 x y β s t G U i₁ i₂ =
      ((innerPartition x y β t G U i₁) ^ s / partitionZ x y β s t G U) *
        (boltzmannWeight x y β t G U i₁ i₂ / innerPartition x y β t G U i₁) := rfl

private lemma gamma02Base_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02Base x y β s t G U i₁ i₂ p₂ =
      gamma0 x y β s t G U i₁ i₂ *
        (boltzmannWeight x y β t G U i₁ p₂ / innerPartition x y β t G U i₁) := rfl

private lemma gamma01_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ : I₂) :
    gamma01 x y p q mVec β s t G U i₁ i₂ =
      phiChain x y p q mVec β s t 0 r le_rfl (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂) G U := rfl

private lemma gamma02_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02 x y p q mVec β s t G U i₁ i₂ p₂ =
      phiChain x y p q mVec β s t 0 r le_rfl
        (fun G' U' ↦ gamma02Base x y β s t G' U' i₁ i₂ p₂) G U := rfl

private lemma gamma02Printed_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ =
      phiChain x y p q mVec β s t 0 r le_rfl
        (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂ * gamma0 x y β s t G' U' i₁ p₂) G U := rfl

private lemma gammaPair_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1))
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ =
      phiChain x y p q mVec β s t c.1 r le_rfl
        (fun G' U' ↦
          phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
            (fun G'' U'' ↦ gamma0 x y β s t G'' U'' i₁ i₂) G' U' *
          phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
            (fun G'' U'' ↦ gamma0 x y β s t G'' U'' p₁ p₂) G' U') G U := rfl

private lemma phiTerm_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1)) :
    phiTerm x y p q mVec β s t c =
      -s * (mVec c.castSucc - mVec c.succ) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
            gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
              ((p c.castSucc * ‖x i₁‖ * ‖x p₁‖ - ⟪x p₁, x i₁⟫_ℝ) *
                (q c.castSucc * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

private lemma phi01Term_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi01Term x y p q mVec β s t =
      (1 - p 0) * (1 - q 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) := rfl

private lemma phi02Term_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02Term x y p q mVec β s t =
      -(s - 1) * (1 - p 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ *
              (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

private lemma phi02TermPrinted_eq {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02TermPrinted x y p q mVec β s t =
      (s - 1) * (1 - p 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ *
              (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma single_zero_one_ne_zero :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
  intro h; simpa [h] using norm_single_zero_one

private lemma inner_single_zero_one_self :
    ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), EuclideanSpace.single 0 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_single_zero_one]; norm_num

private lemma levelMeasure_of_eq_zero (m n : ℕ) {r : ℕ} {p q : Fin (r + 2) → ℝ}
    (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0) (k : Fin (r + 1)) :
    levelMeasure m n p q k = Measure.dirac 0 := by
  rw [levelMeasure_def, hp, hp, hq, hq, mul_zero, sub_self, levelGaussian_def,
    isoVecGaussian_def, isoVecGaussian_def]
  simp only [Real.toNNReal_zero, NNReal.coe_zero, zero_smul,
    ProbabilityTheory.gaussianReal_zero_var,
    TauCeti.Probability.multivariateGaussian_zero_right, Measure.dirac_prod_dirac]
  rfl

private lemma expectOuter_of_eq_zero {m n r : ℕ} {p q : Fin (r + 2) → ℝ}
    (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    expectOuter p q F = ∫ G, F G 0 ∂matrixStdGaussian m n := by
  rw [expectOuter_def, levelMeasure_of_eq_zero m n hp hq (Fin.last r), Measure.prod_dirac]
  have hemb : MeasurableEmbedding
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ (G, (0 : LevelSample m n))) :=
    MeasurableEmbedding.prodMk_right MeasurableEmbedding.id 0
  rw [hemb.integral_map]
  have hupd : Function.update (0 : Fin (r + 1) → LevelSample m n) (Fin.last r) 0 = 0 :=
    Function.update_eq_self_iff.mpr rfl
  simp_rw [hupd]

private lemma measurePreserving_entry00_matrixStdGaussian :
    MeasurePreserving (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0)
      (matrixStdGaussian 1 1) (gaussianReal 0 1) := by
  have hmp := (measurePreserving_eval (fun _ : Fin 1 × Fin 1 ↦ gaussianReal 0 1) (0, 0)).comp
    (measurePreserving_piToMatrix 1 1).symm
  convert hmp using 1
  ext G
  simp only [Function.comp_apply]
  conv_lhs => rw [← (piToMatrixMeasurableEquiv 1 1).apply_symm_apply G]
  exact piToMatrixMeasurableEquiv_apply 1 1 _ 0 0

private lemma integrable_entry00_matrixStdGaussian :
    Integrable (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) (matrixStdGaussian 1 1) :=
  measurePreserving_entry00_matrixStdGaussian.integrable_comp_of_integrable
    ((memLp_id_gaussianReal 1).integrable le_rfl)

private lemma integral_const_matrixStdGaussian (c : ℝ) :
    (∫ _ : Matrix (Fin 1) (Fin 1) ℝ, c ∂matrixStdGaussian 1 1) = c := by
  simp

private lemma integral_entry00_matrixStdGaussian :
    ∫ G : Matrix (Fin 1) (Fin 1) ℝ, G 0 0 ∂matrixStdGaussian 1 1 = 0 := by
  have hmeas := measurePreserving_entry00_matrixStdGaussian.measurable
  have h := integral_map (μ := matrixStdGaussian 1 1) hmeas.aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (fun y : ℝ ↦ y) _)
  simpa [measurePreserving_entry00_matrixStdGaussian.map_eq] using h.symm

private lemma zetaCascade_pos_of_eq_zero {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ r) (G : Matrix (Fin m) (Fin n) ℝ)
      (U : Fin (r + 1) → LevelSample m n),
      0 < zetaCascade x y p q mVec β s t k hk G U
  | 0, _, G, U => partitionZ_pos x y β s t G U
  | k + 1, hk, G, U => by
      rw [zetaCascade_succ]; dsimp only
      rw [levelMeasure_of_eq_zero m n hp hq, integral_dirac]
      exact Real.rpow_pos_of_pos
        (zetaCascade_pos_of_eq_zero x y hp hq mVec β s t k (Nat.le_of_succ_le hk) G _) _

private lemma phiChain_const_of_eq_zero {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (a : ℕ) {c : ℝ} :
    ∀ (b : ℕ) (hb : b ≤ r)
      {F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ},
      (∀ G' U', F G' U' = c) →
      ∀ G U, phiChain x y p q mVec β s t a b hb F G U = c
  | 0, _, _, hF, G, U => hF G U
  | b + 1, hb, F, hF, G, U => by
      rw [phiChain_succ_eq]
      split_ifs with hab
      · have hIH := phiChain_const_of_eq_zero x y hp hq mVec β s t a b (Nat.le_of_succ_le hb) hF
        have hden : zetaCascade x y p q mVec β s t (b + 1) hb G U =
            (zetaCascade x y p q mVec β s t b (Nat.le_of_succ_le hb) G
              (Function.update U ⟨b, Nat.lt_succ_of_lt hb⟩ 0)) ^
              (mVec (⟨b, Nat.lt_succ_of_lt hb⟩ : Fin (r + 1)).succ /
                mVec (⟨b, Nat.lt_succ_of_lt hb⟩ : Fin (r + 1)).castSucc) := by
          rw [zetaCascade_succ]; dsimp only
          rw [levelMeasure_of_eq_zero m n hp hq, integral_dirac]
        have hpos := zetaCascade_pos_of_eq_zero x y hp hq mVec β s t (b + 1) hb G U
        rw [phiOp_eq, levelMeasure_of_eq_zero m n hp hq, integral_dirac, ← hden,
          div_self hpos.ne', one_mul, hIH]
      · exact hF G U

private lemma zetaCascade_zero_levels_eq_partitionZ {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q mVec : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (hm : ∀ j : Fin (r + 2), j.1 ≤ r → mVec j = 1) (β s t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ r) (G : Matrix (Fin m) (Fin n) ℝ),
      zetaCascade x y p q mVec β s t k hk G 0 =
        partitionZ x y β s t G (0 : Fin (r + 1) → LevelSample m n)
  | 0, _, _ => rfl
  | k + 1, hk, G => by
      let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      have hupd : Function.update (0 : Fin (r + 1) → LevelSample m n) idx 0 = 0 :=
        Function.update_eq_self_iff.mpr rfl
      rw [zetaCascade_succ]; dsimp only
      rw [levelMeasure_of_eq_zero m n hp hq, integral_dirac, hupd, hm idx.succ hk,
        hm idx.castSucc (Nat.le_of_succ_le hk), div_one, Real.rpow_one]
      exact zetaCascade_zero_levels_eq_partitionZ x y hp hq hm β s t k (Nat.le_of_succ_le hk) G

private lemma gamma0_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ} (β s t : ℝ)
    (G : Matrix (Fin 1) (Fin 1) ℝ) (U : Fin (r + 1) → LevelSample 1 1) (i₁ i₂ : I) :
    gamma0 (unitConst I) (unitConst I) β s t G U i₁ i₂ = 1 / (Fintype.card I : ℝ) ^ 2 := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  let B := boltzmannWeight (unitConst I) (unitConst I) β t G U i₁ i₂
  have hB : 0 < B := boltzmannWeight_pos _ _ _ _ _ _ i₁ i₂
  have hC : ∀ a : I, innerPartition (unitConst I) (unitConst I) β t G U a = L * B := fun a ↦ by
    rw [innerPartition_eq]
    have hconst : ∀ b : I, boltzmannWeight (unitConst I) (unitConst I) β t G U a b = B :=
      fun _ ↦ rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hZ : partitionZ (unitConst I) (unitConst I) β s t G U = L * (L * B) ^ s := by
    rw [partitionZ_eq]; simp_rw [hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hP : 0 < (L * B) ^ s := Real.rpow_pos_of_pos (mul_pos hL hB) s
  rw [gamma0_eq, hC, hZ]
  change (L * B) ^ s / (L * (L * B) ^ s) * (B / (L * B)) = 1 / L ^ 2
  have hLne : L ≠ 0 := hL.ne'
  have hBne : B ≠ 0 := hB.ne'
  have hPne : (L * B) ^ s ≠ 0 := hP.ne'
  field_simp [hLne, hBne, hPne]

private lemma gamma02Base_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ} (β s t : ℝ)
    (G : Matrix (Fin 1) (Fin 1) ℝ) (U : Fin (r + 1) → LevelSample 1 1) (i₁ i₂ p₂ : I) :
    gamma02Base (unitConst I) (unitConst I) β s t G U i₁ i₂ p₂ =
      1 / (Fintype.card I : ℝ) ^ 3 := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  let B := boltzmannWeight (unitConst I) (unitConst I) β t G U i₁ p₂
  have hB : 0 < B := boltzmannWeight_pos _ _ _ _ _ _ i₁ p₂
  have hC : innerPartition (unitConst I) (unitConst I) β t G U i₁ = L * B := by
    rw [innerPartition_eq]
    have hconst : ∀ b : I, boltzmannWeight (unitConst I) (unitConst I) β t G U i₁ b = B :=
      fun _ ↦ rfl
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  rw [gamma02Base_eq, gamma0_unitConst, hC]
  change (1 / L ^ 2) * (B / (L * B)) = 1 / L ^ 3
  have hLne : L ≠ 0 := hL.ne'
  have hBne : B ≠ 0 := hB.ne'
  field_simp [hLne, hBne]

private lemma psiInterp_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q mVec : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (hm : ∀ j : Fin (r + 2), j.1 ≤ r → mVec j = 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    psiInterp (unitConst I) (unitConst I) p q mVec 1 s t =
      (1 / s) * Real.log ((Fintype.card I : ℝ) * (Fintype.card I : ℝ) ^ s) := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  rw [psiInterp_def, expectOuter_of_eq_zero hp hq]
  have hmr : mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩ = 1 := hm _ le_rfl
  have hlog : ∀ G : Matrix (Fin 1) (Fin 1) ℝ,
      (1 / (1 * |s| * Real.sqrt ((1 : ℕ) : ℝ) *
        mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)) *
        Real.log (zetaCascade (unitConst I) (unitConst I) p q mVec 1 s t r le_rfl G 0) =
      (1 / s) * Real.log (L * L ^ s) + Real.sqrt t * G 0 0 := by
    intro G
    rw [zetaCascade_zero_levels_eq_partitionZ (unitConst I) (unitConst I) hp hq hm 1 s t r
      le_rfl G, hmr, abs_of_pos hs, Nat.cast_one, Real.sqrt_one]
    have hB : ∀ a b : I, boltzmannWeight (unitConst I) (unitConst I) 1 t G
        (0 : Fin (r + 1) → LevelSample 1 1) a b = Real.exp (Real.sqrt t * G 0 0) := fun a b ↦ by
      rw [boltzmannWeight_eq, bilinearProcess_def, inner_toEuclideanLin_eq_sum]
      simp
    have hZ : partitionZ (unitConst I) (unitConst I) 1 s t G
        (0 : Fin (r + 1) → LevelSample 1 1) =
        (L * L ^ s) * Real.exp ((Real.sqrt t * G 0 0) * s) := by
      rw [partitionZ_eq]
      have hC : ∀ a : I, innerPartition (unitConst I) (unitConst I) 1 t G
          (0 : Fin (r + 1) → LevelSample 1 1) a = L * Real.exp (Real.sqrt t * G 0 0) := fun a ↦ by
        rw [innerPartition_eq]; simp_rw [hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      simp_rw [hC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.mul_rpow_of_nonneg_left hL.le, ← Real.exp_mul, ← mul_assoc]; rfl
    have hLL : 0 < L * L ^ s := mul_pos hL (Real.rpow_pos_of_pos hL s)
    rw [hZ, Real.log_mul hLL.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hsne : s ≠ 0 := hs.ne'
    field_simp [hsne]
  simp_rw [hlog]
  rw [integral_add (integrable_const _) (integrable_entry00_matrixStdGaussian.const_mul _),
    integral_const_matrixStdGaussian, integral_const_mul, integral_entry00_matrixStdGaussian,
    mul_zero, add_zero]

private lemma phiTerm_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1)) :
    phiTerm (unitConst I) (unitConst I) p q mVec β s t c =
      -s * (mVec c.castSucc - mVec c.succ) := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hLne : L ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [phiTerm_eq, expectOuter_of_eq_zero hp hq]
  have hgp : ∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (i₁ p₁ i₂ p₂ : I),
      gammaPair (unitConst I) (unitConst I) p q mVec β s t c G 0 i₁ p₁ i₂ p₂ =
        1 / L ^ 4 := fun G i₁ p₁ i₂ p₂ ↦ by
    rw [gammaPair_eq]
    refine phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t c.1 r le_rfl
      (fun G' U' ↦ ?_) G 0
    have h1 := phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t 0 c.1
      (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ gamma0_unitConst β s t G'' U'' i₁ i₂) G' U'
    have h2 := phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t 0 c.1
      (Nat.le_of_lt_succ c.2) (fun G'' U'' ↦ gamma0_unitConst β s t G'' U'' p₁ p₂) G' U'
    rw [h1, h2]; change (1 / L ^ 2) * (1 / L ^ 2) = 1 / L ^ 4; field_simp [hLne]
  have hint : ∀ G : Matrix (Fin 1) (Fin 1) ℝ,
      (∑ i₁ : I, ∑ i₂ : I, ∑ p₁ : I, ∑ p₂ : I,
        gammaPair (unitConst I) (unitConst I) p q mVec β s t c G 0 i₁ p₁ i₂ p₂ *
          ((p c.castSucc * ‖unitConst I i₁‖ * ‖unitConst I p₁‖ -
              ⟪unitConst I p₁, unitConst I i₁⟫_ℝ) *
            (q c.castSucc * ‖unitConst I i₂‖ * ‖unitConst I p₂‖ -
              ⟪unitConst I p₂, unitConst I i₂⟫_ℝ))) = 1 := fun G ↦ by
    simp_rw [hgp, hp, hq, norm_single_zero_one, inner_single_zero_one_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change L * (L * (L * (L * (1 / L ^ 4 * ((0 * 1 * 1 - 1) * (0 * 1 * 1 - 1)))))) = 1
    field_simp [hLne]; ring
  simp_rw [hint, integral_const_matrixStdGaussian, mul_one]

private lemma phi01Term_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi01Term (unitConst I) (unitConst I) p q mVec β s t = 1 := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hLne : L ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [phi01Term_eq, expectOuter_of_eq_zero hp hq, hp, hq]
  have hg : ∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (i₁ i₂ : I),
      gamma01 (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ = 1 / L ^ 2 := fun G i₁ i₂ ↦ by
    rw [gamma01_eq]
    exact phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t 0 r le_rfl
      (fun G' U' ↦ gamma0_unitConst β s t G' U' i₁ i₂) G 0
  have hint : ∀ G : Matrix (Fin 1) (Fin 1) ℝ,
      (∑ i₁ : I, ∑ i₂ : I,
        gamma01 (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ *
          (‖unitConst I i₁‖ ^ 2 * ‖unitConst I i₂‖ ^ 2)) = 1 := fun G ↦ by
    simp_rw [hg, norm_single_zero_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change L * (L * (1 / L ^ 2 * (1 ^ 2 * 1 ^ 2))) = 1
    field_simp [hLne]
  simp_rw [hint, integral_const_matrixStdGaussian]; ring

private lemma phi02Term_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02Term (unitConst I) (unitConst I) p q mVec β s t = s - 1 := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hLne : L ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [phi02Term_eq, expectOuter_of_eq_zero hp hq, hp]
  have hg : ∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (i₁ i₂ p₂ : I),
      gamma02 (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ p₂ =
        1 / L ^ 3 := fun G i₁ i₂ p₂ ↦ by
    rw [gamma02_eq]
    exact phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t 0 r le_rfl
      (fun G' U' ↦ gamma02Base_unitConst β s t G' U' i₁ i₂ p₂) G 0
  have hint : ∀ G : Matrix (Fin 1) (Fin 1) ℝ,
      (∑ i₁ : I, ∑ i₂ : I, ∑ p₂ : I,
        gamma02 (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ p₂ *
          (‖unitConst I i₁‖ ^ 2 *
            (q 0 * ‖unitConst I i₂‖ * ‖unitConst I p₂‖ -
              ⟪unitConst I p₂, unitConst I i₂⟫_ℝ))) = -1 := fun G ↦ by
    simp_rw [hg, hq, norm_single_zero_one, inner_single_zero_one_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change L * (L * (L * (1 / L ^ 3 * (1 ^ 2 * (0 * 1 * 1 - 1))))) = -1
    field_simp [hLne]; ring
  simp_rw [hint, integral_const_matrixStdGaussian]; ring

private lemma phi02Prop2Printed_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02Prop2Printed (unitConst I) (unitConst I) p q mVec β s t =
      -1 / (Fintype.card I : ℝ) := by
  let L : ℝ := (Fintype.card I : ℝ)
  have hLne : L ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [phi02Prop2Printed_def, expectOuter_of_eq_zero hp hq, hp]
  have hg : ∀ (G : Matrix (Fin 1) (Fin 1) ℝ) (i₁ i₂ p₂ : I),
      gamma02Printed (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ p₂ =
        1 / L ^ 4 := fun G i₁ i₂ p₂ ↦ by
    rw [gamma02Printed_eq]
    refine phiChain_const_of_eq_zero (unitConst I) (unitConst I) hp hq mVec β s t 0 r le_rfl
      (fun G' U' ↦ ?_) G 0
    rw [gamma0_unitConst, gamma0_unitConst]
    change (1 / L ^ 2) * (1 / L ^ 2) = 1 / L ^ 4; field_simp [hLne]
  have hint : ∀ G : Matrix (Fin 1) (Fin 1) ℝ,
      (∑ i₁ : I, ∑ i₂ : I, ∑ p₂ : I,
        gamma02Printed (unitConst I) (unitConst I) p q mVec β s t G 0 i₁ i₂ p₂ *
          (‖unitConst I i₁‖ ^ 2 *
            (q 0 * ‖unitConst I i₂‖ * ‖unitConst I p₂‖ -
              ⟪unitConst I p₂, unitConst I i₂⟫_ℝ))) = -1 / L := fun G ↦ by
    simp_rw [hg, hq, norm_single_zero_one, inner_single_zero_one_self,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change L * (L * (L * (1 / L ^ 4 * (1 ^ 2 * (0 * 1 * 1 - 1))))) = -1 / L
    field_simp [hLne]; ring
  simp_rw [hint, integral_const_matrixStdGaussian]; ring

private lemma phi02TermPrinted_unitConst {I : Type*} [Fintype I] [Nonempty I] {r : ℕ}
    {p q : Fin (r + 2) → ℝ} (hp : ∀ j, p j = 0) (hq : ∀ j, q j = 0)
    (mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02TermPrinted (unitConst I) (unitConst I) p q mVec β s t =
      -(s - 1) / (Fintype.card I : ℝ) := by
  have hrel : phi02TermPrinted (unitConst I) (unitConst I) p q mVec β s t =
      (s - 1) * phi02Prop2Printed (unitConst I) (unitConst I) p q mVec β s t := by
    rw [phi02TermPrinted_eq, phi02Prop2Printed_def, mul_assoc]
  rw [hrel, phi02Prop2Printed_unitConst hp hq]; ring

/-! ### 3. Counterexample 1: Sign of the same-row two-replica residual -/

private lemma vec_zero3 (j : Fin 3) : (![0, 0, 0] : Fin 3 → ℝ) j = 0 := by
  fin_cases j <;> rfl

private lemma mVec1_le_one (j : Fin 3) (hj : j.1 ≤ 1) :
    (![1, 1, 0] : Fin 3 → ℝ) j = 1 := by
  fin_cases j <;> simp_all

/-- Verification of all standing and local hypotheses on the first counterexample witness
(`r = 1`, `l = 1`, `n = m = 1`, `p = q = ![0, 0, 0]`, `mVec = ![1, 1, 0]`, `β = 1`, `s = 2`,
`t = 1 / 2`). -/
theorem standing_assumptions_cex1 :
    (0 : ℕ) < 1 ∧ 1 ≤ Fintype.card (Fin 1) ∧
    (∀ i : Fin 1, unitFamily1 i ≠ 0 ∧ ‖unitFamily1 i‖ = 1) ∧
    (![0, 0, 0] : Fin 3 → ℝ) 0 ≤ 1 ∧ Antitone (![0, 0, 0] : Fin 3 → ℝ) ∧
    (![0, 0, 0] : Fin 3 → ℝ) 2 = 0 ∧
    (![1, 1, 0] : Fin 3 → ℝ) 0 = 1 ∧ 0 < (![1, 1, 0] : Fin 3 → ℝ) 1 ∧
    Antitone (![1, 1, 0] : Fin 3 → ℝ) ∧ (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 ∧
    (0 : ℝ) < 1 ∧ (2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by
  refine ⟨Nat.zero_lt_one, by simp,
    fun _ ↦ ⟨single_zero_one_ne_zero, norm_single_zero_one⟩, by norm_num, ?_, rfl,
    rfl, by norm_num, ?_, rfl, by norm_num, by norm_num, by constructor <;> norm_num⟩
  · intro a b _; fin_cases a <;> fin_cases b <;> norm_num
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- At `r = 1`, `l = 1`, `p = q = ![0, 0, 0]`, `mVec = ![1, 1, 0]`, `β = 1`, `s = 2`, the
interpolating functional `psiInterp` vanishes identically for all `t : ℝ`. -/
theorem psiInterp_cex1_eq_zero (t : ℝ) :
    psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 t = 0 := by
  rw [psiInterp_unitConst vec_zero3 vec_zero3 mVec1_le_one (by norm_num : (0 : ℝ) < 2) t]
  simp

/-- On the first counterexample witness, `psiInterp` has derivative `0` at `t = 1 / 2`. -/
theorem hasDerivAt_psiInterp_cex1 :
    HasDerivAt (psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2)
      0 (1 / 2) := by
  rw [show psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 = fun _ ↦ 0 from
    funext psiInterp_cex1_eq_zero]
  exact hasDerivAt_const (1 / 2) 0

/-- On the first counterexample witness, `deriv (psiInterp ...) (1 / 2) = 0`. -/
theorem deriv_psiInterp_cex1_eq_zero :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) = 0 :=
  hasDerivAt_psiInterp_cex1.deriv

/-- On the first counterexample witness, the literal derivative right-hand side using
`phi02TermPrinted` evaluates to `-1`. -/
theorem printed_rhs_cex1_eq_neg_one :
    (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
      ((∑ c : Fin 2,
          phiTerm unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
        phi01Term unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
        phi02TermPrinted unitFamily1 unitFamily1
          ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) = -1 := by
  simp_rw [phiTerm_unitConst vec_zero3 vec_zero3, phi01Term_unitConst vec_zero3 vec_zero3,
    phi02TermPrinted_unitConst vec_zero3 vec_zero3, Fin.sum_univ_two]
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_one]
  norm_num

/-- Disproof of the positive-sign `phi02TermPrinted` formula on the first counterexample witness:
`deriv (psiInterp ...) (1 / 2) = 0 ≠ -1`. -/
theorem deriv_psiInterp_cex1_ne_printed_rhs :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) ≠
      (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 2,
            phiTerm unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
          phi01Term unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
          phi02TermPrinted unitFamily1 unitFamily1
            ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) := by
  rw [deriv_psiInterp_cex1_eq_zero, printed_rhs_cex1_eq_neg_one]; norm_num

/-- On the first counterexample witness, replacing `phi02TermPrinted` by `phi02Term` restores
equality `0 = 0` with `deriv (psiInterp ...) (1 / 2)`. -/
theorem deriv_psiInterp_cex1_eq_repaired_rhs :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) =
      (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 2,
            phiTerm unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
          phi01Term unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
          phi02Term unitFamily1 unitFamily1 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) := by
  rw [deriv_psiInterp_cex1_eq_zero]
  simp_rw [phiTerm_unitConst vec_zero3 vec_zero3, phi01Term_unitConst vec_zero3 vec_zero3,
    phi02Term_unitConst vec_zero3 vec_zero3, Fin.sum_univ_two]
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_one]
  norm_num

/-! ### 4. Counterexample 2: Normalization of the same-row Gibbs weight -/

/-- Verification of all standing and local hypotheses on the second counterexample witness
(`r = 1`, `l = 2`, `n = m = 1`, `p = q = ![0, 0, 0]`, `mVec = ![1, 1, 0]`, `β = 1`, `s = 2`,
`t = 1 / 2`). -/
theorem standing_assumptions_cex2 :
    (0 : ℕ) < 1 ∧ 1 ≤ Fintype.card (Fin 2) ∧
    (∀ i : Fin 2, unitFamily2 i ≠ 0 ∧ ‖unitFamily2 i‖ = 1) ∧
    (![0, 0, 0] : Fin 3 → ℝ) 0 ≤ 1 ∧ Antitone (![0, 0, 0] : Fin 3 → ℝ) ∧
    (![0, 0, 0] : Fin 3 → ℝ) 2 = 0 ∧
    (![1, 1, 0] : Fin 3 → ℝ) 0 = 1 ∧ 0 < (![1, 1, 0] : Fin 3 → ℝ) 1 ∧
    Antitone (![1, 1, 0] : Fin 3 → ℝ) ∧ (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 ∧
    (0 : ℝ) < 1 ∧ (2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨Nat.zero_lt_one, by simp,
    fun _ ↦ ⟨single_zero_one_ne_zero, norm_single_zero_one⟩, standing_assumptions_cex1.2.2.2⟩

/-- At `r = 1`, `l = 2`, `p = q = ![0, 0, 0]`, `mVec = ![1, 1, 0]`, `β = 1`, `s = 2`, the
interpolating functional equals `(1 / 2) * Real.log 8` for all `t : ℝ`. -/
theorem psiInterp_cex2_eq_const (t : ℝ) :
    psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 t =
      (1 / 2) * Real.log 8 := by
  rw [psiInterp_unitConst vec_zero3 vec_zero3 mVec1_le_one (by norm_num : (0 : ℝ) < 2) t]
  congr 2
  norm_num

/-- On the second counterexample witness, `psiInterp` has derivative `0` at `t = 1 / 2`. -/
theorem hasDerivAt_psiInterp_cex2 :
    HasDerivAt (psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2)
      0 (1 / 2) := by
  rw [show psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 =
    fun _ ↦ (1 / 2) * Real.log 8 from funext psiInterp_cex2_eq_const]
  exact hasDerivAt_const (1 / 2) ((1 / 2) * Real.log 8)

/-- On the second counterexample witness, `deriv (psiInterp ...) (1 / 2) = 0`. -/
theorem deriv_psiInterp_cex2_eq_zero :
    deriv (psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) = 0 :=
  hasDerivAt_psiInterp_cex2.deriv

/-- On the second counterexample witness, the unnormalized weight `gamma02Printed` sums to
`1 / 2` over `(i₁, i₂, p₂) : Fin 2 × Fin 2 × Fin 2` for every `(G, U)`. -/
theorem sum_gamma02Printed_cex2_eq_half (G : Matrix (Fin 1) (Fin 1) ℝ)
    (U : Fin 2 → LevelSample 1 1) :
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ p₂ : Fin 2,
      gamma02Printed unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)
        G U i₁ i₂ p₂ = 1 / 2 := by
  have hg : ∀ i₁ i₂ p₂ : Fin 2,
      gamma02Printed unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)
        G U i₁ i₂ p₂ = 1 / 16 := fun i₁ i₂ p₂ ↦ by
    rw [gamma02Printed_eq]
    refine phiChain_const_of_eq_zero unitFamily2 unitFamily2 vec_zero3 vec_zero3
      ![1, 1, 0] 1 2 (1 / 2) 0 1 le_rfl (fun G' U' ↦ ?_) G U
    rw [gamma0_unitConst, gamma0_unitConst]; norm_num
  simp_rw [hg]; norm_num

/-- On the second counterexample witness, `gamma02Printed` does not sum to `1`. -/
theorem sum_gamma02Printed_cex2_ne_one (G : Matrix (Fin 1) (Fin 1) ℝ)
    (U : Fin 2 → LevelSample 1 1) :
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ p₂ : Fin 2,
      gamma02Printed unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)
        G U i₁ i₂ p₂ ≠ 1 := by
  rw [sum_gamma02Printed_cex2_eq_half]; norm_num

/-- On the second counterexample witness, the normalized weight `gamma02` sums to `1` over
`(i₁, i₂, p₂) : Fin 2 × Fin 2 × Fin 2` for every `(G, U)`. -/
theorem sum_gamma02_cex2_eq_one (G : Matrix (Fin 1) (Fin 1) ℝ)
    (U : Fin 2 → LevelSample 1 1) :
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ p₂ : Fin 2,
      gamma02 unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)
        G U i₁ i₂ p₂ = 1 := by
  have hg : ∀ i₁ i₂ p₂ : Fin 2,
      gamma02 unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)
        G U i₁ i₂ p₂ = 1 / 8 := fun i₁ i₂ p₂ ↦ by
    rw [gamma02_eq]
    refine phiChain_const_of_eq_zero unitFamily2 unitFamily2 vec_zero3 vec_zero3
      ![1, 1, 0] 1 2 (1 / 2) 0 1 le_rfl (fun G' U' ↦ ?_) G U
    rw [gamma02Base_unitConst]; norm_num
  simp_rw [hg]; norm_num

/-- On the second counterexample witness, the literal printed right-hand side (positive sign and
`gamma02Printed`) evaluates to `-3 / 4`. -/
theorem printed_rhs_cex2_eq_neg_three_quarters :
    (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
      ((∑ c : Fin 2,
          phiTerm unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
        phi01Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
        phi02TermPrinted unitFamily2 unitFamily2
          ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) = -3 / 4 := by
  simp_rw [phiTerm_unitConst vec_zero3 vec_zero3, phi01Term_unitConst vec_zero3 vec_zero3,
    phi02TermPrinted_unitConst vec_zero3 vec_zero3, Fin.sum_univ_two]
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_one]
  norm_num

/-- Disproof of the literal printed right-hand side on the second counterexample witness:
`deriv (psiInterp ...) (1 / 2) = 0 ≠ -3 / 4`. -/
theorem deriv_psiInterp_cex2_ne_printed_rhs :
    deriv (psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) ≠
      (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 2,
            phiTerm unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
          phi01Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
          phi02TermPrinted unitFamily2 unitFamily2
            ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) := by
  rw [deriv_psiInterp_cex2_eq_zero, printed_rhs_cex2_eq_neg_three_quarters]; norm_num

/-- On the second counterexample witness, negating `phi02TermPrinted` while retaining the
unnormalized `gamma02Printed` evaluates to `-1 / 4`. -/
theorem sign_repaired_unnormalized_rhs_cex2_eq_neg_quarter :
    (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
      ((∑ c : Fin 2,
          phiTerm unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
        phi01Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) -
        phi02TermPrinted unitFamily2 unitFamily2
          ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) = -1 / 4 := by
  simp_rw [phiTerm_unitConst vec_zero3 vec_zero3, phi01Term_unitConst vec_zero3 vec_zero3,
    phi02TermPrinted_unitConst vec_zero3 vec_zero3, Fin.sum_univ_two]
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_one]
  norm_num

/-- Even after negating the sign, retaining the unnormalized weight `gamma02Printed` fails to
match `deriv (psiInterp ...) (1 / 2) = 0 ≠ -1 / 4`. -/
theorem deriv_psiInterp_cex2_ne_sign_repaired_unnormalized_rhs :
    deriv (psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) ≠
      (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 2,
            phiTerm unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
          phi01Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) -
          phi02TermPrinted unitFamily2 unitFamily2
            ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) := by
  rw [deriv_psiInterp_cex2_eq_zero, sign_repaired_unnormalized_rhs_cex2_eq_neg_quarter]; norm_num

/-- On the second counterexample witness, combining the minus sign with the normalized weight
`gamma02` (`phi02Term`) matches `deriv (psiInterp ...) (1 / 2) = 0`. -/
theorem deriv_psiInterp_cex2_eq_repaired_rhs :
    deriv (psiInterp unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2) (1 / 2) =
      (Real.sign 2 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 2,
            phiTerm unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) c) +
          phi01Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2) +
          phi02Term unitFamily2 unitFamily2 ![0, 0, 0] ![0, 0, 0] ![1, 1, 0] 1 2 (1 / 2)) := by
  rw [deriv_psiInterp_cex2_eq_zero]
  simp_rw [phiTerm_unitConst vec_zero3 vec_zero3, phi01Term_unitConst vec_zero3 vec_zero3,
    phi02Term_unitConst vec_zero3 vec_zero3, Fin.sum_univ_two]
  rw [Real.sign_of_pos (by norm_num : (0 : ℝ) < 2), Real.sqrt_one]
  norm_num

/-! ### 5. Counterexample 3: Omitted `(s - 1)` prefactor at `r = 2`, `s = 1` -/

private lemma vec_zero4 (j : Fin 4) : (![0, 0, 0, 0] : Fin 4 → ℝ) j = 0 := by
  fin_cases j <;> rfl

private lemma mVec2_le_two (j : Fin 4) (hj : j.1 ≤ 2) :
    (![1, 1, 1, 0] : Fin 4 → ℝ) j = 1 := by
  fin_cases j <;> simp_all

/-- Verification of all standing and local hypotheses on the third counterexample witness
(`r = 2`, `l = 1`, `n = m = 1`, `p = q = ![0, 0, 0, 0]`, `mVec = ![1, 1, 1, 0]`, `β = 1`, `s = 1`,
`t = 1 / 2`). -/
theorem standing_assumptions_cex3 :
    (0 : ℕ) < 1 ∧ 1 ≤ Fintype.card (Fin 1) ∧
    (∀ i : Fin 1, unitFamily1 i ≠ 0 ∧ ‖unitFamily1 i‖ = 1) ∧
    (![0, 0, 0, 0] : Fin 4 → ℝ) 0 ≤ 1 ∧ Antitone (![0, 0, 0, 0] : Fin 4 → ℝ) ∧
    (![0, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 ∧
    (![1, 1, 1, 0] : Fin 4 → ℝ) 0 = 1 ∧ 0 < (![1, 1, 1, 0] : Fin 4 → ℝ) 1 ∧
    0 < (![1, 1, 1, 0] : Fin 4 → ℝ) 2 ∧ Antitone (![1, 1, 1, 0] : Fin 4 → ℝ) ∧
    (![1, 1, 1, 0] : Fin 4 → ℝ) 3 = 0 ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by
  refine ⟨Nat.zero_lt_one, by simp,
    fun _ ↦ ⟨single_zero_one_ne_zero, norm_single_zero_one⟩, by norm_num, ?_, rfl,
    rfl, by norm_num, by norm_num, ?_, rfl, by norm_num, by norm_num,
    by constructor <;> norm_num⟩
  · intro a b _; fin_cases a <;> fin_cases b <;> norm_num
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- At `r = 2`, `l = 1`, `p = q = ![0, 0, 0, 0]`, `mVec = ![1, 1, 1, 0]`, `β = 1`, `s = 1`, the
interpolating functional `psiInterp` vanishes identically for all `t : ℝ`. -/
theorem psiInterp_cex3_eq_zero (t : ℝ) :
    psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 t = 0 := by
  rw [psiInterp_unitConst vec_zero4 vec_zero4 mVec2_le_two (by norm_num : (0 : ℝ) < 1) t]
  simp

/-- On the third counterexample witness, `psiInterp` has derivative `0` at `t = 1 / 2`. -/
theorem hasDerivAt_psiInterp_cex3 :
    HasDerivAt
      (psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1)
      0 (1 / 2) := by
  rw [show psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 =
    fun _ ↦ 0 from funext psiInterp_cex3_eq_zero]
  exact hasDerivAt_const (1 / 2) 0

/-- On the third counterexample witness, `deriv (psiInterp ...) (1 / 2) = 0`. -/
theorem deriv_psiInterp_cex3_eq_zero :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1)
      (1 / 2) = 0 :=
  hasDerivAt_psiInterp_cex3.deriv

/-- On the third counterexample witness, the two-level derivative right-hand side using the
unscaled residual `phi02Prop2Printed` evaluates to `-1 / 2`. -/
theorem printed_prop2_rhs_cex3_eq_neg_half :
    (Real.sign 1 * 1 / (2 * Real.sqrt (1 : ℝ))) *
      ((∑ c : Fin 3, phiTerm unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) c) +
        phi01Term unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) +
        phi02Prop2Printed unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2)) = -1 / 2 := by
  simp_rw [phiTerm_unitConst vec_zero4 vec_zero4, phi01Term_unitConst vec_zero4 vec_zero4,
    phi02Prop2Printed_unitConst vec_zero4 vec_zero4, Fin.sum_univ_three]
  rw [Real.sign_one, Real.sqrt_one]
  norm_num

/-- Disproof of the unscaled `phi02Prop2Printed` derivative formula on the third counterexample
witness: `deriv (psiInterp ...) (1 / 2) = 0 ≠ -1 / 2`. -/
theorem deriv_psiInterp_cex3_ne_printed_prop2_rhs :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1)
      (1 / 2) ≠
      (Real.sign 1 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 3, phiTerm unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) c) +
          phi01Term unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) +
          phi02Prop2Printed unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2)) := by
  rw [deriv_psiInterp_cex3_eq_zero, printed_prop2_rhs_cex3_eq_neg_half]; norm_num

/-- On the third counterexample witness, negating `phi02Prop2Printed` without restoring the
`(s - 1)` factor evaluates to `1 / 2`. -/
theorem neg_printed_prop2_rhs_cex3_eq_half :
    (Real.sign 1 * 1 / (2 * Real.sqrt (1 : ℝ))) *
      ((∑ c : Fin 3, phiTerm unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) c) +
        phi01Term unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) -
        phi02Prop2Printed unitFamily1 unitFamily1
          ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2)) = 1 / 2 := by
  simp_rw [phiTerm_unitConst vec_zero4 vec_zero4, phi01Term_unitConst vec_zero4 vec_zero4,
    phi02Prop2Printed_unitConst vec_zero4 vec_zero4, Fin.sum_univ_three]
  rw [Real.sign_one, Real.sqrt_one]
  norm_num

/-- Even with negated sign, omitting the `(s - 1)` factor fails to match
`deriv (psiInterp ...) (1 / 2) = 0 ≠ 1 / 2` at `s = 1`. -/
theorem deriv_psiInterp_cex3_ne_neg_printed_prop2_rhs :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1)
      (1 / 2) ≠
      (Real.sign 1 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 3, phiTerm unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) c) +
          phi01Term unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) -
          phi02Prop2Printed unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2)) := by
  rw [deriv_psiInterp_cex3_eq_zero, neg_printed_prop2_rhs_cex3_eq_half]; norm_num

/-- On the third counterexample witness, `phi02Term` (carrying `-(s - 1)`) vanishes at `s = 1`
and matches `deriv (psiInterp ...) (1 / 2) = 0`. -/
theorem deriv_psiInterp_cex3_eq_repaired_rhs :
    deriv (psiInterp unitFamily1 unitFamily1 ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1)
      (1 / 2) =
      (Real.sign 1 * 1 / (2 * Real.sqrt (1 : ℝ))) *
        ((∑ c : Fin 3, phiTerm unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) c) +
          phi01Term unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2) +
          phi02Term unitFamily1 unitFamily1
            ![0, 0, 0, 0] ![0, 0, 0, 0] ![1, 1, 1, 0] 1 1 (1 / 2)) := by
  rw [deriv_psiInterp_cex3_eq_zero]
  simp_rw [phiTerm_unitConst vec_zero4 vec_zero4, phi01Term_unitConst vec_zero4 vec_zero4,
    phi02Term_unitConst vec_zero4 vec_zero4, Fin.sum_univ_three]
  rw [Real.sign_one, Real.sqrt_one]
  norm_num

end Papers.arxiv_2311_18092
