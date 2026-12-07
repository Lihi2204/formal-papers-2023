module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v2), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_09209.EquilibriumExistence
public import Papers.arxiv_2306_09209.ProductChannel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Best-Response KKT Characterization, Slater Bridge, and Section IV Errata

This module formalizes the single-player best-response convex optimization problem
(`\label{eq:23}`), its Karush–Kuhn–Tucker optimality characterization
(`\label{eq:24}`–`\label{eq:26}`), and the Section IV KKT/subscript statement discrepancies of
Rashid, Haddad, and Shah (`arXiv:2306.09209v2`), under standard Lean axioms:

1. **Corrected KKT conditions and `TauCeti` Slater bridge (`\label{eq:23}`–`\label{eq:26}`)**:
   `lpNonnegSet`, `IsBestResponseKKT`, `productBudgetConstraint`,
   `hasSlaterCondition_productAvgPower`, `exists_strictlyPositive_slaterPoint`,
   `isBestResponseOn_of_isBestResponseKKT`, `isBestResponseOn_product_iff_exists_isBestResponseKKT`
   (via `TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn`),
   `isBestResponseKKT_lambda_pos_and_budget_tight` (`\label{eq:26}`),
   `existsUnique_bestResponsePower`, and `exists_isBayesianEquilibriumOn_product`.
2. **Section IV statement discrepancies (Erratum 2)**:
   `IsLiteralPaperKKT`, `not_exists_literalPaperKKT` (disproving the flipped dual signs in
   `\label{eq:24}`), `not_exists_strictDualNu_KKT` (disproving strict positivity $\nu_{ij}^k > 0$
   across all states on line 257), `literalSubscriptPartialDeriv`,
   `not_eq_literalSubscript_partialDeriv`, and `secV_literalSubscript_ne_partialDeriv` (witnessing
   the Eve state-index discrepancy $(g_i, g_n)$ vs $(g_j, g_m)$ in `\label{eq:24}`).

## Main declarations

- `Papers.«arxiv-2306.09209».lpNonnegSet`, `Papers.«arxiv-2306.09209».IsBestResponseKKT`,
  `Papers.«arxiv-2306.09209».productBudgetConstraint`,
  `Papers.«arxiv-2306.09209».hasSlaterCondition_productAvgPower`,
  `Papers.«arxiv-2306.09209».exists_strictlyPositive_slaterPoint`,
  `Papers.«arxiv-2306.09209».isBestResponseOn_of_isBestResponseKKT`,
  `Papers.«arxiv-2306.09209».isBestResponseOn_product_iff_exists_isBestResponseKKT`,
  `Papers.«arxiv-2306.09209».isBestResponseKKT_lambda_pos_and_budget_tight`,
  `Papers.«arxiv-2306.09209».existsUnique_bestResponsePower`,
  `Papers.«arxiv-2306.09209».exists_isBayesianEquilibriumOn_product`.
- `Papers.«arxiv-2306.09209».IsLiteralPaperKKT`,
  `Papers.«arxiv-2306.09209».not_exists_literalPaperKKT`,
  `Papers.«arxiv-2306.09209».not_exists_strictDualNu_KKT`,
  `Papers.«arxiv-2306.09209».literalSubscriptPartialDeriv`,
  `Papers.«arxiv-2306.09209».not_eq_literalSubscript_partialDeriv`,
  `Papers.«arxiv-2306.09209».secV_literalSubscript_ne_partialDeriv`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`):
- `\label{eq:23}` (lines 244–250) and `\label{eq:24}`–`\label{eq:26}` (lines 252–275).

## Formalization notes

- Lines 255–263 print `+ \lambda^k \beta_j \alpha_i - \nu_{ij}^k = 0` and line 257 requires
  $\nu_{ij}^k > 0$ for all $i, j$; `IsBestResponseKKT` uses `- \lambda^k \beta_j \alpha_i +
  \nu_{ij}^k = 0` with $\nu_{ij}^k \ge 0$, and `not_exists_literalPaperKKT`,
  `not_exists_strictDualNu_KKT` disprove the literal statements when `0 < pBar`.
- Line 261 (`\label{eq:24}`) prints $g_i, g_n$ instead of $g_j, g_m$;
  `productAvgUtilityPartialDeriv` uses $(g_j, g_m)$, witnessed by
  `not_eq_literalSubscript_partialDeriv` and `secV_literalSubscript_ne_partialDeriv`.
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Set

/-! ### Section IV: Corrected KKT conditions and Slater bridge (`\label{eq:23}`–`\label{eq:26}`) -/

section SlaterKKTAndBestResponse

variable {L : Type*}

/-- Nonnegative orthant in `EuclideanSpace ℝ (L × L)` for the `TauCeti` KKT bridge. -/
def lpNonnegSet : Set (EuclideanSpace ℝ (L × L)) := {x | ∀ p, 0 ≤ x p}

/-- Definitional equality for `lpNonnegSet`. -/
theorem lpNonnegSet_def :
    (lpNonnegSet : Set (EuclideanSpace ℝ (L × L))) = {x | ∀ p, 0 ≤ x p} := by rfl

/-- Membership characterization of `lpNonnegSet`. -/
@[simp, grind =] theorem mem_lpNonnegSet_iff {x : EuclideanSpace ℝ (L × L)} :
    x ∈ (lpNonnegSet : Set (EuclideanSpace ℝ (L × L))) ↔ ∀ p, 0 ≤ x p := Iff.rfl

/-- Convexity of `lpNonnegSet`. -/
theorem convex_lpNonnegSet : Convex ℝ (lpNonnegSet : Set (EuclideanSpace ℝ (L × L))) :=
  fun _ hx _ hy _ _ ha hb _ p ↦ add_nonneg (mul_nonneg ha (hx p)) (mul_nonneg hb (hy p))

variable [Fintype L]

/-- Corrected KKT conditions (`\label{eq:24}`–`\label{eq:25}`) for player `k`'s best-response
problem `\label{eq:23}` over `avgPowerStrategySet (productJointProb alpha beta) pBar`. -/
def IsBestResponseKKT (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (Pk : L × L → ℝ) (lam : ℝ) (nu : L × L → ℝ) : Prop :=
  Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
    (0 ≤ lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
    (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
      (Function.update P k Pk) k (i, j) - lam * (beta j * alpha i) + nu (i, j) = 0) ∧
    lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
    ∀ p, nu p * Pk p = 0

/-- Definitional equality for `IsBestResponseKKT`. -/
theorem isBestResponseKKT_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (Pk : L × L → ℝ) (lam : ℝ) (nu : L × L → ℝ) :
    IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu =
      (Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
        (0 ≤ lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
        (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k (i, j) - lam * (beta j * alpha i) + nu (i, j) = 0) ∧
        lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
        ∀ p, nu p * Pk p = 0) := by rfl

/-- Logical equivalence unfolding `IsBestResponseKKT`. -/
@[grind =] theorem isBestResponseKKT_iff {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {pBar : ℝ}
    {P : Fin 2 → L × L → ℝ} {k : Fin 2} {Pk : L × L → ℝ} {lam : ℝ} {nu : L × L → ℝ} :
    IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu ↔
      Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
        (0 ≤ lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
        (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k (i, j) - lam * (beta j * alpha i) + nu (i, j) = 0) ∧
        lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
        ∀ p, nu p * Pk p = 0 := Iff.rfl

/-- Average-power constraint `∑ p, β_j α_i x_p - pBar ≤ 0` on `EuclideanSpace ℝ (L × L)`. -/
def productBudgetConstraint (alpha beta : L → ℝ) (pBar : ℝ) (_ : Unit)
    (x : EuclideanSpace ℝ (L × L)) : ℝ :=
  ∑ p : L × L, productJointProb alpha beta p * x p - pBar

/-- Definitional equality for `productBudgetConstraint`. -/
theorem productBudgetConstraint_def (alpha beta : L → ℝ) (pBar : ℝ) (u : Unit)
    (x : EuclideanSpace ℝ (L × L)) :
    productBudgetConstraint alpha beta pBar u x =
      ∑ p : L × L, productJointProb alpha beta p * x p - pBar := by rfl

/-- Evaluation of `productBudgetConstraint`. -/
@[simp, grind =] theorem productBudgetConstraint_apply (alpha beta : L → ℝ) (pBar : ℝ)
    (u : Unit) (x : EuclideanSpace ℝ (L × L)) :
    productBudgetConstraint alpha beta pBar u x =
      ∑ p : L × L, productJointProb alpha beta p * x p - pBar := by rfl

/-- Convexity of `productBudgetConstraint` on `lpNonnegSet`. -/
theorem convexOn_productBudgetConstraint (alpha beta : L → ℝ) (pBar : ℝ) (u : Unit) :
    ConvexOn ℝ lpNonnegSet (productBudgetConstraint alpha beta pBar u) := by
  refine ⟨convex_lpNonnegSet, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [productBudgetConstraint_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ p : L × L, productJointProb alpha beta p * (a * x p + b * y p)) =
      a * (∑ p : L × L, productJointProb alpha beta p * x p) +
        b * (∑ p : L × L, productJointProb alpha beta p * y p) := by
    simp_rw [mul_add, ← mul_assoc, mul_comm (productJointProb alpha beta _) a,
      mul_comm (productJointProb alpha beta _) b, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]; have hp : a * pBar + b * pBar = pBar := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Slater's condition** (`TauCeti.HasSlaterCondition`) for `\label{eq:23}` when `0 < pBar`. -/
theorem hasSlaterCondition_productAvgPower (alpha beta : L → ℝ) {pBar : ℝ} (hp : 0 < pBar) :
    TauCeti.HasSlaterCondition (lpNonnegSet : Set (EuclideanSpace ℝ (L × L)))
      (productBudgetConstraint alpha beta pBar) := by
  rw [TauCeti.hasSlaterCondition_iff]; refine ⟨0, fun _ ↦ le_rfl, fun _ ↦ ?_⟩
  simp only [productBudgetConstraint_apply, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_sub]
  exact neg_lt_zero.mpr hp

/-- Strictly positive interior Slater witness $\hat{x}_p = \overline{P} / (2 \sum_q \beta_{q.2}
\alpha_{q.1}) > 0$ when `[Nonempty L]`, `0 < alpha`, `0 < beta`, and `0 < pBar`. -/
theorem exists_strictlyPositive_slaterPoint [Nonempty L] {alpha beta : L → ℝ} {pBar : ℝ}
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j) (hp : 0 < pBar) :
    ∃ xHat : EuclideanSpace ℝ (L × L),
      (∀ p, 0 < xHat p) ∧ ∀ u, productBudgetConstraint alpha beta pBar u xHat < 0 := by
  let denom : ℝ := ∑ p : L × L, productJointProb alpha beta p
  have hdenom : 0 < denom :=
    Finset.sum_pos (fun p _ ↦ productJointProb_pos halpha hbeta p) Finset.univ_nonempty
  let xHat : EuclideanSpace ℝ (L × L) :=
    (WithLp.equiv 2 (L × L → ℝ)).symm (fun _ ↦ pBar / (2 * denom))
  refine ⟨xHat, fun _ ↦ div_pos hp (mul_pos two_pos hdenom), fun _ ↦ ?_⟩
  have hval : ∀ p, xHat p = pBar / (2 * denom) := fun _ ↦ rfl
  simp only [productBudgetConstraint_apply, hval, ← Finset.sum_mul]
  change denom * (pBar / (2 * denom)) - pBar < 0
  have heq : denom * (pBar / (2 * denom)) = pBar / 2 := by field_simp [hdenom.ne']
  rw [heq]; linarith

private lemma productTwoUserAvgUtility_eq_sum_prod (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k P =
      ∑ p : L × L, ∑ q : L × L, productJointProb alpha beta q * productJointProb alpha beta p *
        degradedStateSecrecy (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
          (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (P k p) := by
  rw [productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility, twoUserDegradedAvgUtility_def,
    Finset.sum_comm]
  simp only [productBobGain_apply, productEveGain_apply]

private lemma convexOn_neg_productTwoUserAvgUtility {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {P : Fin 2 → L × L → ℝ} {k : Fin 2} (hsigma : 0 < sigmaSq) (halpha : ∀ i, 0 ≤ alpha i)
    (hbeta : ∀ j, 0 ≤ beta j) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ConvexOn ℝ (lpNonnegSet : Set (EuclideanSpace ℝ (L × L)))
      (fun x ↦ -productTwoUserAvgUtility sigmaSq alpha beta h g k
        (Function.update P k (WithLp.equiv 2 (L × L → ℝ) x))) := by
  refine ⟨convex_lpNonnegSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hc := (concaveOn_productTwoUserAvgUtility (convex_nonnegStrategySet (T := L × L))
    (fun _ hQ ↦ hQ) hsigma halpha hbeta hH hG k P hPopp hdeg).2 hx hy ha hb hab
  simp only [smul_eq_mul, WithLp.equiv_apply] at hc ⊢
  have hlin : (a • x + b • y).ofLp = a • x.ofLp + b • y.ofLp := by rfl
  rw [hlin]; linarith

private lemma hasFDerivWithinAt_productBudgetConstraint (alpha beta : L → ℝ) (pBar : ℝ)
    (u : Unit) (xBar : EuclideanSpace ℝ (L × L)) :
    HasFDerivWithinAt (productBudgetConstraint alpha beta pBar u)
      (∑ p : L × L, productJointProb alpha beta p • EuclideanSpace.proj (𝕜 := ℝ) p)
      lpNonnegSet xBar := by
  have heq : productBudgetConstraint alpha beta pBar u = fun x : EuclideanSpace ℝ (L × L) ↦
      (∑ p : L × L, productJointProb alpha beta p • EuclideanSpace.proj (𝕜 := ℝ) p) x - pBar := by
    ext x; simp only [productBudgetConstraint_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
  rw [heq]; exact ((ContinuousLinearMap.hasFDerivAt _).sub_const pBar).hasFDerivWithinAt

private lemma hasFDerivWithinAt_neg_productTwoUserAvgUtility {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2}
    {xBar : EuclideanSpace ℝ (L × L)}
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q) (hxBar : ∀ p, 0 ≤ xBar p) :
    HasFDerivWithinAt
      (fun x : EuclideanSpace ℝ (L × L) ↦
        -productTwoUserAvgUtility sigmaSq alpha beta h g k
          (Function.update P k (WithLp.equiv 2 (L × L → ℝ) x)))
      (-∑ p : L × L, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
        (Function.update P k (WithLp.equiv 2 (L × L → ℝ) xBar)) k p •
        EuclideanSpace.proj (𝕜 := ℝ) p) lpNonnegSet xBar := by
  have hterm : ∀ p q : L × L, HasFDerivAt
      (fun x : EuclideanSpace ℝ (L × L) ↦
        productJointProb alpha beta q * productJointProb alpha beta p *
          degradedStateSecrecy (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
            (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (x p))
      ((productJointProb alpha beta q * productJointProb alpha beta p *
          degradedStateSecrecyDeriv (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
            (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (xBar p)) •
        EuclideanSpace.proj (𝕜 := ℝ) p) xBar := fun p q ↦ by
    let zB := effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q)
    let zE := effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)
    have h1B : 1 + zB * xBar p ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (effectiveGain_nonneg (hH p.1) hsigma (hH q.1) (hPopp q)) (hxBar p))).ne'
    have h1E : 1 + zE * xBar p ≠ 0 := (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (effectiveGain_nonneg (hG p.2) hsigma (hG q.2) (hPopp q)) (hxBar p))).ne'
    have hd : HasDerivAt (degradedStateSecrecy zB zE)
        (degradedStateSecrecyDeriv zB zE (xBar p)) ((EuclideanSpace.proj (𝕜 := ℝ) p) xBar) := by
      simpa only [PiLp.proj_apply] using hasDerivAt_degradedStateSecrecy h1B h1E
    have hcomp := (HasDerivAt.comp_hasFDerivAt xBar hd
      (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt).const_mul
      (productJointProb alpha beta q * productJointProb alpha beta p)
    have hfun_p : (fun x : EuclideanSpace ℝ (L × L) ↦
        productJointProb alpha beta q * productJointProb alpha beta p *
          (degradedStateSecrecy zB zE ∘ EuclideanSpace.proj (𝕜 := ℝ) p) x) =
        fun x ↦ productJointProb alpha beta q * productJointProb alpha beta p *
          degradedStateSecrecy zB zE (x p) := by
      ext x; simp only [Function.comp_apply, PiLp.proj_apply]
    rw [hfun_p] at hcomp; simpa only [smul_smul] using hcomp
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ hterm p q).neg
  have hfun : (-fun x : EuclideanSpace ℝ (L × L) ↦ ∑ p : L × L, ∑ q : L × L,
      productJointProb alpha beta q * productJointProb alpha beta p *
        degradedStateSecrecy (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
          (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (x p)) =
      fun x : EuclideanSpace ℝ (L × L) ↦ -productTwoUserAvgUtility sigmaSq alpha beta h g k
        (Function.update P k (WithLp.equiv 2 (L × L → ℝ) x)) := by
    ext x; simp only [Pi.neg_apply, productTwoUserAvgUtility_eq_sum_prod,
      Function.update_self, Function.update_of_ne (oppPlayer_ne_self k), WithLp.equiv_apply]
  have hderiv : (∑ p : L × L, ∑ q : L × L,
      (productJointProb alpha beta q * productJointProb alpha beta p *
        degradedStateSecrecyDeriv (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
          (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (xBar p)) •
        EuclideanSpace.proj (𝕜 := ℝ) p) =
      ∑ p : L × L, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
        (Function.update P k (WithLp.equiv 2 (L × L → ℝ) xBar)) k p •
        EuclideanSpace.proj (𝕜 := ℝ) p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
    rw [productAvgUtilityPartialDeriv_eq_avgUtilityPartialDeriv
      (fun n m ↦ by
        simp only [Function.update_of_ne (oppPlayer_ne_self k)]
        exact (twoUserInterference_pos hsigma (hH n) (hPopp (n, m))).ne')
      (fun n m ↦ by
        simp only [Function.update_of_ne (oppPlayer_ne_self k)]
        exact (twoUserInterference_pos hsigma (hG m) (hPopp (n, m))).ne'),
      avgUtilityPartialDeriv_def]
    simp only [Function.update_self, Function.update_of_ne (oppPlayer_ne_self k),
      WithLp.equiv_apply, productBobGain_apply, productEveGain_apply]
  rw [hfun, hderiv] at hsum; exact hsum.hasFDerivWithinAt

private lemma isBestResponseKKT_iff_isKKTPairOn {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {Pk : L × L → ℝ}
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q) (hPk_nn : ∀ p, 0 ≤ Pk p) {lam : ℝ} :
    (∃ nu : L × L → ℝ, IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu) ↔
      TauCeti.IsKKTPairOn (lpNonnegSet : Set (EuclideanSpace ℝ (L × L)))
        (fun x ↦ -productTwoUserAvgUtility sigmaSq alpha beta h g k
          (Function.update P k (WithLp.equiv 2 (L × L → ℝ) x)))
        (productBudgetConstraint alpha beta pBar)
        (-∑ p : L × L, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k p • EuclideanSpace.proj (𝕜 := ℝ) p)
        (fun _ ↦ ∑ p : L × L, productJointProb alpha beta p • EuclideanSpace.proj (𝕜 := ℝ) p)
        ((WithLp.equiv 2 (L × L → ℝ)).symm Pk) (fun _ ↦ lam) := by
  classical
  let xBar : EuclideanSpace ℝ (L × L) := (WithLp.equiv 2 (L × L → ℝ)).symm Pk
  have hfeas_iff : Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ↔
      xBar ∈ TauCeti.ineqFeasibleSet lpNonnegSet (productBudgetConstraint alpha beta pBar) := by
    simp only [mem_avgPowerStrategySet_iff, TauCeti.mem_ineqFeasibleSet_iff, mem_lpNonnegSet_iff,
      productBudgetConstraint_apply, sub_nonpos, forall_const]; rfl
  have hf₀' := hasFDerivWithinAt_neg_productTwoUserAvgUtility (alpha := alpha) (beta := beta)
    (h := h) (g := g) (P := P) (k := k) (xBar := xBar) hsigma hH hG hPopp hPk_nn
  have hg' := fun u ↦ hasFDerivWithinAt_productBudgetConstraint alpha beta pBar u xBar
  have heval (x : EuclideanSpace ℝ (L × L)) :
      ((-∑ p : L × L, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k p • EuclideanSpace.proj (𝕜 := ℝ) p) +
        ∑ _u : Unit, lam • ∑ p : L × L, productJointProb alpha beta p •
          EuclideanSpace.proj (𝕜 := ℝ) p) (x - xBar) =
      ∑ p : L × L, (lam * productJointProb alpha beta p - productAvgUtilityPartialDeriv sigmaSq
        alpha beta h g (Function.update P k Pk) k p) * (x p - Pk p) := by
    simp only [Fintype.sum_unique, add_apply, neg_apply, smul_apply, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply,
      PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change -(productAvgUtilityPartialDeriv sigmaSq alpha beta h g (Function.update P k Pk) k p *
      (x p - Pk p)) + lam * (productJointProb alpha beta p * (x p - Pk p)) = _; ring
  rw [TauCeti.isKKTPairOn_iff]; constructor
  · rintro ⟨nu, hfeas, ⟨hlam, hnu⟩, hstat, hcomp_lam, hcomp_nu⟩
    refine ⟨hfeas_iff.mp hfeas, hf₀', hg', fun _ ↦ hlam, fun _ ↦ hcomp_lam, fun x hx ↦ ?_⟩
    rw [heval x]; refine Finset.sum_nonneg fun p _ ↦ ?_
    have hnu_eq : lam * productJointProb alpha beta p -
        productAvgUtilityPartialDeriv sigmaSq alpha beta h g (Function.update P k Pk) k p =
        nu p := by have hs := hstat p.1 p.2; simp only [productJointProb_apply]; linarith
    rw [hnu_eq, mul_sub, hcomp_nu p, sub_zero]; exact mul_nonneg (hnu p.1 p.2) (hx p)
  · rintro ⟨hfeas, _, _, hlam, hcomp_lam, hvar⟩
    let nu : L × L → ℝ := fun p ↦ lam * productJointProb alpha beta p -
      productAvgUtilityPartialDeriv sigmaSq alpha beta h g (Function.update P k Pk) k p
    have hnu_nn : ∀ p, 0 ≤ nu p := fun p ↦ by
      have hx : xBar + EuclideanSpace.single p (1 : ℝ) ∈
          (lpNonnegSet : Set (EuclideanSpace ℝ (L × L))) := fun q ↦ by
        have hq : (xBar + EuclideanSpace.single p (1 : ℝ)) q =
            Pk q + if q = p then 1 else 0 := by simp only [PiLp.add_apply, PiLp.single_apply]; rfl
        rw [hq]; split_ifs <;> linarith [hPk_nn q]
      have h0 := hvar _ hx; rw [heval] at h0
      have hsingle : ∀ q : L × L, (xBar + EuclideanSpace.single p (1 : ℝ)) q - Pk q =
          if q = p then 1 else 0 := fun q ↦ by
        simp only [PiLp.add_apply, PiLp.single_apply]
        change Pk q + (if q = p then 1 else 0) - Pk q = _; ring
      simpa only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using h0
    have hsum_nonpos : ∑ p : L × L, nu p * Pk p ≤ 0 := by
      have h0 := hvar 0 (fun _ ↦ le_rfl); rw [heval] at h0
      simpa only [PiLp.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_nonneg] using h0
    refine ⟨nu, hfeas_iff.mpr hfeas, ⟨hlam (), fun i j ↦ hnu_nn (i, j)⟩,
      fun i j ↦ by simp only [nu, productJointProb_apply]; ring, hcomp_lam (), fun p ↦
        le_antisymm ((Finset.single_le_sum (fun q _ ↦ mul_nonneg (hnu_nn q) (hPk_nn q))
          (Finset.mem_univ p)).trans hsum_nonpos) (mul_nonneg (hnu_nn p) (hPk_nn p))⟩

/-- **Sufficiency of corrected KKT conditions** (even for `pBar = 0`). -/
theorem isBestResponseOn_of_isBestResponseKKT {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {Pk : L × L → ℝ} {lam : ℝ} {nu : L × L → ℝ}
    (hsigma : 0 < sigmaSq) (halpha : ∀ i, 0 ≤ alpha i) (hbeta : ∀ j, 0 ≤ beta j)
    (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j) (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)))
    (hkkt : IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu) :
    IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k P Pk := by
  have hkkt_pair := (isBestResponseKKT_iff_isKKTPairOn hsigma hH hG hPopp hkkt.1.1).mp ⟨nu, hkkt⟩
  obtain ⟨_, hf₀', hg', _⟩ := TauCeti.isKKTPairOn_iff.mp hkkt_pair
  have hmin := TauCeti.isMinOn_of_isLagrangianSaddleOn
    ((TauCeti.isLagrangianSaddleOn_iff_isKKTPairOn convex_lpNonnegSet
      (convexOn_neg_productTwoUserAvgUtility hsigma halpha hbeta hH hG hPopp hdeg)
      (convexOn_productBudgetConstraint alpha beta pBar) hf₀' hg').mpr hkkt_pair)
  refine ⟨hkkt.1, fun Q hQ ↦ ?_⟩
  let qLp : EuclideanSpace ℝ (L × L) := (WithLp.equiv 2 (L × L → ℝ)).symm Q
  have hle := hmin (TauCeti.mem_ineqFeasibleSet_iff.mpr
    ⟨mem_lpNonnegSet_iff.mpr hQ.1, fun _ ↦ sub_nonpos.mpr hQ.2⟩)
  change -productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk) ≤
    -productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Q) at hle
  linarith

/-- **Necessity and sufficiency of corrected KKT conditions (`\label{eq:24}`–`\label{eq:25}`)**
for `\label{eq:23}` via `TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn`. -/
theorem isBestResponseOn_product_iff_exists_isBestResponseKKT {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {pBar : ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {Pk : L × L → ℝ}
    (hp : 0 < pBar) (hsigma : 0 < sigmaSq) (halpha : ∀ i, 0 ≤ alpha i)
    (hbeta : ∀ j, 0 ≤ beta j) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q) (hPk_nn : ∀ p, 0 ≤ Pk p)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) k P Pk ↔
      ∃ lam nu, IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu := by
  constructor
  · intro hbr
    let xBar : EuclideanSpace ℝ (L × L) := (WithLp.equiv 2 (L × L → ℝ)).symm Pk
    have hf₀' := hasFDerivWithinAt_neg_productTwoUserAvgUtility (alpha := alpha) (beta := beta)
      (h := h) (g := g) (P := P) (k := k) (xBar := xBar) hsigma hH hG hPopp hPk_nn
    have hg' := fun u ↦ hasFDerivWithinAt_productBudgetConstraint alpha beta pBar u xBar
    have hmin : IsMinOn
        (fun x : EuclideanSpace ℝ (L × L) ↦ -productTwoUserAvgUtility sigmaSq alpha beta h g k
          (Function.update P k (WithLp.equiv 2 (L × L → ℝ) x)))
        (TauCeti.ineqFeasibleSet lpNonnegSet (productBudgetConstraint alpha beta pBar)) xBar := by
      intro x hx; rw [TauCeti.mem_ineqFeasibleSet_iff, mem_lpNonnegSet_iff] at hx
      exact neg_le_neg (hbr.2 x.ofLp ⟨hx.1, sub_nonpos.mp (hx.2 ())⟩)
    have hfeas : xBar ∈ TauCeti.ineqFeasibleSet lpNonnegSet
        (productBudgetConstraint alpha beta pBar) := TauCeti.mem_ineqFeasibleSet_iff.mpr
      ⟨mem_lpNonnegSet_iff.mpr hbr.1.1, fun _ ↦ sub_nonpos.mpr hbr.1.2⟩
    obtain ⟨lamBar, hkkt_pair⟩ :=
      (TauCeti.feasible_and_isMinOn_iff_exists_isKKTPairOn convex_lpNonnegSet
        (convexOn_neg_productTwoUserAvgUtility hsigma halpha hbeta hH hG hPopp hdeg)
        (convexOn_productBudgetConstraint alpha beta pBar) hf₀' hg'
        (hasSlaterCondition_productAvgPower alpha beta hp)).mp ⟨hfeas, hmin⟩
    have hkkt_lam : lamBar = fun _ ↦ lamBar () := funext fun () ↦ rfl
    rw [hkkt_lam] at hkkt_pair
    obtain ⟨nu, hnu⟩ :=
      (isBestResponseKKT_iff_isKKTPairOn hsigma hH hG hPopp hPk_nn).mpr hkkt_pair
    exact ⟨lamBar (), nu, hnu⟩
  · rintro ⟨lam, nu, hkkt⟩
    exact isBestResponseOn_of_isBestResponseKKT hsigma halpha hbeta hH hG hPopp hdeg hkkt

/-- **Strict positivity of $\lambda^k$ and tight average-power budget (`\label{eq:26}`)**:
under strict degradedness, every `IsBestResponseKKT` solution has `0 < lam` and saturates
`∑ i, ∑ j, β_j α_i P_{ij}^k = pBar`. -/
theorem isBestResponseKKT_lambda_pos_and_budget_tight [Nonempty L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {pBar : ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2}
    {Pk : L × L → ℝ} {lam : ℝ} {nu : L × L → ℝ}
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j) (hsigma : 0 < sigmaSq)
    (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j) (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)))
    (hkkt : IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu) :
    0 < lam ∧ ∑ i : L, ∑ j : L, beta j * alpha i * Pk (i, j) = pBar := by
  let i₀ : L := Classical.arbitrary L
  have hpos_deriv : 0 < productAvgUtilityPartialDeriv sigmaSq alpha beta h g
      (Function.update P k Pk) k (i₀, i₀) :=
    productAvgUtilityPartialDeriv_pos halpha hbeta hsigma hH hG
      (fun q ↦ by simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using hPopp q)
      (by simpa only [Function.update_self] using hkkt.1.1 (i₀, i₀))
      (fun n m ↦ by simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using hdeg i₀ i₀ n m)
  have hstat := hkkt.2.2.1 i₀ i₀; have hnu := hkkt.2.1.2 i₀ i₀
  have hlam : 0 < lam := pos_of_mul_pos_left (by linarith) (mul_pos (hbeta i₀) (halpha i₀)).le
  have hsum0 : ∑ p : L × L, productJointProb alpha beta p * Pk p - pBar = 0 :=
    (mul_eq_zero.mp hkkt.2.2.2.1).resolve_left hlam.ne'
  have hprod : (∑ i : L, ∑ j : L, beta j * alpha i * Pk (i, j)) =
      ∑ p : L × L, productJointProb alpha beta p * Pk p := by
    rw [Fintype.sum_prod_type]; simp only [productJointProb_apply]
  exact ⟨hlam, by linarith⟩

/-- **Existence and uniqueness of the best-response power allocation** on `avgPowerStrategySet`
under positive probabilities and strict degradedness. -/
theorem existsUnique_bestResponsePower [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} (hp : 0 ≤ pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ∃! Pk : L × L → ℝ,
      IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) k P Pk := by
  let S : Set (L × L → ℝ) := avgPowerStrategySet (productJointProb alpha beta) pBar
  obtain ⟨Pk, hPk, hmax⟩ := (isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta)
    pBar).exists_isMaxOn (nonempty_avgPowerStrategySet _ hp)
    (continuousOn_productTwoUserAvgUtility_update (S := S) hsigma hH hG
      (fun _ hQ ↦ hQ.1) k P hPopp)
  refine ⟨Pk, ⟨hPk, fun Q hQ ↦ hmax hQ⟩, fun Q hQ ↦ ?_⟩
  by_contra hne
  have hsc := (strictConcaveOn_productTwoUserAvgUtility (convex_avgPowerStrategySet _ pBar)
    (fun _ hR ↦ hR.1) halpha hbeta k P
    (fun j n m ↦ effectiveGain_nonneg (hG j) hsigma (hG m) (hPopp (n, m))) hdeg).2
    hQ.1 hPk hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid := hQ.2 _ ((convex_avgPowerStrategySet _ pBar) hQ.1 hPk (a := (1 / 2 : ℝ))
    (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num))
  have heq := le_antisymm (hmax hQ.1) (hQ.2 Pk hPk)
  simp only [smul_eq_mul] at hsc; linarith

/-- Existence of a pure-strategy Bayesian equilibrium for `productTwoUserAvgUtility` on
`avgPowerStrategySet` under weak degradedness (`\label{eq:22}`–`\label{eq:23}`). -/
theorem exists_isBayesianEquilibriumOn_product {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} (hp : 0 ≤ pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hdeg : ∀ P_opp ∈ avgPowerStrategySet (productJointProb alpha beta) pBar, ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P_opp (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P_opp (n, m))) :
    ∃ P : Fin 2 → L × L → ℝ,
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) P := by
  let S : Set (L × L → ℝ) := avgPowerStrategySet (productJointProb alpha beta) pBar
  obtain ⟨P, hP⟩ := exists_isBayesianEquilibriumOn_twoUser (M := L × L) (sigmaSq := sigmaSq)
    (gamma := productJointProb alpha beta) (hGain := productBobGain h)
    (gGain := productEveGain g) (S := fun _ ↦ S)
    (fun _ ↦ nonempty_avgPowerStrategySet _ hp)
    (fun _ ↦ isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta) pBar)
    (fun _ ↦ convex_avgPowerStrategySet _ pBar) (fun _ _ hQ ↦ hQ.1) hsigma
    (productJointProb_nonneg (fun i ↦ (halpha i).le) (fun j ↦ (hbeta j).le))
    (fun k p ↦ (productBobGain_apply h k p).symm ▸ hH p.1)
    (fun k p ↦ (productEveGain_apply g k p).symm ▸ hG p.2)
  rw [isBayesianEquilibriumOn_iff] at hP
  refine ⟨P, isBayesianEquilibriumOn_iff.mpr ⟨hP.1, fun k Q hQ ↦ ?_⟩⟩
  have h1 := productTwoUserAvgUtility_eq_twoUserAvgUtility (alpha := alpha) (beta := beta)
    (k := k) (P := Function.update P k Q)
    (fun j n m ↦ by
      simp only [Function.update_of_ne (oppPlayer_ne_self k)]
      exact effectiveGain_nonneg (hG j) hsigma (hG m) ((hP.1 _).1 (n, m)))
    (fun i j n m ↦ by
      simp only [Function.update_of_ne (oppPlayer_ne_self k)]
      exact hdeg _ (hP.1 _) i j n m)
    (fun p ↦ by simpa only [Function.update_self] using hQ.1 p)
  have h2 := productTwoUserAvgUtility_eq_twoUserAvgUtility (alpha := alpha) (beta := beta)
    (k := k) (P := P)
    (fun j n m ↦ effectiveGain_nonneg (hG j) hsigma (hG m) ((hP.1 _).1 (n, m)))
    (fun i j n m ↦ hdeg _ (hP.1 _) i j n m) (fun p ↦ (hP.1 k).1 p)
  rw [h1, h2]; exact hP.2 k Q hQ

end SlaterKKTAndBestResponse

/-! ### Section IV Erratum 2: Literal KKT sign, strict dual multiplier, and subscript disproofs -/

section ErratumTwo

variable {L : Type*} [Fintype L]

/-- Literal printed KKT conditions (`main.tex` lines 255–267) with `+ \lambda \beta_j \alpha_i -
\nu_{ij} = 0` and $\lambda > 0$. -/
def IsLiteralPaperKKT (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (Pk : L × L → ℝ) (lam : ℝ) (nu : L × L → ℝ) : Prop :=
  Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
    (0 < lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
    (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
      (Function.update P k Pk) k (i, j) + lam * (beta j * alpha i) - nu (i, j) = 0) ∧
    lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
    ∀ p, nu p * Pk p = 0

/-- Definitional equality for `IsLiteralPaperKKT`. -/
theorem isLiteralPaperKKT_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (Pk : L × L → ℝ) (lam : ℝ) (nu : L × L → ℝ) :
    IsLiteralPaperKKT sigmaSq alpha beta h g pBar P k Pk lam nu =
      (Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
        (0 < lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
        (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k (i, j) + lam * (beta j * alpha i) - nu (i, j) = 0) ∧
        lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
        ∀ p, nu p * Pk p = 0) := by rfl

/-- Logical equivalence unfolding `IsLiteralPaperKKT`. -/
@[grind =] theorem isLiteralPaperKKT_iff {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {pBar : ℝ}
    {P : Fin 2 → L × L → ℝ} {k : Fin 2} {Pk : L × L → ℝ} {lam : ℝ} {nu : L × L → ℝ} :
    IsLiteralPaperKKT sigmaSq alpha beta h g pBar P k Pk lam nu ↔
      Pk ∈ avgPowerStrategySet (productJointProb alpha beta) pBar ∧
        (0 < lam ∧ ∀ i j, 0 ≤ nu (i, j)) ∧
        (∀ i j, productAvgUtilityPartialDeriv sigmaSq alpha beta h g
          (Function.update P k Pk) k (i, j) + lam * (beta j * alpha i) - nu (i, j) = 0) ∧
        lam * (∑ p : L × L, productJointProb alpha beta p * Pk p - pBar) = 0 ∧
        ∀ p, nu p * Pk p = 0 := Iff.rfl

/-- **Erratum 2 (KKT sign disproof)**: the literal signs `+ \lambda \beta_j \alpha_i - \nu_{ij}
= 0` in `\label{eq:24}` with $\lambda > 0$ (`\label{eq:26}`) admit no solution when `0 < pBar`. -/
theorem not_exists_literalPaperKKT [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} (hp : 0 < pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ¬ ∃ Pk lam nu, IsLiteralPaperKKT sigmaSq alpha beta h g pBar P k Pk lam nu := by
  rintro ⟨Pk, lam, nu, hfeas, ⟨hlam, _⟩, hstat, hcomp_lam, hcomp_nu⟩
  have hsum : ∑ p : L × L, productJointProb alpha beta p * Pk p = pBar :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomp_lam).resolve_left hlam.ne')
  have hex : ∃ p₀ : L × L, 0 < Pk p₀ := by
    by_contra! hle
    have h0 : ∑ p : L × L, productJointProb alpha beta p * Pk p ≤ 0 := Finset.sum_nonpos fun p _ ↦
      mul_nonpos_of_nonneg_of_nonpos (productJointProb_pos halpha hbeta p).le (hle p)
    linarith
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := hex
  have hnu₀ : nu (i₀, j₀) = 0 := (mul_eq_zero.mp (hcomp_nu (i₀, j₀))).resolve_right hp₀.ne'
  have hpos_deriv : 0 < productAvgUtilityPartialDeriv sigmaSq alpha beta h g
      (Function.update P k Pk) k (i₀, j₀) :=
    productAvgUtilityPartialDeriv_pos halpha hbeta hsigma hH hG
      (fun q ↦ by simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using hPopp q)
      (by simpa only [Function.update_self] using hfeas.1 (i₀, j₀))
      (fun n m ↦ by simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using hdeg i₀ j₀ n m)
  have hprob : 0 < lam * (beta j₀ * alpha i₀) := mul_pos hlam (mul_pos (hbeta j₀) (halpha i₀))
  have hs := hstat i₀ j₀; rw [hnu₀, sub_zero] at hs; linarith

/-- **Erratum 2 (strict $\nu_{ij} > 0$ disproof)**: requiring `0 < nu p` for all `p` (line 257)
is incompatible with `IsBestResponseKKT` whenever `0 < pBar` and strict degradedness holds. -/
theorem not_exists_strictDualNu_KKT [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} (hp : 0 < pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ¬ ∃ Pk lam nu,
      IsBestResponseKKT sigmaSq alpha beta h g pBar P k Pk lam nu ∧ ∀ p, 0 < nu p := by
  rintro ⟨Pk, lam, nu, hkkt, hnu_pos⟩
  have htight := (isBestResponseKKT_lambda_pos_and_budget_tight halpha hbeta hsigma hH hG hPopp
    hdeg hkkt).2
  have hex : ∃ p₀ : L × L, 0 < Pk p₀ := by
    by_contra! hle
    have h0 : ∑ i : L, ∑ j : L, beta j * alpha i * Pk (i, j) ≤ 0 := Finset.sum_nonpos fun i _ ↦
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (hbeta j) (halpha i)).le (hle (i, j))
    linarith
  obtain ⟨p₀, hp₀⟩ := hex
  have hcomp := hkkt.2.2.2.2 p₀; have hmul : 0 < nu p₀ * Pk p₀ := mul_pos (hnu_pos p₀) hp₀
  linarith

/-- Literal printed derivative expression in `\label{eq:24}` (line 261) with $g_i, g_n$ instead
of $g_j, g_m$. -/
noncomputable def literalSubscriptPartialDeriv (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (p : L × L) : ℝ :=
  ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
    (h p.1 / (sigmaSq + h n * P (oppPlayer k) (n, m) + h p.1 * P k p) -
      g p.1 / (sigmaSq + g n * P (oppPlayer k) (n, m) + g p.1 * P k p))

/-- Definitional equality for `literalSubscriptPartialDeriv`. -/
theorem literalSubscriptPartialDeriv_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (p : L × L) :
    literalSubscriptPartialDeriv sigmaSq alpha beta h g P k p =
      ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
        (h p.1 / (sigmaSq + h n * P (oppPlayer k) (n, m) + h p.1 * P k p) -
          g p.1 / (sigmaSq + g n * P (oppPlayer k) (n, m) + g p.1 * P k p)) := by rfl

/-- When `g p.1 ≠ g p.2`, `literalSubscriptPartialDeriv` differs from
`productAvgUtilityPartialDeriv` at `P = 0`. -/
theorem not_eq_literalSubscript_partialDeriv {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {k : Fin 2} {p : L × L} (hsigma : 0 < sigmaSq) (hgne : g p.1 ≠ g p.2)
    (hwt : ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 ≠ 0) :
    literalSubscriptPartialDeriv sigmaSq alpha beta h g 0 k p ≠
      productAvgUtilityPartialDeriv sigmaSq alpha beta h g 0 k p := by
  simp only [literalSubscriptPartialDeriv_def, productAvgUtilityPartialDeriv_def, Pi.zero_apply,
    mul_zero, add_zero]
  simp_rw [← Finset.sum_mul] at hwt ⊢
  intro heq; have hterm := mul_left_cancel₀ hwt heq
  exact hgne ((div_left_inj₀ hsigma.ne').mp (by linarith))

/-- Concrete Section V witness of Erratum 2's subscript mismatch in `\label{eq:24}`. -/
theorem secV_literalSubscript_ne_partialDeriv :
    literalSubscriptPartialDeriv 1 secVAlpha secVBeta secVH secVG 0 0 (0, 1) ≠
      productAvgUtilityPartialDeriv 1 secVAlpha secVBeta secVH secVG 0 0 (0, 1) := by
  refine not_eq_literalSubscript_partialDeriv one_pos ?_ ?_
  · simp; norm_num
  · simp

end ErratumTwo

end Papers.arxiv_2306_09209
