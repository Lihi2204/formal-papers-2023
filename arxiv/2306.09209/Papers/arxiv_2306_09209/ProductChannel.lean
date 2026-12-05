module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v1), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09209.BayesianGame
public import Papers.arxiv_2306_09209.ChannelModel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Product-State Channel Model, First-Order Calculus, and Section V Channel Parameters

This module formalizes the two-user product-state channel setup (`\label{eq:22}`) from Section IV
and the shared concrete channel parameters (`H_k = {2, 3.5}`, `G_k = {0.2, 0.3}`,
`\alpha_i = \beta_j = 0.5`, `\sigma^2 = 1`) from Section V of Rashid, Haddad, and Shah
(`arXiv:2306.09209v1`).

## Main declarations

- Product-state channel lifts and utilities (`\label{eq:22}`):
  `Papers.«arxiv-2306.09209».productJointProb`, `Papers.«arxiv-2306.09209».productBobGain`,
  `Papers.«arxiv-2306.09209».productEveGain`,
  `Papers.«arxiv-2306.09209».productTwoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility`,
  `Papers.«arxiv-2306.09209».continuousOn_productTwoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».concaveOn_productTwoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».strictConcaveOn_productTwoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».productAvgUtilityPartialDeriv`,
  `Papers.«arxiv-2306.09209».hasDerivAt_productTwoUserAvgUtility_coord`,
  `Papers.«arxiv-2306.09209».productAvgUtilityPartialDeriv_pos`.
- Section V canonical channel parameters: `Papers.«arxiv-2306.09209».secVAlpha`,
  `Papers.«arxiv-2306.09209».secVBeta`, `Papers.«arxiv-2306.09209».secVH`,
  `Papers.«arxiv-2306.09209».secVG`,
  `Papers.«arxiv-2306.09209».secV_strictDegraded_on_avgPowerStrategySet`,
  `Papers.«arxiv-2306.09209».secV_strictDegraded_of_pBar_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`):
- `\label{eq:22}` (lines 237–243) and `\label{eq:24}` (line 261): `productJointProb`,
  `productBobGain`, `productEveGain`, `productTwoUserAvgUtility`, `productAvgUtilityPartialDeriv`.
- Section V (lines 374–401): `secVAlpha`, `secVBeta`, `secVH`, `secVG`,
  `secV_strictDegraded_on_avgPowerStrategySet`.

-/

public section

namespace Papers.arxiv_2306_09209

open Set

/-! ### Section IV: Product-state channel model and first-order calculus (`\label{eq:22}`) -/

section ProductStateModel

variable {L : Type*}

/-- Joint state probability $\gamma_{(i,j)} = \beta_j \alpha_i$ on `L × L` (`\label{eq:22}`). -/
def productJointProb (alpha beta : L → ℝ) (p : L × L) : ℝ := beta p.2 * alpha p.1

/-- Definitional equality for `productJointProb`. -/
theorem productJointProb_def (alpha beta : L → ℝ) (p : L × L) :
    productJointProb alpha beta p = beta p.2 * alpha p.1 := by rfl

/-- Coordinatewise evaluation of `productJointProb`. -/
@[simp, grind =] theorem productJointProb_apply (alpha beta : L → ℝ) (p : L × L) :
    productJointProb alpha beta p = beta p.2 * alpha p.1 := by rfl

/-- Nonnegativity of `productJointProb` from nonnegative marginals. -/
theorem productJointProb_nonneg {alpha beta : L → ℝ}
    (halpha : ∀ i, 0 ≤ alpha i) (hbeta : ∀ j, 0 ≤ beta j) (p : L × L) :
    0 ≤ productJointProb alpha beta p := by
  rw [productJointProb_apply]; exact mul_nonneg (hbeta p.2) (halpha p.1)

/-- Strict positivity of `productJointProb` from positive marginals. -/
theorem productJointProb_pos {alpha beta : L → ℝ}
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j) (p : L × L) :
    0 < productJointProb alpha beta p := by
  rw [productJointProb_apply]; exact mul_pos (hbeta p.2) (halpha p.1)

/-- Bob channel-gain lift from $L$ to $L \times L$. -/
def productBobGain (h : L → ℝ) (_ : Fin 2) (p : L × L) : ℝ := h p.1

/-- Definitional equality for `productBobGain`. -/
theorem productBobGain_def (h : L → ℝ) : productBobGain h = fun _ p ↦ h p.1 := by rfl

/-- Coordinate evaluation of `productBobGain`. -/
@[simp, grind =] theorem productBobGain_apply (h : L → ℝ) (k : Fin 2) (p : L × L) :
    productBobGain h k p = h p.1 := by rfl

/-- Eve channel-gain lift from $L$ to $L \times L$. -/
def productEveGain (g : L → ℝ) (_ : Fin 2) (p : L × L) : ℝ := g p.2

/-- Definitional equality for `productEveGain`. -/
theorem productEveGain_def (g : L → ℝ) : productEveGain g = fun _ p ↦ g p.2 := by rfl

/-- Coordinate evaluation of `productEveGain`. -/
@[simp, grind =] theorem productEveGain_apply (g : L → ℝ) (k : Fin 2) (p : L × L) :
    productEveGain g k p = g p.2 := by rfl

variable [Fintype L]

/-- Product-state two-user average secrecy utility $\overline{U}_k(\mathbf{P}^k, \mathbf{P}^l)$
from `\label{eq:22}` (lines 240–242). -/
noncomputable def productTwoUserAvgUtility (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, beta m * alpha n * beta j * alpha i *
    degradedStateSecrecy (effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)))
      (effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m))) (P k (i, j))

/-- Definitional equality for `productTwoUserAvgUtility`. -/
theorem productTwoUserAvgUtility_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k P =
      ∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, beta m * alpha n * beta j * alpha i *
        degradedStateSecrecy (effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)))
          (effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m))) (P k (i, j)) := by rfl

/-- Identification of `productTwoUserAvgUtility` with `twoUserDegradedAvgUtility` on `L × L`. -/
theorem productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility
    (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (k : Fin 2) (P : Fin 2 → L × L → ℝ) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k P =
      twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k P := by
  rw [productTwoUserAvgUtility_def, twoUserDegradedAvgUtility_def]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [productJointProb_apply, productBobGain_apply, productEveGain_apply]; ring

/-- On nonnegative strategies with weak degradedness, `productTwoUserAvgUtility` equals
`twoUserAvgUtility`. -/
theorem productTwoUserAvgUtility_eq_twoUserAvgUtility
    {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {k : Fin 2} {P : Fin 2 → L × L → ℝ}
    (hE : ∀ j n m, 0 ≤ effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)))
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)))
    (hP : ∀ p, 0 ≤ P k p) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k P =
      twoUserAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k P := by
  rw [productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility]
  exact (twoUserAvgUtility_eq_twoUserDegradedAvgUtility
    (fun p q ↦ hE p.2 q.1 q.2) (fun p q ↦ hdeg p.1 p.2 q.1 q.2) hP).symm

private lemma continuousAt_finset_sum_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]; exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Joint continuity of `productTwoUserAvgUtility` on any product of nonnegative sets. -/
theorem continuousOn_productTwoUserAvgUtility {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {S : Fin 2 → Set (L × L → ℝ)} (hsigma : 0 < sigmaSq)
    (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ p, 0 ≤ Pk p) (k : Fin 2) :
    ContinuousOn (productTwoUserAvgUtility sigmaSq alpha beta h g k) (Set.pi Set.univ S) := by
  intro P hP; refine ContinuousAt.continuousWithinAt ?_
  have heq : productTwoUserAvgUtility sigmaSq alpha beta h g k = fun Q ↦
      ∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, beta m * alpha n * beta j * alpha i *
        degradedStateSecrecy (effectiveGain (h i) sigmaSq (h n) (Q (oppPlayer k) (n, m)))
          (effectiveGain (g j) sigmaSq (g m) (Q (oppPlayer k) (n, m))) (Q k (i, j)) :=
    funext fun Q ↦ productTwoUserAvgUtility_def ..
  rw [heq]
  refine continuousAt_finset_sum_prod _ fun m _ ↦ continuousAt_finset_sum_prod _ fun n _ ↦
    continuousAt_finset_sum_prod _ fun j _ ↦ continuousAt_finset_sum_prod _ fun i _ ↦
      continuousAt_const.mul ?_
  simp only [degradedStateSecrecy_def]
  have hPk := hS_nonneg k (P k) (hP k (mem_univ k)) (i, j)
  have hPl := hS_nonneg (oppPlayer k) (P (oppPlayer k)) (hP (oppPlayer k) (mem_univ _)) (n, m)
  have hcoord (l : Fin 2) (q : L × L) : ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦ Q l q) P :=
    ((continuous_apply q).comp (continuous_apply l)).continuousAt
  have hlog (c : L → ℝ) (hc : ∀ x, 0 ≤ c x) (a b : L) :
      ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦ Real.log (1 +
        effectiveGain (c a) sigmaSq (c b) (Q (oppPlayer k) (n, m)) * Q k (i, j))) P := by
    have hgain : ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦
        effectiveGain (c a) sigmaSq (c b) (Q (oppPlayer k) (n, m))) P := by
      simp only [effectiveGain_def]
      exact continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul (hcoord (oppPlayer k) (n, m))))
        (twoUserInterference_pos hsigma (hc b) hPl).ne'
    exact (continuousAt_const.add (hgain.mul (hcoord k (i, j)))).log
      (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (effectiveGain_nonneg (hc a) hsigma (hc b) hPl) hPk)).ne'
  exact (hlog h hH i n).sub (hlog g hG j m)

/-- Continuity of player `k`'s unilateral payoff section of `productTwoUserAvgUtility` on
`S ⊆ nonnegStrategySet` when `P (oppPlayer k)` is nonnegative. -/
theorem continuousOn_productTwoUserAvgUtility_update {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {S : Set (L × L → ℝ)} (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hS_nonneg : ∀ Pk ∈ S, ∀ p, 0 ≤ Pk p) (k : Fin 2) (P : Fin 2 → L × L → ℝ)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q) :
    ContinuousOn (fun Pk ↦
      productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk)) S := by
  classical
  let T : Fin 2 → Set (L × L → ℝ) := fun l ↦ if l = k then S else {P (oppPlayer k)}
  have hT : ∀ l, ∀ Q ∈ T l, ∀ p, 0 ≤ Q p := fun l Q hQ p ↦ by
    by_cases hlk : l = k
    · subst hlk; simp only [T, ↓reduceIte] at hQ; exact hS_nonneg Q hQ p
    · have hopp : l = oppPlayer k := by fin_cases k <;> fin_cases l <;> simp_all
      subst hopp; simp only [T, hlk, ↓reduceIte, mem_singleton_iff] at hQ; exact hQ ▸ hPopp p
  have hupd : Continuous (fun Pk : L × L → ℝ ↦ Function.update P k Pk) :=
    continuous_pi fun l ↦ if hlk : l = k then by subst hlk; simpa using continuous_id'
      else by simp_rw [Function.update_of_ne hlk]; exact continuous_const
  refine (continuousOn_productTwoUserAvgUtility hsigma hH hG hT k).comp hupd.continuousOn
    fun Pk hPk l _ ↦ ?_
  by_cases hlk : l = k
  · subst hlk; simpa only [T, ↓reduceIte, Function.update_self] using hPk
  · have hopp : l = oppPlayer k := by fin_cases k <;> fin_cases l <;> simp_all
    subst hopp; simp only [T, hlk, ↓reduceIte, Function.update_of_ne hlk, mem_singleton_iff]

/-- Weak concavity of player `k`'s unilateral section of `productTwoUserAvgUtility` on any
convex `S ⊆ nonnegStrategySet` under weak degradedness and nonnegative probabilities. -/
theorem concaveOn_productTwoUserAvgUtility {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {S : Set (L × L → ℝ)} (hS : Convex ℝ S) (hS_nonneg : ∀ Pk ∈ S, ∀ p, 0 ≤ Pk p)
    (hsigma : 0 < sigmaSq) (halpha : ∀ i, 0 ≤ alpha i) (hbeta : ∀ j, 0 ≤ beta j)
    (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j) (k : Fin 2) (P : Fin 2 → L × L → ℝ)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ConcaveOn ℝ S
      (fun Pk ↦ productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk)) := by
  refine (concaveOn_twoUserAvgUtility hS hS_nonneg hsigma (productJointProb_nonneg halpha hbeta)
    (fun _ p ↦ hH p.1) (fun _ p ↦ hG p.2) k P hPopp).congr fun Pk hPk ↦ ?_
  refine (productTwoUserAvgUtility_eq_twoUserAvgUtility ?_ ?_ fun p ↦ by
    simpa only [Function.update_self] using hS_nonneg Pk hPk p).symm
  · intro j n m; simp only [Function.update_of_ne (oppPlayer_ne_self k)]
    exact effectiveGain_nonneg (hG j) hsigma (hG m) (hPopp (n, m))
  · intro i j n m; simp only [Function.update_of_ne (oppPlayer_ne_self k)]; exact hdeg i j n m

/-- Strict concavity of player `k`'s unilateral section of `productTwoUserAvgUtility` on any
convex `S ⊆ nonnegStrategySet` under positive probabilities and strict degradedness. -/
theorem strictConcaveOn_productTwoUserAvgUtility [Nonempty L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {S : Set (L × L → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ Pk ∈ S, ∀ p, 0 ≤ Pk p) (halpha : ∀ i, 0 < alpha i)
    (hbeta : ∀ j, 0 < beta j) (k : Fin 2) (P : Fin 2 → L × L → ℝ)
    (hE : ∀ j n m, 0 ≤ effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)))
    (hdeg : ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    StrictConcaveOn ℝ S
      (fun Pk ↦
        productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk)) := by
  have hfun :
      (fun Pk ↦ productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk)) =
      fun Pk ↦ twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k (Function.update P k Pk) :=
    funext fun _ ↦ productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility ..
  rw [hfun]
  exact strictConcaveOn_twoUserDegradedAvgUtility hS hS_nonneg (productJointProb_pos halpha hbeta)
    k P (fun p q ↦ hE p.2 q.1 q.2) (fun p q ↦ hdeg p.1 p.2 q.1 q.2)

/-- First partial derivative $\frac{\partial \overline{U}_k(\mathbf{P})}{\partial P_{ij}^k}$
of `productTwoUserAvgUtility` (`\label{eq:24}` corrected with $g_j, g_m$). -/
noncomputable def productAvgUtilityPartialDeriv (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (p : L × L) : ℝ :=
  ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
    (h p.1 / (sigmaSq + h n * P (oppPlayer k) (n, m) + h p.1 * P k p) -
      g p.2 / (sigmaSq + g m * P (oppPlayer k) (n, m) + g p.2 * P k p))

/-- Definitional equality for `productAvgUtilityPartialDeriv`. -/
theorem productAvgUtilityPartialDeriv_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (p : L × L) :
    productAvgUtilityPartialDeriv sigmaSq alpha beta h g P k p =
      ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
        (h p.1 / (sigmaSq + h n * P (oppPlayer k) (n, m) + h p.1 * P k p) -
          g p.2 / (sigmaSq + g m * P (oppPlayer k) (n, m) + g p.2 * P k p)) := by rfl

/-- Identification of `productAvgUtilityPartialDeriv` with `avgUtilityPartialDeriv` on `L × L`. -/
theorem productAvgUtilityPartialDeriv_eq_avgUtilityPartialDeriv
    {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {p : L × L}
    (hB_den : ∀ n m, sigmaSq + h n * P (oppPlayer k) (n, m) ≠ 0)
    (hE_den : ∀ n m, sigmaSq + g m * P (oppPlayer k) (n, m) ≠ 0) :
    productAvgUtilityPartialDeriv sigmaSq alpha beta h g P k p =
      avgUtilityPartialDeriv sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) P k p := by
  rw [productAvgUtilityPartialDeriv_def, avgUtilityPartialDeriv_def]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [productJointProb_apply, productBobGain_apply, productEveGain_apply,
    degradedStateSecrecyDeriv_def,
    effectiveGain_div_one_add (hB_den n m), effectiveGain_div_one_add (hE_den n m)]; ring

/-- Coordinatewise derivative of `productTwoUserAvgUtility` equals
`productAvgUtilityPartialDeriv` (`\label{eq:24}`). -/
theorem hasDerivAt_productTwoUserAvgUtility_coord [DecidableEq L]
    {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {p : L × L}
    (hB_den : ∀ n m, sigmaSq + h n * P (oppPlayer k) (n, m) ≠ 0)
    (hE_den : ∀ n m, sigmaSq + g m * P (oppPlayer k) (n, m) ≠ 0)
    (hB : ∀ n m,
      1 + effectiveGain (h p.1) sigmaSq (h n) (P (oppPlayer k) (n, m)) * P k p ≠ 0)
    (hE : ∀ n m,
      1 + effectiveGain (g p.2) sigmaSq (g m) (P (oppPlayer k) (n, m)) * P k p ≠ 0) :
    HasDerivAt
      (fun x ↦ productTwoUserAvgUtility sigmaSq alpha beta h g k
        (Function.update P k (Function.update (P k) p x)))
      (productAvgUtilityPartialDeriv sigmaSq alpha beta h g P k p) (P k p) := by
  have hfun : (fun x ↦ productTwoUserAvgUtility sigmaSq alpha beta h g k
      (Function.update P k (Function.update (P k) p x))) =
      fun x ↦ twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k
        (Function.update P k (Function.update (P k) p x)) :=
    funext fun _ ↦ productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility ..
  rw [hfun, productAvgUtilityPartialDeriv_eq_avgUtilityPartialDeriv hB_den hE_den]
  exact hasDerivAt_twoUserDegradedAvgUtility_coord (fun q ↦ hB q.1 q.2) (fun q ↦ hE q.1 q.2)

/-- Strict positivity of `productAvgUtilityPartialDeriv` under strict degradedness. -/
theorem productAvgUtilityPartialDeriv_pos [Nonempty L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {P : Fin 2 → L × L → ℝ} {k : Fin 2} {p : L × L}
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j) (hsigma : 0 < sigmaSq)
    (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q) (hPk : 0 ≤ P k p)
    (hdeg : ∀ n m,
      effectiveGain (g p.2) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
        effectiveGain (h p.1) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    0 < productAvgUtilityPartialDeriv sigmaSq alpha beta h g P k p := by
  rw [productAvgUtilityPartialDeriv_eq_avgUtilityPartialDeriv
    (fun n m ↦ (twoUserInterference_pos hsigma (hH n) (hPopp (n, m))).ne')
    (fun n m ↦ (twoUserInterference_pos hsigma (hG m) (hPopp (n, m))).ne')]
  exact avgUtilityPartialDeriv_pos (productJointProb_pos halpha hbeta) hPk
    (fun q ↦ effectiveGain_nonneg (hG p.2) hsigma (hG q.2) (hPopp q)) (fun q ↦ hdeg q.1 q.2)

end ProductStateModel

/-! ### Section V: Shared concrete channel parameters ($L = 2$) -/

section SectionVParameters

/-- Section V Bob state probabilities $\alpha = [1/2, 1/2]$ on `Fin 2` (line 374). -/
noncomputable def secVAlpha : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional equality for `secVAlpha`. -/
theorem secVAlpha_def : secVAlpha = ![1 / 2, 1 / 2] := by rfl

@[simp, grind =] theorem secVAlpha_zero : secVAlpha 0 = 1 / 2 := by rfl
@[simp, grind =] theorem secVAlpha_one : secVAlpha 1 = 1 / 2 := by rfl

/-- Section V Eve state probabilities $\beta = [1/2, 1/2]$ on `Fin 2` (line 374). -/
noncomputable def secVBeta : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional equality for `secVBeta`. -/
theorem secVBeta_def : secVBeta = ![1 / 2, 1 / 2] := by rfl

@[simp, grind =] theorem secVBeta_zero : secVBeta 0 = 1 / 2 := by rfl
@[simp, grind =] theorem secVBeta_one : secVBeta 1 = 1 / 2 := by rfl

/-- Section V Bob channel gains $H_k = \{2, 3.5\}$ on `Fin 2` (line 374). -/
noncomputable def secVH : Fin 2 → ℝ := ![2, 7 / 2]

/-- Definitional equality for `secVH`. -/
theorem secVH_def : secVH = ![2, 7 / 2] := by rfl

@[simp, grind =] theorem secVH_zero : secVH 0 = 2 := by rfl
@[simp, grind =] theorem secVH_one : secVH 1 = 7 / 2 := by rfl

/-- Section V Eve channel gains $G_k = \{0.2, 0.3\}$ on `Fin 2` (line 374). -/
noncomputable def secVG : Fin 2 → ℝ := ![1 / 5, 3 / 10]

/-- Definitional equality for `secVG`. -/
theorem secVG_def : secVG = ![1 / 5, 3 / 10] := by rfl

@[simp, grind =] theorem secVG_zero : secVG 0 = 1 / 5 := by rfl
@[simp, grind =] theorem secVG_one : secVG 1 = 3 / 10 := by rfl

theorem secVAlpha_pos (i : Fin 2) : 0 < secVAlpha i := by fin_cases i <;> simp
theorem secVBeta_pos (j : Fin 2) : 0 < secVBeta j := by fin_cases j <;> simp
theorem secVH_pos (i : Fin 2) : 0 < secVH i := by fin_cases i <;> simp
theorem secVG_pos (j : Fin 2) : 0 < secVG j := by fin_cases j <;> simp

theorem secVH_bounds (i : Fin 2) : 2 ≤ secVH i ∧ secVH i ≤ 7 / 2 := by
  fin_cases i <;> simp <;> norm_num

theorem secVG_bounds (j : Fin 2) : 0 ≤ secVG j ∧ secVG j ≤ 3 / 10 := by
  fin_cases j <;> simp <;> norm_num

/-- Global strict degradedness on `avgPowerStrategySet (productJointProb secVAlpha secVBeta) pBar`
for the Section V channel model ($h = [2, 7/2]$, $g = [1/5, 3/10]$, $\sigma^2 = 1$) whenever
$\overline{P} \le 1 / 4$. -/
theorem secV_strictDegraded_of_pBar_le {pBar : ℝ} (hpBar : pBar ≤ 1 / 4)
    {P_opp : Fin 2 × Fin 2 → ℝ}
    (hPopp : P_opp ∈ avgPowerStrategySet (productJointProb secVAlpha secVBeta) pBar)
    (i j n m : Fin 2) :
    effectiveGain (secVG j) 1 (secVG m) (P_opp (n, m)) <
      effectiveGain (secVH i) 1 (secVH n) (P_opp (n, m)) := by
  have hp_nn : 0 ≤ P_opp (n, m) := hPopp.1 (n, m)
  have hwt : productJointProb secVAlpha secVBeta (n, m) = 1 / 4 := by
    rw [productJointProb_apply]; fin_cases n <;> fin_cases m <;> simp <;> norm_num
  have hp_le : P_opp (n, m) ≤ 1 := by
    have h1 := (Finset.single_le_sum (fun q _ ↦ mul_nonneg
      (productJointProb_pos secVAlpha_pos secVBeta_pos q).le (hPopp.1 q))
      (Finset.mem_univ (n, m))).trans (hPopp.2.trans hpBar)
    rw [hwt] at h1; linarith
  have hE_ub : effectiveGain (secVG j) 1 (secVG m) (P_opp (n, m)) ≤ 3 / 10 := by
    rw [effectiveGain_def]
    exact (div_le_self (secVG_bounds j).1
      (le_add_of_nonneg_right (mul_nonneg (secVG_bounds m).1 hp_nn))).trans (secVG_bounds j).2
  have hB_lb : 4 / 9 ≤ effectiveGain (secVH i) 1 (secVH n) (P_opp (n, m)) := by
    rw [effectiveGain_def]
    have hden_ub : 1 + secVH n * P_opp (n, m) ≤ 9 / 2 := by
      have := mul_le_mul (secVH_bounds n).2 hp_le hp_nn (by norm_num); linarith
    have hden_pos : 0 < 1 + secVH n * P_opp (n, m) :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith [(secVH_bounds n).1]) hp_nn)
    calc (4 / 9 : ℝ) = 2 / (9 / 2) := by norm_num
      _ ≤ secVH i / (9 / 2) := div_le_div_of_nonneg_right (secVH_bounds i).1 (by norm_num)
      _ ≤ secVH i / (1 + secVH n * P_opp (n, m)) :=
          div_le_div_of_nonneg_left (by linarith [(secVH_bounds i).1]) hden_pos hden_ub
  linarith

/-- Global strict degradedness on `avgPowerStrategySet (productJointProb secVAlpha secVBeta)
(1 / 4)` for the Section V channel model. -/
theorem secV_strictDegraded_on_avgPowerStrategySet {P_opp : Fin 2 × Fin 2 → ℝ}
    (hPopp : P_opp ∈ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4))
    (i j n m : Fin 2) :
    effectiveGain (secVG j) 1 (secVG m) (P_opp (n, m)) <
      effectiveGain (secVH i) 1 (secVH n) (P_opp (n, m)) :=
  secV_strictDegraded_of_pBar_le le_rfl hPopp i j n m

end SectionVParameters

end Papers.arxiv_2306_09209
