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

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2306_09209.EquilibriumExistence
public import Papers.arxiv_2306_09209.ProductChannel

import Mathlib.Data.Real.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Social Welfare, Centralized Social Optimum, and Price of Anarchy

This module formalizes Section IV-A (`\label{eq:27}`–`\label{eq:29}`) and the Section V strict
equilibrium inefficiency analysis of Rashid, Haddad, and Shah (`arXiv:2306.09209v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Social welfare and centralized social optimum (`\label{eq:27}`, `\label{eq:29}`)**:
   `twoUserSocialWelfare`, `twoUserDegradedSocialWelfare`, `productSocialWelfare`,
   `avgPowerProfileSet`, `continuousOn_twoUserSocialWelfare`, `exists_isMaxOn_twoUserSocialWelfare`,
   `socialOptimumRate`, `le_socialOptimumRate`, `exists_achieves_socialOptimumRate`,
   `socialOptimumRate_nonneg`, and `socialOptimumRate_pos`.
2. **Bayesian equilibrium set and Price of Anarchy (`\label{eq:28}`)**:
   `bayesianEquilibriumSet`, `isCompact_bayesianEquilibriumSet`, `priceOfAnarchy`,
   `bePriceOfAnarchy`, `exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy`,
   `bePriceOfAnarchy_nonneg`, `bePriceOfAnarchy_le_one`, `bePriceOfAnarchy_pos`, and
   `inefficiencyWitness_poa_lt_one`.
3. **Base-2 (`Log2`) social welfare, social optimum, and Price of Anarchy scale invariance**:
   `twoUserSocialWelfareLog2`, `socialOptimumRateLog2`, `bayesianEquilibriumSetLog2`,
   `bePriceOfAnarchyLog2`, `twoUserSocialWelfareLog2_eq_div_log_two`,
   `socialOptimumRateLog2_eq_div_log_two`, and `bePriceOfAnarchyLog2_eq_bePriceOfAnarchy`.

## Main declarations

- `Papers.«arxiv-2306.09209».twoUserSocialWelfare`,
  `Papers.«arxiv-2306.09209».productSocialWelfare`,
  `Papers.«arxiv-2306.09209».avgPowerProfileSet`, `Papers.«arxiv-2306.09209».socialOptimumRate`,
  `Papers.«arxiv-2306.09209».exists_isMaxOn_twoUserSocialWelfare`,
  `Papers.«arxiv-2306.09209».exists_achieves_socialOptimumRate`,
  `Papers.«arxiv-2306.09209».socialOptimumRate_pos`.
- `Papers.«arxiv-2306.09209».bayesianEquilibriumSet`, `Papers.«arxiv-2306.09209».bePriceOfAnarchy`,
  `Papers.«arxiv-2306.09209».exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy`,
  `Papers.«arxiv-2306.09209».bePriceOfAnarchy_nonneg`,
  `Papers.«arxiv-2306.09209».bePriceOfAnarchy_le_one`,
  `Papers.«arxiv-2306.09209».bePriceOfAnarchy_pos`,
  `Papers.«arxiv-2306.09209».inefficiencyWitness_poa_lt_one`.
- `Papers.«arxiv-2306.09209».twoUserSocialWelfareLog2`,
  `Papers.«arxiv-2306.09209».socialOptimumRateLog2`,
  `Papers.«arxiv-2306.09209».bePriceOfAnarchyLog2`,
  `Papers.«arxiv-2306.09209».bePriceOfAnarchyLog2_eq_bePriceOfAnarchy`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`):
- `\label{eq:27}` (lines 306–312): `twoUserSocialWelfare`, `twoUserDegradedSocialWelfare`,
  `productSocialWelfare`, `twoUserSocialWelfareLog2`.
- `\label{eq:28}` (lines 313–318): `bayesianEquilibriumSet`, `priceOfAnarchy`, `bePriceOfAnarchy`,
  `bePriceOfAnarchyLog2`, `bePriceOfAnarchyLog2_eq_bePriceOfAnarchy`,
  `exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy`, `bePriceOfAnarchy_nonneg`,
  `bePriceOfAnarchy_le_one`, `bePriceOfAnarchy_pos`.
- `\label{eq:29}` (lines 319–324): `avgPowerProfileSet`, `socialOptimumRate`,
  `socialOptimumRateLog2`, `exists_isMaxOn_twoUserSocialWelfare`,
  `exists_achieves_socialOptimumRate`, `socialOptimumRate_pos`.
- Section V, Figure 2c (lines 396–401): `inefficiencyWitnessBE_unique`,
  `inefficiencyWitness_poa_lt_one`.
-/

public section

namespace Papers.arxiv_2306_09209

open Pointwise Set

section SocialWelfareAndOptimum

variable {M : Type*} [Fintype M]

/-- Two-user ergodic secrecy social welfare $U_{\mathrm{sum}}(\mathbf{P}) =
\sum_{k=1}^2 \overline{U}_k(\mathbf{P})$ in natural-logarithm units. -/
noncomputable def twoUserSocialWelfare (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ k : Fin 2, twoUserAvgUtility sigmaSq gamma hGain gGain k P
theorem twoUserSocialWelfare_def (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ)
    (P : Fin 2 → M → ℝ) :
    twoUserSocialWelfare sigmaSq gamma hGain gGain P =
      ∑ k : Fin 2, twoUserAvgUtility sigmaSq gamma hGain gGain k P := by rfl
theorem twoUserSocialWelfare_eq_add (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ)
    (P : Fin 2 → M → ℝ) :
    twoUserSocialWelfare sigmaSq gamma hGain gGain P =
      twoUserAvgUtility sigmaSq gamma hGain gGain 0 P +
        twoUserAvgUtility sigmaSq gamma hGain gGain 1 P := by
  rw [twoUserSocialWelfare_def, Fin.sum_univ_two]

/-- Two-user degraded-channel ergodic secrecy social welfare without positive-part truncation. -/
noncomputable def twoUserDegradedSocialWelfare (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ k : Fin 2, twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P
theorem twoUserDegradedSocialWelfare_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) :
    twoUserDegradedSocialWelfare sigmaSq gamma hGain gGain P =
      ∑ k : Fin 2, twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P := by rfl
theorem twoUserDegradedSocialWelfare_eq_add (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) :
    twoUserDegradedSocialWelfare sigmaSq gamma hGain gGain P =
      twoUserDegradedAvgUtility sigmaSq gamma hGain gGain 0 P +
        twoUserDegradedAvgUtility sigmaSq gamma hGain gGain 1 P := by
  rw [twoUserDegradedSocialWelfare_def, Fin.sum_univ_two]

@[simp, grind =] theorem twoUserSocialWelfare_zero (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) : twoUserSocialWelfare sigmaSq gamma hGain gGain 0 = 0 := by
  simp [twoUserSocialWelfare_def, twoUserAvgUtility_def]
@[simp, grind =] theorem twoUserDegradedSocialWelfare_zero (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) :
    twoUserDegradedSocialWelfare sigmaSq gamma hGain gGain 0 = 0 := by
  simp [twoUserDegradedSocialWelfare_def, twoUserDegradedAvgUtility_def]

/-- Nonnegativity of user $k$'s ergodic secrecy utility under nonnegative state probabilities. -/
theorem twoUserAvgUtility_nonneg {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    (hgamma : ∀ i, 0 ≤ gamma i) (k : Fin 2) (P : Fin 2 → M → ℝ) :
    0 ≤ twoUserAvgUtility sigmaSq gamma hGain gGain k P := by
  rw [twoUserAvgUtility_def]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hgamma j) (hgamma i)) (singleStateSecrecy_nonneg _ _ _)

/-- Nonnegativity of `twoUserSocialWelfare` under nonnegative state probabilities. -/
theorem twoUserSocialWelfare_nonneg {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    (hgamma : ∀ i, 0 ≤ gamma i) (P : Fin 2 → M → ℝ) :
    0 ≤ twoUserSocialWelfare sigmaSq gamma hGain gGain P := by
  rw [twoUserSocialWelfare_def]
  exact Finset.sum_nonneg fun k _ ↦
    twoUserAvgUtility_nonneg (sigmaSq := sigmaSq) (hGain := hGain) (gGain := gGain) hgamma k P

/-- Under weak degradedness and nonnegative transmit powers, `twoUserSocialWelfare` coincides with
`twoUserDegradedSocialWelfare`. -/
theorem twoUserSocialWelfare_eq_twoUserDegradedSocialWelfare {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → M → ℝ}
    (hE : ∀ k i j,
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) ≤
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hP : ∀ k i, 0 ≤ P k i) :
    twoUserSocialWelfare sigmaSq gamma hGain gGain P =
      twoUserDegradedSocialWelfare sigmaSq gamma hGain gGain P := by
  rw [twoUserSocialWelfare_eq_add, twoUserDegradedSocialWelfare_eq_add,
    twoUserAvgUtility_eq_twoUserDegradedAvgUtility (hE 0) (hdeg 0) (hP 0),
    twoUserAvgUtility_eq_twoUserDegradedAvgUtility (hE 1) (hdeg 1) (hP 1)]

/-- Product-state two-user social welfare on $L \times L$ built on `productJointProb`,
`productBobGain`, and `productEveGain`. -/
noncomputable def productSocialWelfare {L : Type*} [Fintype L] (sigmaSq : ℝ)
    (alpha beta h g : L → ℝ) (P : Fin 2 → L × L → ℝ) : ℝ :=
  twoUserSocialWelfare sigmaSq (productJointProb alpha beta) (productBobGain h) (productEveGain g) P
theorem productSocialWelfare_def {L : Type*} [Fintype L] (sigmaSq : ℝ)
    (alpha beta h g : L → ℝ) (P : Fin 2 → L × L → ℝ) :
    productSocialWelfare sigmaSq alpha beta h g P =
      twoUserSocialWelfare sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) P := by rfl

/-- Under weak degradedness and nonnegative transmit powers on $L \times L$,
`productSocialWelfare` equals both `twoUserDegradedSocialWelfare` and the sum of
`productTwoUserAvgUtility` across both users. -/
theorem productSocialWelfare_eq_degraded_sums {L : Type*} [Fintype L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {P : Fin 2 → L × L → ℝ}
    (hE : ∀ k (p q : L × L), 0 ≤ effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q))
    (hdeg : ∀ k (p q : L × L),
      effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q) ≤
        effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
    (hP : ∀ k p, 0 ≤ P k p) :
    productSocialWelfare sigmaSq alpha beta h g P =
      twoUserDegradedSocialWelfare sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) P ∧
      productSocialWelfare sigmaSq alpha beta h g P =
        ∑ k : Fin 2, productTwoUserAvgUtility sigmaSq alpha beta h g k P := by
  have h1 : productSocialWelfare sigmaSq alpha beta h g P =
      twoUserDegradedSocialWelfare sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) P := by
    rw [productSocialWelfare_def]
    exact twoUserSocialWelfare_eq_twoUserDegradedSocialWelfare
      (fun k p q ↦ by simpa only [productEveGain_apply] using hE k p q)
      (fun k p q ↦ by simpa only [productEveGain_apply, productBobGain_apply] using hdeg k p q) hP
  refine ⟨h1, ?_⟩
  rw [h1, twoUserDegradedSocialWelfare_def]
  exact Finset.sum_congr rfl fun k _ ↦
    (productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility sigmaSq alpha beta h g k P).symm

/-- Joint average-power feasible profile set
$\{\mathbf{P} : \forall k, P^k \ge 0 \land \sum_i \gamma_i P_i^k \le \overline{P}^k\}$. -/
def avgPowerProfileSet (gamma : M → ℝ) (pBar : Fin 2 → ℝ) : Set (Fin 2 → M → ℝ) :=
  Set.pi Set.univ (fun k ↦ avgPowerStrategySet gamma (pBar k))
theorem avgPowerProfileSet_def (gamma : M → ℝ) (pBar : Fin 2 → ℝ) :
    avgPowerProfileSet gamma pBar =
      Set.pi Set.univ (fun k ↦ avgPowerStrategySet gamma (pBar k)) := by rfl
@[simp, grind =] theorem mem_avgPowerProfileSet_iff {gamma : M → ℝ} {pBar : Fin 2 → ℝ}
    {P : Fin 2 → M → ℝ} :
    P ∈ avgPowerProfileSet gamma pBar ↔ ∀ k, P k ∈ avgPowerStrategySet gamma (pBar k) := by
  simp [avgPowerProfileSet_def]
theorem nonempty_avgPowerProfileSet {gamma : M → ℝ} {pBar : Fin 2 → ℝ} (hp : ∀ k, 0 ≤ pBar k) :
    (avgPowerProfileSet gamma pBar).Nonempty :=
  ⟨0, mem_avgPowerProfileSet_iff.mpr fun k ↦ ⟨fun _ ↦ le_rfl, by simpa using hp k⟩⟩
theorem convex_avgPowerProfileSet (gamma : M → ℝ) (pBar : Fin 2 → ℝ) :
    Convex ℝ (avgPowerProfileSet gamma pBar) := by
  rw [avgPowerProfileSet_def]; exact convex_pi fun k _ ↦ convex_avgPowerStrategySet gamma (pBar k)
theorem isClosed_avgPowerProfileSet (gamma : M → ℝ) (pBar : Fin 2 → ℝ) :
    IsClosed (avgPowerProfileSet gamma pBar) := by
  rw [avgPowerProfileSet_def]
  exact isClosed_set_pi fun k _ ↦ isClosed_avgPowerStrategySet gamma (pBar k)
theorem isCompact_avgPowerProfileSet {gamma : M → ℝ} (hgamma : ∀ i, 0 < gamma i)
    (pBar : Fin 2 → ℝ) : IsCompact (avgPowerProfileSet gamma pBar) := by
  rw [avgPowerProfileSet_def]
  exact isCompact_univ_pi fun k ↦ isCompact_avgPowerStrategySet hgamma (pBar k)

private lemma continuousAt_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun x ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_twoUserAvgUtility_at {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    {P : Fin 2 → M → ℝ} (hP : ∀ k i, 0 ≤ P k i) (k : Fin 2) :
    ContinuousAt (twoUserAvgUtility sigmaSq gamma hGain gGain k) P := by
  rw [show twoUserAvgUtility sigmaSq gamma hGain gGain k = fun Q ↦
      ∑ j : M, ∑ i : M, gamma j * gamma i * singleStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (Q (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (Q (oppPlayer k) j))
        (Q k i) from funext fun Q ↦ twoUserAvgUtility_def sigmaSq gamma hGain gGain k Q]
  refine continuousAt_finset_sum_loc Finset.univ fun j _ ↦
    continuousAt_finset_sum_loc Finset.univ fun i _ ↦ ContinuousAt.mul continuousAt_const ?_
  simp only [singleStateSecrecy_def, posPart_def]
  have hcoord (l : Fin 2) (m : M) : ContinuousAt (fun Q : Fin 2 → M → ℝ ↦ Q l m) P :=
    ((continuous_apply m).comp (continuous_apply l)).continuousAt
  have hcontLog (gain : Fin 2 → M → ℝ) (hgain : ∀ l m, 0 ≤ gain l m) :
      ContinuousAt (fun Q : Fin 2 → M → ℝ ↦ Real.log (1 +
        effectiveGain (gain k i) sigmaSq (gain (oppPlayer k) j) (Q (oppPlayer k) j) *
          Q k i)) P := by
    have hden :=
      (twoUserInterference_pos hsigma (hgain (oppPlayer k) j) (hP (oppPlayer k) j)).ne'
    have hzeta := effectiveGain_nonneg (hgain k i) hsigma (hgain (oppPlayer k) j)
      (hP (oppPlayer k) j)
    have hZ : ContinuousAt (fun Q : Fin 2 → M → ℝ ↦
        effectiveGain (gain k i) sigmaSq (gain (oppPlayer k) j) (Q (oppPlayer k) j)) P := by
      simp only [effectiveGain_def]
      exact continuousAt_const.div
        (continuousAt_const.add (continuousAt_const.mul (hcoord (oppPlayer k) j))) hden
    exact (continuousAt_const.add (hZ.mul (hcoord k i))).log
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hzeta (hP k i))).ne'
  exact continuousAt_const.max ((hcontLog hGain hH).sub (hcontLog gGain hG))

/-- Joint continuity of `twoUserSocialWelfare` on `avgPowerProfileSet gamma pBar`. -/
theorem continuousOn_twoUserSocialWelfare {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} (pBar : Fin 2 → ℝ)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ContinuousOn (twoUserSocialWelfare sigmaSq gamma hGain gGain)
      (avgPowerProfileSet gamma pBar) := by
  intro P hP
  have hP0 : ∀ k i, 0 ≤ P k i := fun k i ↦ ((mem_avgPowerProfileSet_iff.mp hP) k).1 i
  rw [show twoUserSocialWelfare sigmaSq gamma hGain gGain = fun Q ↦
      twoUserAvgUtility sigmaSq gamma hGain gGain 0 Q +
        twoUserAvgUtility sigmaSq gamma hGain gGain 1 Q from
    funext fun Q ↦ twoUserSocialWelfare_eq_add sigmaSq gamma hGain gGain Q]
  exact ((continuousAt_twoUserAvgUtility_at hsigma hH hG hP0 0).add
    (continuousAt_twoUserAvgUtility_at hsigma hH hG hP0 1)).continuousWithinAt

/-- Centralized social optimum rate $C_{\mathrm{sum}}^{\mathrm{OPT}} =
\sup_{\mathbf{P} \in \mathrm{avgPowerProfileSet}} U_{\mathrm{sum}}(\mathbf{P})$ in nats/s/Hz. -/
noncomputable def socialOptimumRate (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (pBar : Fin 2 → ℝ) : ℝ :=
  sSup (twoUserSocialWelfare sigmaSq gamma hGain gGain '' avgPowerProfileSet gamma pBar)

theorem socialOptimumRate_def (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ)
    (pBar : Fin 2 → ℝ) :
    socialOptimumRate sigmaSq gamma hGain gGain pBar =
      sSup (twoUserSocialWelfare sigmaSq gamma hGain gGain '' avgPowerProfileSet gamma pBar) := by
  rfl

private lemma unifStrategy_mem_and_utility_pos [Nonempty M] {sigmaSq pBarK : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} (hpk : 0 < pBarK) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hG : ∀ k i, 0 ≤ gGain k i) (k : Fin 2) (P : Fin 2 → M → ℝ)
    (hPopp : ∀ j, 0 ≤ P (oppPlayer k) j)
    (hdeg : ∀ i j, effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
      effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    (fun _ : M ↦ pBarK / ∑ i : M, gamma i) ∈ avgPowerStrategySet gamma pBarK ∧
      0 < twoUserAvgUtility sigmaSq gamma hGain gGain k
        (Function.update P k (fun _ : M ↦ pBarK / ∑ i : M, gamma i)) := by
  have hS : 0 < ∑ i : M, gamma i := Finset.sum_pos (fun i _ ↦ hgamma i) Finset.univ_nonempty
  refine ⟨⟨fun _ ↦ (div_pos hpk hS).le, ?_⟩, ?_⟩
  · rw [← Finset.sum_mul, mul_div_cancel₀ _ hS.ne']
  · rw [twoUserAvgUtility_def]
    refine Finset.sum_pos (fun j _ ↦ Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
      Finset.univ_nonempty
    simp only [Function.update_self, Function.update_of_ne (oppPlayer_ne_self k)]
    have hE := effectiveGain_nonneg (hG k i) hsigma (hG (oppPlayer k) j) (hPopp j)
    rw [singleStateSecrecy_eq_degradedStateSecrecy hE (hdeg i j).le (div_pos hpk hS).le]
    exact mul_pos (mul_pos (hgamma j) (hgamma i))
      (degradedStateSecrecy_pos hE (hdeg i j) (div_pos hpk hS))

section OptimumAndPoA

variable {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {pBar : Fin 2 → ℝ}

/-- Existence of a centralized social-welfare maximizer on `avgPowerProfileSet`. -/
theorem exists_isMaxOn_twoUserSocialWelfare (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ∃ P ∈ avgPowerProfileSet gamma pBar,
      IsMaxOn (twoUserSocialWelfare sigmaSq gamma hGain gGain)
        (avgPowerProfileSet gamma pBar) P :=
  (isCompact_avgPowerProfileSet hgamma pBar).exists_isMaxOn (nonempty_avgPowerProfileSet hp)
    (continuousOn_twoUserSocialWelfare pBar hsigma hH hG)

theorem bddAbove_twoUserSocialWelfare (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    BddAbove (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
      avgPowerProfileSet gamma pBar) := by
  obtain ⟨P, _, hmax⟩ := exists_isMaxOn_twoUserSocialWelfare hp hgamma hsigma hH hG
  exact ⟨twoUserSocialWelfare sigmaSq gamma hGain gGain P, fun _ ⟨_, hQ, hq⟩ ↦ hq ▸ hmax hQ⟩

/-- Every feasible joint power profile achieves at most `socialOptimumRate`. -/
theorem le_socialOptimumRate (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    {P : Fin 2 → M → ℝ} (hP : P ∈ avgPowerProfileSet gamma pBar) :
    twoUserSocialWelfare sigmaSq gamma hGain gGain P ≤
      socialOptimumRate sigmaSq gamma hGain gGain pBar := by
  rw [socialOptimumRate_def]
  exact le_csSup (bddAbove_twoUserSocialWelfare hp hgamma hsigma hH hG) ⟨P, hP, rfl⟩

/-- Attainment of `socialOptimumRate` by a feasible joint power profile in `avgPowerProfileSet`. -/
theorem exists_achieves_socialOptimumRate (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ∃ P ∈ avgPowerProfileSet gamma pBar,
      IsMaxOn (twoUserSocialWelfare sigmaSq gamma hGain gGain)
        (avgPowerProfileSet gamma pBar) P ∧
      twoUserSocialWelfare sigmaSq gamma hGain gGain P =
        socialOptimumRate sigmaSq gamma hGain gGain pBar := by
  obtain ⟨P, hP, hmax⟩ := exists_isMaxOn_twoUserSocialWelfare hp hgamma hsigma hH hG
  refine ⟨P, hP, hmax, le_antisymm (le_socialOptimumRate hp hgamma hsigma hH hG hP) ?_⟩
  rw [socialOptimumRate_def]
  exact csSup_le ((nonempty_avgPowerProfileSet hp).image _) fun _ ⟨_, hQ, hq⟩ ↦ hq ▸ hmax hQ

/-- Nonnegativity of `socialOptimumRate`. -/
theorem socialOptimumRate_nonneg (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    0 ≤ socialOptimumRate sigmaSq gamma hGain gGain pBar := by
  have h0 : (0 : Fin 2 → M → ℝ) ∈ avgPowerProfileSet gamma pBar :=
    mem_avgPowerProfileSet_iff.mpr fun k ↦ ⟨fun _ ↦ le_rfl, by simpa using hp k⟩
  simpa only [twoUserSocialWelfare_zero] using
    le_socialOptimumRate hp hgamma hsigma hH hG (P := 0) h0

/-- Strict positivity of `socialOptimumRate` when at least one user has a strictly positive average
power budget and single-user channels satisfy $G_{ki} < H_{ki}$. -/
theorem socialOptimumRate_pos [Nonempty M] (hp : ∀ k, 0 ≤ pBar k) (hp_pos : 0 < pBar 0 ∨ 0 < pBar 1)
    (hgamma : ∀ i, 0 < gamma i) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hdeg : ∀ k i, gGain k i < hGain k i) :
    0 < socialOptimumRate sigmaSq gamma hGain gGain pBar := by
  obtain ⟨k, hpk⟩ : ∃ k : Fin 2, 0 < pBar k := hp_pos.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  obtain ⟨hPk_mem, hU_pos⟩ := unifStrategy_mem_and_utility_pos (hGain := hGain) hpk hgamma hsigma
    hG k 0 (fun _ ↦ le_rfl) fun i j ↦ by
      simp only [effectiveGain_def, Pi.zero_apply, mul_zero, add_zero]
      exact div_lt_div_of_pos_right (hdeg k i) hsigma
  let P := Function.update (0 : Fin 2 → M → ℝ) k (fun _ : M ↦ pBar k / ∑ i : M, gamma i)
  have hP_mem : P ∈ avgPowerProfileSet gamma pBar := mem_avgPowerProfileSet_iff.mpr fun l ↦ by
    by_cases hl : l = k
    · subst hl; simpa only [P, Function.update_self] using hPk_mem
    · simp [P, hl, hp l]
  have hother := twoUserAvgUtility_nonneg (sigmaSq := sigmaSq) (hGain := hGain) (gGain := gGain)
    (fun i ↦ (hgamma i).le) (oppPlayer k) P
  have hw_pos : 0 < twoUserSocialWelfare sigmaSq gamma hGain gGain P := by
    rw [twoUserSocialWelfare_eq_add]; fin_cases k
    · exact add_pos_of_pos_of_nonneg hU_pos hother
    · exact add_pos_of_nonneg_of_pos hother hU_pos
  exact hw_pos.trans_le (le_socialOptimumRate hp hgamma hsigma hH hG hP_mem)

end OptimumAndPoA

/-! ### Bayesian equilibrium set and Price of Anarchy -/

/-- Set of pure-strategy Bayesian equilibria on `fun k ↦ avgPowerStrategySet gamma (pBar k)`. -/
def bayesianEquilibriumSet (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (pBar : Fin 2 → ℝ) : Set (Fin 2 → M → ℝ) :=
  {P | IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
    (twoUserAvgUtility sigmaSq gamma hGain gGain) P}

theorem bayesianEquilibriumSet_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (pBar : Fin 2 → ℝ) :
    bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar =
      {P | IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
        (twoUserAvgUtility sigmaSq gamma hGain gGain) P} := by rfl

@[simp, grind =] theorem mem_bayesianEquilibriumSet_iff {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {pBar : Fin 2 → ℝ} {P : Fin 2 → M → ℝ} :
    P ∈ bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar ↔
      IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
        (twoUserAvgUtility sigmaSq gamma hGain gGain) P := by rfl

theorem bayesianEquilibriumSet_subset_avgPowerProfileSet (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (pBar : Fin 2 → ℝ) :
    bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar ⊆ avgPowerProfileSet gamma pBar :=
  fun _ hP ↦ mem_avgPowerProfileSet_iff.mpr (isBayesianEquilibriumOn_iff.mp hP).1

/-- Ratio $R_{\mathrm{sum}}^{\mathrm{BE}} / C_{\mathrm{sum}}^{\mathrm{OPT}}$ between equilibrium
sum rate and centralized social optimum rate. -/
noncomputable def priceOfAnarchy (rBE cOpt : ℝ) : ℝ := rBE / cOpt

theorem priceOfAnarchy_def (rBE cOpt : ℝ) : priceOfAnarchy rBE cOpt = rBE / cOpt := by rfl

/-- Worst-case Bayesian equilibrium Price of Anarchy
$\mathrm{PoA} = \inf_{\mathbf{P} \in \mathrm{BE}} U_{\mathrm{sum}}(\mathbf{P}) /
C_{\mathrm{sum}}^{\mathrm{OPT}}$ on `avgPowerStrategySet`. -/
noncomputable def bePriceOfAnarchy (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (pBar : Fin 2 → ℝ) : ℝ :=
  priceOfAnarchy
    (sInf (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
      bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar))
    (socialOptimumRate sigmaSq gamma hGain gGain pBar)

theorem bePriceOfAnarchy_def (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ)
    (pBar : Fin 2 → ℝ) :
    bePriceOfAnarchy sigmaSq gamma hGain gGain pBar =
      sInf (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
        bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) /
        socialOptimumRate sigmaSq gamma hGain gGain pBar := by rfl

section PoAProperties

variable {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {pBar : Fin 2 → ℝ}

/-- Nonemptiness of `bayesianEquilibriumSet` via Debreu–Glicksberg–Fan. -/
theorem nonempty_bayesianEquilibriumSet (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    (bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar).Nonempty :=
  exists_isBayesianEquilibriumOn_twoUser
    (fun k ↦ nonempty_avgPowerStrategySet gamma (hp k))
    (fun k ↦ isCompact_avgPowerStrategySet hgamma (pBar k))
    (fun k ↦ convex_avgPowerStrategySet gamma (pBar k))
    (fun _ _ hPk ↦ hPk.1) hsigma (fun i ↦ (hgamma i).le) hH hG

/-- Compactness of `bayesianEquilibriumSet` in the product topology on `Fin 2 → M → ℝ`. -/
theorem isCompact_bayesianEquilibriumSet (hgamma : ∀ i, 0 < gamma i) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    IsCompact (bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) := by
  let K := avgPowerProfileSet gamma pBar
  have hK_comp : IsCompact K := isCompact_avgPowerProfileSet hgamma pBar
  have hcontU (k : Fin 2) :
      ContinuousOn (twoUserAvgUtility sigmaSq gamma hGain gGain k) K := fun P hP ↦
    (continuousAt_twoUserAvgUtility_at hsigma hH hG
      (fun l i ↦ ((mem_avgPowerProfileSet_iff.mp hP) l).1 i) k).continuousWithinAt
  have hcontUpd (k : Fin 2) (Pk : M → ℝ) (hPk : Pk ∈ avgPowerStrategySet gamma (pBar k)) :
      ContinuousOn (fun P : Fin 2 → M → ℝ ↦
        twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk)) K := by
    have hmap : Continuous (fun P : Fin 2 → M → ℝ ↦ Function.update P k Pk) :=
      continuous_pi fun l ↦ by
        by_cases hlk : l = k
        · subst hlk; simpa only [Function.update_self] using continuous_const
        · simpa only [Function.update_of_ne hlk] using continuous_apply l
    refine (hcontU k).comp hmap.continuousOn fun P hP ↦ mem_avgPowerProfileSet_iff.mpr fun l ↦ ?_
    by_cases hlk : l = k
    · subst hlk; simpa only [Function.update_self] using hPk
    · simpa only [Function.update_of_ne hlk] using (mem_avgPowerProfileSet_iff.mp hP) l
  let Bsub : Set ↥K := ⋂ k : Fin 2, ⋂ Pk : ↥(avgPowerStrategySet gamma (pBar k)),
    {x : ↥K | twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update x.1 k Pk.1) ≤
      twoUserAvgUtility sigmaSq gamma hGain gGain k x.1}
  have hBsub_closed : IsClosed Bsub :=
    isClosed_iInter fun k ↦ isClosed_iInter fun Pk ↦
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp (hcontUpd k Pk.1 Pk.2))
        (continuousOn_iff_continuous_domRestrict.mp (hcontU k))
  have hBsub_comp : IsCompact Bsub :=
    (isCompact_iff_isCompact_univ.mp hK_comp).of_isClosed_subset hBsub_closed (subset_univ _)
  have himg : Subtype.val '' Bsub = bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar := by
    ext P
    simp only [Bsub, mem_image, Subtype.exists, mem_iInter, mem_ofPred_eq, Subtype.forall,
      mem_bayesianEquilibriumSet_iff, isBayesianEquilibriumOn_iff, ← mem_avgPowerProfileSet_iff]
    exact ⟨fun ⟨_, ha, hbr, rfl⟩ ↦ ⟨ha, hbr⟩, fun ⟨hP, hbr⟩ ↦ ⟨P, hP, hbr, rfl⟩⟩
  rw [← himg]
  exact hBsub_comp.image continuous_subtype_val

theorem bddBelow_bayesianEquilibriumSet_welfare (hgamma : ∀ i, 0 ≤ gamma i) :
    BddBelow (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
      bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) :=
  ⟨0, fun _ ⟨P, _, hP⟩ ↦ hP ▸ twoUserSocialWelfare_nonneg hgamma P⟩

/-- Existence of a pure-strategy Bayesian equilibrium attaining the minimum equilibrium social
welfare and achieving `bePriceOfAnarchy`. -/
theorem exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy (hp : ∀ k, 0 ≤ pBar k)
    (hgamma : ∀ i, 0 < gamma i) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ∃ Pbe : Fin 2 → M → ℝ,
      IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
        (twoUserAvgUtility sigmaSq gamma hGain gGain) Pbe ∧
      IsMinOn (twoUserSocialWelfare sigmaSq gamma hGain gGain)
        (bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) Pbe ∧
      twoUserSocialWelfare sigmaSq gamma hGain gGain Pbe =
        sInf (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
          bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) ∧
      priceOfAnarchy (twoUserSocialWelfare sigmaSq gamma hGain gGain Pbe)
          (socialOptimumRate sigmaSq gamma hGain gGain pBar) =
        bePriceOfAnarchy sigmaSq gamma hGain gGain pBar := by
  have hcomp := isCompact_bayesianEquilibriumSet (pBar := pBar) hgamma hsigma hH hG
  have hne := nonempty_bayesianEquilibriumSet hp hgamma hsigma hH hG
  have hcont := (continuousOn_twoUserSocialWelfare (gamma := gamma) pBar hsigma hH hG).mono
    (bayesianEquilibriumSet_subset_avgPowerProfileSet sigmaSq gamma hGain gGain pBar)
  obtain ⟨Pbe, hPbe, hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hsInf : twoUserSocialWelfare sigmaSq gamma hGain gGain Pbe =
      sInf (twoUserSocialWelfare sigmaSq gamma hGain gGain ''
        bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar) :=
    le_antisymm
      (le_csInf (hne.image _) fun _ ⟨_, hQ, hq⟩ ↦ hq ▸ hmin hQ)
      (csInf_le (bddBelow_bayesianEquilibriumSet_welfare (fun i ↦ (hgamma i).le)) ⟨Pbe, hPbe, rfl⟩)
  refine ⟨Pbe, hPbe, hmin, hsInf, ?_⟩
  rw [bePriceOfAnarchy_def, priceOfAnarchy_def, hsInf]

/-- When `Pbe` is the unique Bayesian equilibrium on `avgPowerStrategySet`, `bePriceOfAnarchy`
equals `twoUserSocialWelfare ... Pbe / socialOptimumRate ...`. -/
theorem bePriceOfAnarchy_eq_of_unique {Pbe : Fin 2 → M → ℝ}
    (hPbe : IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
      (twoUserAvgUtility sigmaSq gamma hGain gGain) Pbe)
    (huniq : ∀ Q, IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
      (twoUserAvgUtility sigmaSq gamma hGain gGain) Q → Q = Pbe) :
    bePriceOfAnarchy sigmaSq gamma hGain gGain pBar =
      twoUserSocialWelfare sigmaSq gamma hGain gGain Pbe /
        socialOptimumRate sigmaSq gamma hGain gGain pBar := by
  have hset : bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar = {Pbe} := by
    ext Q; simp only [mem_bayesianEquilibriumSet_iff, mem_singleton_iff]
    exact ⟨huniq Q, fun h ↦ h ▸ hPbe⟩
  rw [bePriceOfAnarchy_def, hset, image_singleton, csInf_singleton]

/-- Nonnegativity of `bePriceOfAnarchy` when `0 < socialOptimumRate`. -/
theorem bePriceOfAnarchy_nonneg (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hcOpt : 0 < socialOptimumRate sigmaSq gamma hGain gGain pBar) :
    0 ≤ bePriceOfAnarchy sigmaSq gamma hGain gGain pBar := by
  obtain ⟨Pbe, _, _, _, hpoa⟩ :=
    exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy hp hgamma hsigma hH hG
  rw [← hpoa, priceOfAnarchy_def]
  exact div_nonneg (twoUserSocialWelfare_nonneg (fun i ↦ (hgamma i).le) Pbe) hcOpt.le

/-- Upper bound `bePriceOfAnarchy ≤ 1` when `0 < socialOptimumRate`. -/
theorem bePriceOfAnarchy_le_one (hp : ∀ k, 0 ≤ pBar k) (hgamma : ∀ i, 0 < gamma i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hcOpt : 0 < socialOptimumRate sigmaSq gamma hGain gGain pBar) :
    bePriceOfAnarchy sigmaSq gamma hGain gGain pBar ≤ 1 := by
  obtain ⟨Pbe, hPbe, _, _, hpoa⟩ :=
    exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy hp hgamma hsigma hH hG
  rw [← hpoa, priceOfAnarchy_def]
  exact (div_le_one hcOpt).mpr (le_socialOptimumRate hp hgamma hsigma hH hG
    (bayesianEquilibriumSet_subset_avgPowerProfileSet sigmaSq gamma hGain gGain pBar hPbe))

/-- Strict positivity `0 < bePriceOfAnarchy` when at least one player has a strictly positive
average power budget and the channel is strictly degraded on `avgPowerProfileSet`. -/
theorem bePriceOfAnarchy_pos [Nonempty M] (hp : ∀ k, 0 ≤ pBar k)
    (hp_pos : 0 < pBar 0 ∨ 0 < pBar 1) (hgamma : ∀ i, 0 < gamma i) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hdeg : ∀ P ∈ avgPowerProfileSet gamma pBar, ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    0 < bePriceOfAnarchy sigmaSq gamma hGain gGain pBar := by
  obtain ⟨Pbe, hPbe, _, _, hpoa⟩ :=
    exists_isBayesianEquilibriumOn_achieving_bePriceOfAnarchy hp hgamma hsigma hH hG
  have hPbe_mem := bayesianEquilibriumSet_subset_avgPowerProfileSet sigmaSq gamma hGain gGain pBar
    hPbe
  obtain ⟨k, hpk⟩ : ∃ k : Fin 2, 0 < pBar k := hp_pos.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
  obtain ⟨hPk_mem, hdev_pos⟩ := unifStrategy_mem_and_utility_pos (hGain := hGain) hpk hgamma hsigma
    hG k Pbe ((mem_avgPowerProfileSet_iff.mp hPbe_mem) (oppPlayer k)).1 (hdeg Pbe hPbe_mem k)
  have hU_pos : 0 < twoUserAvgUtility sigmaSq gamma hGain gGain k Pbe :=
    hdev_pos.trans_le ((isBayesianEquilibriumOn_iff.mp hPbe).2 k _ hPk_mem)
  have hother := twoUserAvgUtility_nonneg (sigmaSq := sigmaSq) (hGain := hGain) (gGain := gGain)
    (fun i ↦ (hgamma i).le) (oppPlayer k) Pbe
  have hw_pos : 0 < twoUserSocialWelfare sigmaSq gamma hGain gGain Pbe := by
    rw [twoUserSocialWelfare_eq_add]; fin_cases k
    · exact add_pos_of_pos_of_nonneg hU_pos hother
    · exact add_pos_of_nonneg_of_pos hother hU_pos
  have hcOpt : 0 < socialOptimumRate sigmaSq gamma hGain gGain pBar :=
    hw_pos.trans_le (le_socialOptimumRate hp hgamma hsigma hH hG hPbe_mem)
  rw [← hpoa, priceOfAnarchy_def]; exact div_pos hw_pos hcOpt

end PoAProperties

/-! ### Base-2 (`Log2`) social welfare, social optimum, and Price of Anarchy scale invariance -/

section Base2Invariance

variable (sigmaSq : ℝ) (gamma : M → ℝ) (hGain gGain : Fin 2 → M → ℝ)

/-- Base-2 two-user social welfare $U_{\mathrm{sum}}(\mathbf{P})$ in bits/s/Hz. -/
noncomputable def twoUserSocialWelfareLog2 (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ k : Fin 2, twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain k P
theorem twoUserSocialWelfareLog2_def (P : Fin 2 → M → ℝ) :
    twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain P =
      ∑ k : Fin 2, twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain k P := by rfl

/-- Base-2 social welfare equals natural-log social welfare divided by $\ln 2$. -/
theorem twoUserSocialWelfareLog2_eq_div_log_two (P : Fin 2 → M → ℝ) :
    twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain P =
      twoUserSocialWelfare sigmaSq gamma hGain gGain P / Real.log 2 := by
  simp only [twoUserSocialWelfareLog2_def, twoUserSocialWelfare_def, twoUserAvgUtilityLog2_def,
    ← Finset.sum_div]

/-- Base-2 centralized social optimum rate $C_{\mathrm{sum}}^{\mathrm{OPT}}$ in bits/s/Hz. -/
noncomputable def socialOptimumRateLog2 (pBar : Fin 2 → ℝ) : ℝ :=
  sSup (twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain '' avgPowerProfileSet gamma pBar)
theorem socialOptimumRateLog2_def (pBar : Fin 2 → ℝ) :
    socialOptimumRateLog2 sigmaSq gamma hGain gGain pBar =
      sSup (twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain '' avgPowerProfileSet gamma pBar) :=
  by rfl

private lemma image_div_log_two {α : Type*} (f : α → ℝ) (S : Set α) :
    (fun x ↦ f x / Real.log 2) '' S = (Real.log 2)⁻¹ • (f '' S) := by
  ext y; simp only [mem_image, Set.mem_smul_set, smul_eq_mul, div_eq_inv_mul]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, hy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩

/-- Base-2 centralized social optimum rate equals `socialOptimumRate` divided by $\ln 2$. -/
theorem socialOptimumRateLog2_eq_div_log_two (pBar : Fin 2 → ℝ) :
    socialOptimumRateLog2 sigmaSq gamma hGain gGain pBar =
      socialOptimumRate sigmaSq gamma hGain gGain pBar / Real.log 2 := by
  rw [socialOptimumRateLog2_def, socialOptimumRate_def]
  simp_rw [twoUserSocialWelfareLog2_eq_div_log_two]
  rw [image_div_log_two, Real.sSup_smul_of_nonneg (inv_nonneg.mpr (Real.log_pos one_lt_two).le),
    smul_eq_mul, div_eq_inv_mul]

/-- Set of pure-strategy Bayesian equilibria for the base-2 utilities `twoUserAvgUtilityLog2`. -/
def bayesianEquilibriumSetLog2 (pBar : Fin 2 → ℝ) : Set (Fin 2 → M → ℝ) :=
  {P | IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
    (twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain) P}
theorem bayesianEquilibriumSetLog2_def (pBar : Fin 2 → ℝ) :
    bayesianEquilibriumSetLog2 sigmaSq gamma hGain gGain pBar =
      {P | IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
        (twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain) P} := by rfl

/-- Base-2 and natural-log Bayesian equilibrium sets coincide identically. -/
theorem bayesianEquilibriumSetLog2_eq_bayesianEquilibriumSet (pBar : Fin 2 → ℝ) :
    bayesianEquilibriumSetLog2 sigmaSq gamma hGain gGain pBar =
      bayesianEquilibriumSet sigmaSq gamma hGain gGain pBar := by
  ext P; simp only [bayesianEquilibriumSetLog2_def, bayesianEquilibriumSet_def, mem_ofPred_eq,
    isBayesianEquilibriumOn_twoUserAvgUtilityLog2_iff]

/-- Base-2 Price of Anarchy $\mathrm{PoA}$ measured in bits/s/Hz. -/
noncomputable def bePriceOfAnarchyLog2 (pBar : Fin 2 → ℝ) : ℝ :=
  priceOfAnarchy
    (sInf (twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain ''
      bayesianEquilibriumSetLog2 sigmaSq gamma hGain gGain pBar))
    (socialOptimumRateLog2 sigmaSq gamma hGain gGain pBar)
theorem bePriceOfAnarchyLog2_def (pBar : Fin 2 → ℝ) :
    bePriceOfAnarchyLog2 sigmaSq gamma hGain gGain pBar =
      sInf (twoUserSocialWelfareLog2 sigmaSq gamma hGain gGain ''
        bayesianEquilibriumSetLog2 sigmaSq gamma hGain gGain pBar) /
        socialOptimumRateLog2 sigmaSq gamma hGain gGain pBar := by rfl

/-- Exact logarithm-base invariance of the Price of Anarchy: measuring rates in bits/s/Hz
(`bePriceOfAnarchyLog2`) or nats/s/Hz (`bePriceOfAnarchy`) yields the exact same ratio because the
$(\ln 2)^{-1}$ factors in numerator and denominator cancel identically. -/
theorem bePriceOfAnarchyLog2_eq_bePriceOfAnarchy (pBar : Fin 2 → ℝ) :
    bePriceOfAnarchyLog2 sigmaSq gamma hGain gGain pBar =
      bePriceOfAnarchy sigmaSq gamma hGain gGain pBar := by
  rw [bePriceOfAnarchyLog2_def, bePriceOfAnarchy_def,
    bayesianEquilibriumSetLog2_eq_bayesianEquilibriumSet, socialOptimumRateLog2_eq_div_log_two]
  simp_rw [twoUserSocialWelfareLog2_eq_div_log_two]
  rw [image_div_log_two, Real.sInf_smul_of_nonneg (inv_nonneg.mpr (Real.log_pos one_lt_two).le),
    smul_eq_mul, ← div_eq_inv_mul, div_div_div_cancel_right₀ (Real.log_pos one_lt_two).ne']

end Base2Invariance

/-! ### Analytical strict inefficiency witness (`bePriceOfAnarchy < 1`) -/

/-- For the symmetric single-state wiretap channel (`M = Unit`, $H = 10$, $G = 1/10$,
$\sigma^2 = 1$, $\gamma = 1$, $\overline{P} = 1$), full-power transmission `fun _ _ ↦ 1` is the
unique Bayesian equilibrium on `avgPowerStrategySet`. -/
theorem inefficiencyWitnessBE_unique :
    (∃! P : Fin 2 → Unit → ℝ,
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (fun _ : Unit ↦ (1 : ℝ)) 1)
        (twoUserAvgUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)) P) ∧
    IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (fun _ : Unit ↦ (1 : ℝ)) 1)
      (twoUserAvgUtility 1 (fun _ ↦ 1) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)) (fun _ _ ↦ 1) := by
  have hset : avgPowerStrategySet (fun _ : Unit ↦ (1 : ℝ)) 1 = boxStrategySet 1 := by
    ext Pk
    simp only [mem_avgPowerStrategySet_iff, mem_boxStrategySet_iff, Fintype.sum_unique, one_mul]
    exact ⟨fun h _ ↦ ⟨h.1 (), h.2⟩, fun h ↦ ⟨fun i ↦ (h i).1, (h ()).2⟩⟩
  have hE : ∀ P : Fin 2 → Unit → ℝ, (∀ k, P k ∈ boxStrategySet (1 : ℝ)) → ∀ k (i j : Unit),
      0 ≤ effectiveGain ((1 : ℝ) / 10) 1 ((1 : ℝ) / 10) (P (oppPlayer k) j) :=
    fun P hP k _ j ↦
      effectiveGain_nonneg (by norm_num) one_pos (by norm_num) (hP (oppPlayer k) j).1
  have hdeg : ∀ P : Fin 2 → Unit → ℝ, (∀ k, P k ∈ boxStrategySet (1 : ℝ)) → ∀ k (i j : Unit),
      effectiveGain ((1 : ℝ) / 10) 1 ((1 : ℝ) / 10) (P (oppPlayer k) j) <
        effectiveGain (10 : ℝ) 1 (10 : ℝ) (P (oppPlayer k) j) := by
    intro P hP k _ j; have h0 := (hP (oppPlayer k) j).1; have h1 := (hP (oppPlayer k) j).2
    simp only [effectiveGain_def]
    have hleE : (1 / 10 : ℝ) / (1 + 1 / 10 * P (oppPlayer k) j) ≤ 1 / 10 :=
      div_le_self (by norm_num) (by linarith)
    have hgeB : (10 : ℝ) / 11 ≤ 10 / (1 + 10 * P (oppPlayer k) j) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  obtain ⟨Pstar, hPstar_be, huniq⟩ := existsUnique_isBayesianEquilibriumOn_box
    (M := Unit) (sigmaSq := 1) (gamma := fun _ ↦ 1) (hGain := fun _ _ ↦ 10)
    (gGain := fun _ _ ↦ 1 / 10) (pMax := fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ one_pos)
    hE hdeg
  have h1_box : IsBayesianEquilibriumOn (fun _ ↦ boxStrategySet (T := Unit) (1 : ℝ))
      (twoUserAvgUtility 1 (fun _ : Unit ↦ 1) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10))
      (fun _ _ ↦ 1) := by
    rw [isBayesianEquilibriumOn_iff]
    refine ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun k Pk hPk ↦ ?_⟩
    simp only [twoUserAvgUtility_def, Fintype.sum_unique, one_mul, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k), effectiveGain_def]
    norm_num only
    rw [singleStateSecrecy_eq_degradedStateSecrecy (by norm_num) (by norm_num) (hPk ()).1,
      singleStateSecrecy_eq_degradedStateSecrecy (by norm_num) (by norm_num) zero_le_one]
    exact (strictMonoOn_degradedStateSecrecy (by norm_num) (by norm_num)).monotoneOn
      (hPk ()).1 zero_le_one (hPk ()).2
  rw [hset]; exact ⟨⟨Pstar, hPstar_be, huniq⟩, h1_box⟩

private lemma inefficiencyWitness_welfare_BE :
    twoUserSocialWelfare 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
        (fun _ _ ↦ 1) = Real.log (49 / 16) := by
  simp only [twoUserSocialWelfare_eq_add, twoUserAvgUtility_def, Fintype.sum_unique, one_mul,
    effectiveGain_def, singleStateSecrecy_def, posPart_def]
  norm_num only
  rw [← Real.log_div (by norm_num) (by norm_num),
    show (21 / 11 : ℝ) / (12 / 11) = 7 / 4 by norm_num,
    max_eq_right (Real.log_nonneg (by norm_num)), ← two_mul, ← Real.log_rpow (by norm_num) 2]
  norm_num

private lemma inefficiencyWitness_welfare_cent :
    (![fun _ : Unit ↦ (1 : ℝ), fun _ ↦ 0] : Fin 2 → Unit → ℝ) ∈
        avgPowerProfileSet (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
      twoUserSocialWelfare 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
          (![fun _ ↦ 1, fun _ ↦ 0]) = Real.log 10 := by
  refine ⟨mem_avgPowerProfileSet_iff.mpr fun k ↦ ⟨fun _ ↦ ?_, ?_⟩, ?_⟩
  · fin_cases k <;> norm_num
  · fin_cases k <;> simp
  · simp only [twoUserSocialWelfare_eq_add, twoUserAvgUtility_def, Fintype.sum_unique, one_mul,
      oppPlayer_zero, oppPlayer_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      effectiveGain_def, singleStateSecrecy_def, posPart_def]
    norm_num only
    rw [Real.log_one, sub_self, max_self, add_zero, ← Real.log_div (by norm_num) (by norm_num),
      show (11 : ℝ) / (11 / 10) = 10 by norm_num, max_eq_right (Real.log_nonneg (by norm_num))]

/-- Analytical strict inefficiency of pure-strategy Bayesian equilibrium (`0 < bePriceOfAnarchy`
and `bePriceOfAnarchy < 1`), demonstrating that selfish equilibrium power allocation strictly
underperforms centralized scheduling due to unpriced cross-user interference. -/
theorem inefficiencyWitness_poa_lt_one :
    twoUserSocialWelfare 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
        (fun _ _ ↦ 1) <
      socialOptimumRate 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
        (fun _ ↦ 1) ∧
    0 < bePriceOfAnarchy 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
        (fun _ ↦ 1) ∧
    bePriceOfAnarchy 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10) (fun _ _ ↦ 1 / 10)
        (fun _ ↦ 1) < 1 := by
  obtain ⟨⟨Pstar, _, hPstar_uniq⟩, h1_be⟩ := inefficiencyWitnessBE_unique
  have heq_poa := bePriceOfAnarchy_eq_of_unique h1_be fun Q hQ ↦
    (hPstar_uniq Q hQ).trans (hPstar_uniq _ h1_be).symm
  obtain ⟨hcent_mem, hcent_val⟩ := inefficiencyWitness_welfare_cent
  have hopt_ge := hcent_val ▸ le_socialOptimumRate (fun _ ↦ zero_le_one) (fun _ ↦ one_pos)
    one_pos (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) hcent_mem
  have hbe_lt := (inefficiencyWitness_welfare_BE.trans_lt
    (Real.log_lt_log (by norm_num) (by norm_num))).trans_le hopt_ge
  have hbe_pos : 0 < twoUserSocialWelfare 1 (fun _ : Unit ↦ (1 : ℝ)) (fun _ _ ↦ 10)
      (fun _ _ ↦ 1 / 10) (fun _ _ ↦ 1) :=
    inefficiencyWitness_welfare_BE.symm ▸ Real.log_pos (by norm_num)
  have hopt_pos := hbe_pos.trans hbe_lt
  rw [heq_poa]
  exact ⟨hbe_lt, div_pos hbe_pos hopt_pos, (div_lt_one hopt_pos).mpr hbe_lt⟩

end SocialWelfareAndOptimum

end Papers.arxiv_2306_09209
