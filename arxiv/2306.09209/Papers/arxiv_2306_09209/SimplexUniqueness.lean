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

public import Papers.arxiv_2306_09209.EquilibriumExistence
public import Papers.arxiv_2306_09209.EquilibriumKKT
public import Papers.arxiv_2306_09209.ProductChannel
public import Papers.arxiv_2306_09209.PseudogradientJacobian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight-Simplex Equilibrium Equivalence, Tangent-Hyperplane Concavity, and Uniqueness

This module establishes pure-strategy Bayesian equilibrium uniqueness on average-power strategy
simplices via budget saturation and tangent-hyperplane diagonal strict concavity on the tight
budget simplex `budgetSimplexSet` for Rashid, Haddad, and Shah (`arXiv:2306.09209v2`), under
standard Lean axioms.

## Main declarations

- Tight-budget equivalence & uniqueness criteria: `isBayesianEquilibriumOn_lpStrategySet_iff`,
  `continuousOn_negPseudogradient_twoUserDegraded`, `exists_budgetSimplex_strict_gt`,
  `isBayesianEquilibriumOn_avgPowerStrategySet_iff_budgetSimplexSet`,
  `existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc`,
  `existsUnique_isBayesianEquilibriumOn_product_of_tight_dsc`.
- Two-state intended-domain witness: `budgetWitnessGamma`, `budgetWitnessH`, `budgetWitnessG`,
  `budgetWitness_strictDegraded`, `budgetWitness_quadForm_le`,
  `isDiagonallyStrictlyConcaveOn_budgetWitness`,
  `existsUnique_isBayesianEquilibriumOn_avgPower_budgetWitness`.
- Section V ($L = 2$, $\overline{P} = 1/10$) tangent-hyperplane concavity & uniqueness:
  `secV_budget_quadForm_le`, `isDiagonallyStrictlyConcaveOn_secV_budget`,
  `isDiagonallyStrictlyConcaveOn_secV_budget_product`,
  `existsUnique_isBayesianEquilibriumOn_secV_avgPower`,
  `existsUnique_isBayesianEquilibriumOn_secV_product`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`):
- Theorem 1 & Lemma 1 (lines 119–150, 224–235) and `\label{eq:26}` (lines 270–275):
  `isBayesianEquilibriumOn_avgPowerStrategySet_iff_budgetSimplexSet`,
  `existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc`,
  `isDiagonallyStrictlyConcaveOn_budgetWitness`,
  `existsUnique_isBayesianEquilibriumOn_avgPower_budgetWitness`.
- Section V (lines 374–401): `isDiagonallyStrictlyConcaveOn_secV_budget`,
  `existsUnique_isBayesianEquilibriumOn_secV_avgPower`,
  `existsUnique_isBayesianEquilibriumOn_secV_product`.

## Formalization notes

Lemma 1 (lines 141–150, 224–235) is refuted in general on box, inequality-budget, and even tight
budget-simplex strategy sets (see `Papers.arxiv_2306_09209.JacobianCounterexamples`). This module
establishes that because every average-power Bayesian equilibrium saturates the power budget,
uniqueness still follows in parameter regimes where tangent-hyperplane diagonal strict concavity
holds on `budgetSimplexSet`, including the Section V channel at $\overline{P} = 1/10$.
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Matrix Set

private lemma fin2_cases (m : Fin 2) : m = 0 ∨ m = 1 := by
  fin_cases m <;> simp

/-! ### 1. Tight-simplex Bayesian equilibrium equivalence and uniqueness criterion -/

section TightSimplexUniqueness

/-- Bridge equating `IsBayesianEquilibriumOn` on `lpStrategySet` in `EuclideanSpace` with
`IsBayesianEquilibriumOn` on the underlying strategy sets in `M k → ℝ`. -/
theorem isBayesianEquilibriumOn_lpStrategySet_iff {K : Type*} [DecidableEq K]
    {M : K → Type*} {S : ∀ k, Set (M k → ℝ)} {u : K → (∀ k, M k → ℝ) → ℝ}
    {P : ∀ k, EuclideanSpace ℝ (M k)} :
    IsBayesianEquilibriumOn (fun k ↦ lpStrategySet (S k))
      (fun k Q ↦ u k (fun j ↦ WithLp.ofLp (Q j))) P ↔
      IsBayesianEquilibriumOn S u (fun j ↦ WithLp.ofLp (P j)) := by
  simp only [isBayesianEquilibriumOn_iff, mem_lpStrategySet_iff]
  refine and_congr Iff.rfl ⟨fun h k Pk hPk ↦ ?_, fun h k Pk hPk ↦ ?_⟩
  · have hq := h k (WithLp.toLp 2 Pk) hPk
    have hupd : (fun j ↦ WithLp.ofLp (Function.update P k (WithLp.toLp 2 Pk) j)) =
        Function.update (fun j ↦ WithLp.ofLp (P j)) k Pk := by
      ext j i; rcases eq_or_ne j k with rfl | hne <;> simp [*]
    rwa [hupd] at hq
  · have hq := h k (WithLp.ofLp Pk) hPk
    have hupd : Function.update (fun j ↦ WithLp.ofLp (P j)) k (WithLp.ofLp Pk) =
        fun j ↦ WithLp.ofLp (Function.update P k Pk j) := by
      ext j i; rcases eq_or_ne j k with rfl | hne <;> simp [*]
    rwa [hupd] at hq

private lemma concaveOn_twoUserDegradedAvgUtility_lp {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {S : Fin 2 → Set (M → ℝ)} (hconv : ∀ k, Convex ℝ (S k))
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i) (hgamma : ∀ i, 0 ≤ gamma i)
    (hE : ∀ (P : Fin 2 → M → ℝ), (∀ k, P k ∈ S k) → ∀ k i j,
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ (P : Fin 2 → M → ℝ), (∀ k, P k ∈ S k) → ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) ≤
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (k : Fin 2) {P : Fin 2 → EuclideanSpace ℝ M}
    (hP : P ∈ Set.pi Set.univ (fun m ↦ lpStrategySet (S m))) :
    ConcaveOn ℝ (lpStrategySet (S k))
      (fun Pk ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (Function.update P k Pk j))) := by
  refine ⟨convex_lpStrategySet (hconv k), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hP' : ∀ m, WithLp.ofLp (P m) ∈ S m := fun m ↦ mem_lpStrategySet_iff.mp (hP m (mem_univ m))
  simp only [twoUserDegradedAvgUtility_def, Function.update_self,
    Function.update_of_ne (oppPlayer_ne_self k), smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hc := (concaveOn_degradedStateSecrecy (hE _ hP' k i j) (hdeg _ hP' k i j)).2
    (hS_nonneg k _ (mem_lpStrategySet_iff.mp hx) i)
    (hS_nonneg k _ (mem_lpStrategySet_iff.mp hy) i) ha hb hab
  dsimp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hc ⊢
  calc a * (gamma j * gamma i * degradedStateSecrecy _ _ (x i)) +
        b * (gamma j * gamma i * degradedStateSecrecy _ _ (y i))
      = (gamma j * gamma i) * (a * degradedStateSecrecy _ _ (x i) +
          b * degradedStateSecrecy _ _ (y i)) := by ring
    _ ≤ (gamma j * gamma i) * degradedStateSecrecy _ _ (a * x i + b * y i) :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (hgamma j) (hgamma i))

private lemma differentiableAt_twoUserDegradedAvgUtility_lp {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {S : Fin 2 → Set (M → ℝ)}
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (k : Fin 2) {P : Fin 2 → EuclideanSpace ℝ M}
    (hP : P ∈ Set.pi Set.univ (fun m ↦ lpStrategySet (S m))) :
    DifferentiableAt ℝ (fun Pk ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
      (fun j ↦ WithLp.ofLp (Function.update P k Pk j))) (P k) := by
  have hP_nonneg : ∀ m i, 0 ≤ P m i :=
    fun m i ↦ hS_nonneg m _ (mem_lpStrategySet_iff.mp (hP m (mem_univ m))) i
  exact (hasGradientAt_twoUserDegradedAvgUtility_lp (gamma := gamma)
    (fun i j ↦ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (effectiveGain_nonneg (hH k i)
      hsigma (hH (oppPlayer k) j) (hP_nonneg _ j)) (hP_nonneg k i))).ne')
    (fun i j ↦ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (effectiveGain_nonneg (hG k i)
      hsigma (hG (oppPlayer k) j) (hP_nonneg _ j)) (hP_nonneg k i))).ne')).differentiableAt

/-- Continuity of `GameTheory.weightedNegPseudogradient` for `twoUserDegradedAvgUtility` on any
product of nonnegative strategy sets in `EuclideanSpace ℝ M`. -/
theorem continuousOn_negPseudogradient_twoUserDegraded {M : Type*} [Fintype M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {r : Fin 2 → ℝ}
    {S : Fin 2 → Set (M → ℝ)} (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i)
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ContinuousOn
      (GameTheory.weightedNegPseudogradient r
        (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
          (fun j ↦ WithLp.ofLp (Q j))))
      (GameTheory.piLpStrategySet (fun k ↦ lpStrategySet (S k))) := by
  classical
  intro P hP
  have hP_nonneg : ∀ k i, 0 ≤ P k i := fun k i ↦
    hS_nonneg k _ (mem_lpStrategySet_iff.mp (GameTheory.mem_piLpStrategySet_iff.mp hP k)) i
  have hev : (GameTheory.weightedNegPseudogradient r
      (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (Q j)))) =ᶠ[nhds P]
      fun Q ↦ -twoUserPosWeightedPseudogradient sigmaSq gamma hGain gGain r Q := by
    filter_upwards [eventually_nonneg_denoms hsigma hH hG hP_nonneg] with Q ⟨_, _, hBQ, hEQ⟩
    rw [twoUserPosWeightedPseudogradient_eq_posWeightedPseudogradient hBQ hEQ,
      posWeightedPseudogradient_eq_neg_weightedNegPseudogradient, neg_neg]
  exact ((hasFDerivAt_twoUserPosWeightedPseudogradient (r := r) hsigma hH hG
    hP_nonneg).continuousAt.neg.congr_of_eventuallyEq hev).continuousWithinAt

/-- Under strict degradedness and positive state probabilities `0 < gamma i`, any nonnegative
strategy `Pk` with strict slack `∑ i, gamma i * Pk i < pBar` is strictly dominated in
`twoUserDegradedAvgUtility` by a tight strategy `Pk' ∈ budgetSimplexSet gamma pBar`. -/
theorem exists_budgetSimplex_strict_gt {M : Type*} [Fintype M] [Nonempty M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → M → ℝ}
    {k : Fin 2} {pBar : ℝ} (hgamma : ∀ i, 0 < gamma i) {Pk : M → ℝ} (hPk_nonneg : ∀ i, 0 ≤ Pk i)
    (hlt : ∑ i, gamma i * Pk i < pBar)
    (hE : ∀ i j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    ∃ Pk' ∈ budgetSimplexSet gamma pBar,
      twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk) <
        twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk') := by
  classical
  let i₀ : M := Classical.arbitrary M
  let δ := (pBar - ∑ i, gamma i * Pk i) / gamma i₀
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (hgamma i₀)
  let Pk' := Function.update Pk i₀ (Pk i₀ + δ)
  refine ⟨Pk', mem_budgetSimplexSet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    · simp only [Pk', Function.update_self]; linarith [hPk_nonneg i₀]
    · simp only [Pk', Function.update_of_ne hi]; exact hPk_nonneg i
  · have hsum : ∑ i, gamma i * Pk' i =
        gamma i₀ * (Pk i₀ + δ) + ∑ i ∈ Finset.univ.erase i₀, gamma i * Pk i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      congr 1; · simp [Pk']
      · exact Finset.sum_congr rfl fun i hi ↦ by simp [Pk', Finset.ne_of_mem_erase hi]
    have hsumP := Finset.add_sum_erase Finset.univ (fun i ↦ gamma i * Pk i) (Finset.mem_univ i₀)
    have hcancel : gamma i₀ * δ = pBar - ∑ i, gamma i * Pk i := mul_div_cancel₀ _ (hgamma i₀).ne'
    linarith
  · simp only [twoUserDegradedAvgUtility_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k)]
    have hterm : ∀ j i : M, gamma j * gamma i * degradedStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j)) (Pk i) ≤
        gamma j * gamma i * degradedStateSecrecy
          (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
          (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
          (Pk' i) := fun j i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · simp only [Pk', Function.update_self]
        exact mul_le_mul_of_nonneg_left ((strictMonoOn_degradedStateSecrecy (hE i₀ j)
          (hdeg i₀ j)).monotoneOn (hPk_nonneg i₀) (le_add_of_le_of_nonneg (hPk_nonneg i₀) hδ.le)
          (le_add_of_le_of_nonneg le_rfl hδ.le)) (mul_pos (hgamma j) (hgamma i₀)).le
      · simp only [Pk', Function.update_of_ne hi]; exact le_rfl
    refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun i _ ↦ hterm i₀ i)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
    simp only [Pk', Function.update_self]
    exact mul_lt_mul_of_pos_left (strictMonoOn_degradedStateSecrecy (hE i₀ i₀) (hdeg i₀ i₀)
      (hPk_nonneg i₀) (le_add_of_le_of_nonneg (hPk_nonneg i₀) hδ.le) (lt_add_of_pos_right _ hδ))
      (mul_pos (hgamma i₀) (hgamma i₀))

/-- Equivalence between Bayesian equilibria on `avgPowerStrategySet` (`twoUserAvgUtility`) and on
`budgetSimplexSet` (`twoUserDegradedAvgUtility`) under strict degradedness and `0 < gamma`. -/
theorem isBayesianEquilibriumOn_avgPowerStrategySet_iff_budgetSimplexSet
    {M : Type*} [Fintype M] [Nonempty M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {pBar : Fin 2 → ℝ} (hgamma : ∀ i, 0 < gamma i)
    (hE : ∀ P : Fin 2 → M → ℝ, (∀ k, P k ∈ avgPowerStrategySet gamma (pBar k)) → ∀ k i j,
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ P : Fin 2 → M → ℝ, (∀ k, P k ∈ avgPowerStrategySet gamma (pBar k)) → ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    {P : Fin 2 → M → ℝ} :
    IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
      (twoUserAvgUtility sigmaSq gamma hGain gGain) P ↔
      IsBayesianEquilibriumOn (fun k ↦ budgetSimplexSet gamma (pBar k))
        (twoUserDegradedAvgUtility sigmaSq gamma hGain gGain) P := by
  have hrew : ∀ (hP : ∀ m, P m ∈ avgPowerStrategySet gamma (pBar m)) (k : Fin 2) (Q : M → ℝ),
      (∀ i, 0 ≤ Q i) → twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Q) =
        twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Q) :=
    fun hP k Q hQ ↦ twoUserAvgUtility_eq_twoUserDegradedAvgUtility
      (fun i j ↦ by simpa [Function.update_of_ne (oppPlayer_ne_self k)] using hE P hP k i j)
      (fun i j ↦ by simpa [Function.update_of_ne (oppPlayer_ne_self k)] using (hdeg P hP k i j).le)
      (fun i ↦ by simpa [Function.update_self] using hQ i)
  rw [isBayesianEquilibriumOn_iff, isBayesianEquilibriumOn_iff]
  refine ⟨fun ⟨hP, hmax⟩ ↦ ⟨fun k ↦ mem_budgetSimplexSet_iff.mpr ⟨(hP k).1, ?_⟩,
      fun k Pk hPk ↦ ?_⟩,
    fun ⟨hP, hmax⟩ ↦ ⟨fun k ↦ budgetSimplexSet_subset_avgPowerStrategySet _ _ (hP k),
      fun k Pk hPk ↦ ?_⟩⟩
  · refine le_antisymm (hP k).2 (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨Pk', hPk'_mem, hinc⟩ := exists_budgetSimplex_strict_gt hgamma (hP k).1 hlt
      (hE P hP k) (hdeg P hP k)
    have hle := hmax k Pk' (budgetSimplexSet_subset_avgPowerStrategySet _ _ hPk'_mem)
    have h0 := hrew hP k _ (hP k).1; rw [Function.update_eq_self] at h0 hinc
    rw [h0, hrew hP k _ (mem_budgetSimplexSet_iff.mp hPk'_mem).1] at hle; linarith
  · have hle := hmax k Pk (budgetSimplexSet_subset_avgPowerStrategySet _ _ hPk)
    have h0 := hrew hP k _ (hP k).1; rw [Function.update_eq_self] at h0
    rwa [h0, hrew hP k _ (mem_budgetSimplexSet_iff.mp hPk).1] at hle
  · have hP_avg : ∀ m, P m ∈ avgPowerStrategySet gamma (pBar m) :=
      fun m ↦ budgetSimplexSet_subset_avgPowerStrategySet _ _ (hP m)
    have h0 := hrew hP_avg k _ (mem_budgetSimplexSet_iff.mp (hP k)).1
    rw [Function.update_eq_self] at h0; rw [h0, hrew hP_avg k _ hPk.1]
    rcases eq_or_lt_of_le hPk.2 with heq | hlt
    · exact hmax k Pk (mem_budgetSimplexSet_iff.mpr ⟨hPk.1, heq⟩)
    · obtain ⟨Pk', hPk'_mem, hinc⟩ := exists_budgetSimplex_strict_gt hgamma hPk.1 hlt
        (hE P hP_avg k) (hdeg P hP_avg k)
      exact hinc.le.trans (hmax k Pk' hPk'_mem)

/-- Unique pure-strategy Bayesian equilibrium on `avgPowerStrategySet` whenever diagonal strict
concavity holds on the tight `budgetSimplexSet` (`0 < gamma i`, `0 ≤ pBar k`, strict
degradedness). -/
theorem existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc
    {M : Type*} [Fintype M] [Nonempty M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {pBar r : Fin 2 → ℝ}
    (hsigma : 0 < sigmaSq) (hgamma : ∀ i, 0 < gamma i) (hpBar : ∀ k, 0 ≤ pBar k)
    (hr : ∀ k, 0 < r k) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hE : ∀ P : Fin 2 → M → ℝ, (∀ k, P k ∈ avgPowerStrategySet gamma (pBar k)) → ∀ k i j,
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ P : Fin 2 → M → ℝ, (∀ k, P k ∈ avgPowerStrategySet gamma (pBar k)) → ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdsc : GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun k ↦ lpStrategySet (budgetSimplexSet gamma (pBar k))) r
      (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (Q j)))) :
    ∃! P : Fin 2 → M → ℝ, IsBayesianEquilibriumOn (fun k ↦ avgPowerStrategySet gamma (pBar k))
      (twoUserAvgUtility sigmaSq gamma hGain gGain) P := by
  let S := fun k ↦ budgetSimplexSet gamma (pBar k)
  have hS_sub : ∀ k, S k ⊆ avgPowerStrategySet gamma (pBar k) :=
    fun k ↦ budgetSimplexSet_subset_avgPowerStrategySet gamma (pBar k)
  have hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i :=
    fun k _ hPk ↦ (mem_budgetSimplexSet_iff.mp hPk).1
  obtain ⟨Plp, hPlp, hPlp_uniq⟩ := existsUnique_isBayesianEquilibriumOn_of_dsc
    (fun k ↦ nonempty_lpStrategySet (nonempty_budgetSimplexSet hgamma (hpBar k)))
    (fun k ↦ isCompact_lpStrategySet (isCompact_budgetSimplexSet hgamma (pBar k))) hr
    (fun k P hP ↦ concaveOn_twoUserDegradedAvgUtility_lp (fun m ↦ convex_budgetSimplexSet _ _)
      hS_nonneg (fun i ↦ (hgamma i).le) (fun Q hQ ↦ hE Q fun m ↦ hS_sub m (hQ m))
      (fun Q hQ k i j ↦ (hdeg Q (fun m ↦ hS_sub m (hQ m)) k i j).le) k hP)
    (fun k P hP ↦ differentiableAt_twoUserDegradedAvgUtility_lp hS_nonneg hsigma hH hG k hP)
    (continuousOn_negPseudogradient_twoUserDegraded hS_nonneg hsigma hH hG) hdsc
  refine ⟨fun j ↦ WithLp.ofLp (Plp j),
    (isBayesianEquilibriumOn_avgPowerStrategySet_iff_budgetSimplexSet hgamma hE hdeg).mpr
      (isBayesianEquilibriumOn_lpStrategySet_iff.mp hPlp), fun P hP ↦ ?_⟩
  have hQ := hPlp_uniq (fun j ↦ WithLp.toLp 2 (P j)) (isBayesianEquilibriumOn_lpStrategySet_iff.mpr
    ((isBayesianEquilibriumOn_avgPowerStrategySet_iff_budgetSimplexSet hgamma hE hdeg).mp hP))
  exact funext fun j ↦ funext fun i ↦
    congrArg (fun R : Fin 2 → EuclideanSpace ℝ M ↦ WithLp.ofLp (R j) i) hQ

/-- Unique pure-strategy Bayesian equilibrium for `productTwoUserAvgUtility` on
`avgPowerStrategySet (productJointProb alpha beta) pBar` whenever diagonal strict concavity holds
on `budgetSimplexSet (productJointProb alpha beta) pBar`. -/
theorem existsUnique_isBayesianEquilibriumOn_product_of_tight_dsc
    {L : Type*} [Fintype L] [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {pBar : ℝ} {r : Fin 2 → ℝ}
    (hsigma : 0 < sigmaSq) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
    (hpBar : 0 ≤ pBar) (hr : ∀ k, 0 < r k) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hdeg : ∀ P_opp ∈ avgPowerStrategySet (productJointProb alpha beta) pBar, ∀ i j n m,
      effectiveGain (g j) sigmaSq (g m) (P_opp (n, m)) <
        effectiveGain (h i) sigmaSq (h n) (P_opp (n, m)))
    (hdsc : GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun _ : Fin 2 ↦ lpStrategySet (budgetSimplexSet (productJointProb alpha beta) pBar)) r
      (fun k Q ↦ twoUserDegradedAvgUtility sigmaSq (productJointProb alpha beta)
        (productBobGain h) (productEveGain g) k (fun j ↦ WithLp.ofLp (Q j)))) :
    ∃! P : Fin 2 → L × L → ℝ,
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) P := by
  let gam := productJointProb alpha beta
  have hiff : ∀ P : Fin 2 → L × L → ℝ,
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet gam pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) P ↔
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet gam pBar)
        (twoUserAvgUtility sigmaSq gam (productBobGain h) (productEveGain g)) P := fun P ↦ by
    rw [isBayesianEquilibriumOn_iff, isBayesianEquilibriumOn_iff]
    refine and_congr_right fun hP ↦ forall_congr' fun k ↦ forall₂_congr fun Q hQ ↦ ?_
    have heqP := productTwoUserAvgUtility_eq_twoUserAvgUtility (alpha := alpha) (beta := beta)
      (k := k) (P := P)
      (fun j n m ↦ effectiveGain_nonneg (hG j) hsigma (hG m) ((hP (oppPlayer k)).1 (n, m)))
      (fun i j n m ↦ (hdeg _ (hP (oppPlayer k)) i j n m).le) (hP k).1
    have heqQ := productTwoUserAvgUtility_eq_twoUserAvgUtility (alpha := alpha) (beta := beta)
      (k := k) (P := Function.update P k Q)
      (fun j n m ↦ by
        simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using
          effectiveGain_nonneg (hG j) hsigma (hG m) ((hP (oppPlayer k)).1 (n, m)))
      (fun i j n m ↦ by
        simpa only [Function.update_of_ne (oppPlayer_ne_self k)] using
          (hdeg _ (hP (oppPlayer k)) i j n m).le)
      (fun p ↦ by simpa only [Function.update_self] using hQ.1 p)
    rw [heqP, heqQ]
  refine existsUnique_congr (fun P ↦ (hiff P).symm) |>.mp ?_
  exact existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc hsigma
    (productJointProb_pos halpha hbeta) (fun _ ↦ hpBar) hr
    (fun k p ↦ (productBobGain_apply h k p).symm ▸ hH p.1)
    (fun k p ↦ (productEveGain_apply g k p).symm ▸ hG p.2)
    (fun P hP k p q ↦ by
      simpa only [productEveGain_apply] using
        effectiveGain_nonneg (hG p.2) hsigma (hG q.2) ((hP (oppPlayer k)).1 q))
    (fun P hP k p q ↦ by
      simpa only [productEveGain_apply, productBobGain_apply] using
        hdeg _ (hP (oppPlayer k)) p.1 p.2 q.1 q.2)
    hdsc

end TightSimplexUniqueness

/-! ### 2. Two-state concrete intended-domain witness -/

section TwoStateBudgetWitness

/-- State probabilities $\gamma = [1/2, 1/2]$ for the two-state tight-simplex witness. -/
noncomputable def budgetWitnessGamma : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Definitional equality for `budgetWitnessGamma`. -/
theorem budgetWitnessGamma_def : budgetWitnessGamma = ![1 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem budgetWitnessGamma_zero : budgetWitnessGamma 0 = 1 / 2 := by rfl
@[simp, grind =] theorem budgetWitnessGamma_one : budgetWitnessGamma 1 = 1 / 2 := by rfl

/-- Legitimate receiver gains $h_k = [2, 4]$ for the two-state tight-simplex witness. -/
noncomputable def budgetWitnessH : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![2, 4]

/-- Definitional equality for `budgetWitnessH`. -/
theorem budgetWitnessH_def : budgetWitnessH = fun _ ↦ ![2, 4] := by rfl
@[simp, grind =] theorem budgetWitnessH_zero (k : Fin 2) : budgetWitnessH k 0 = 2 := by rfl
@[simp, grind =] theorem budgetWitnessH_one (k : Fin 2) : budgetWitnessH k 1 = 4 := by rfl

/-- Eavesdropper gains $g_k = [1/5, 1/5]$ for the two-state tight-simplex witness. -/
noncomputable def budgetWitnessG : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 5, 1 / 5]

/-- Definitional equality for `budgetWitnessG`. -/
theorem budgetWitnessG_def : budgetWitnessG = fun _ ↦ ![1 / 5, 1 / 5] := by rfl
@[simp, grind =] theorem budgetWitnessG_zero (k : Fin 2) : budgetWitnessG k 0 = 1 / 5 := by rfl
@[simp, grind =] theorem budgetWitnessG_one (k : Fin 2) : budgetWitnessG k 1 = 1 / 5 := by rfl

/-- Strict degradedness of the two-state witness on `avgPowerStrategySet budgetWitnessGamma (1/4)`
(`2 / 3 > 1 / 5`). -/
theorem budgetWitness_strictDegraded {P : Fin 2 → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ avgPowerStrategySet budgetWitnessGamma (1 / 4)) (k i j : Fin 2) :
    0 ≤ effectiveGain (budgetWitnessG k i) 1
        (budgetWitnessG (oppPlayer k) j) (P (oppPlayer k) j) ∧
      effectiveGain (budgetWitnessG k i) 1
          (budgetWitnessG (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (budgetWitnessH k i) 1
          (budgetWitnessH (oppPlayer k) j) (P (oppPlayer k) j) := by
  have hlo := (hP (oppPlayer k)).1 j; have hsum := (hP (oppPlayer k)).2
  simp only [Fin.sum_univ_two, budgetWitnessGamma_zero, budgetWitnessGamma_one] at hsum
  have hg_nn : ∀ m : Fin 2, 0 ≤ budgetWitnessG k m ∧ 0 ≤ budgetWitnessG (oppPlayer k) m :=
    fun m ↦ by rcases fin2_cases m with rfl | rfl <;> simp
  have hh_nn : ∀ m : Fin 2, 0 ≤ budgetWitnessH k m ∧ 0 ≤ budgetWitnessH (oppPlayer k) m :=
    fun m ↦ by rcases fin2_cases m with rfl | rfl <;> simp
  have hj_le : P (oppPlayer k) j ≤ 1 / 2 := by
    rcases fin2_cases j with rfl | rfl <;> linarith [(hP (oppPlayer k)).1 0, (hP (oppPlayer k)).1 1]
  have hE_le : effectiveGain (budgetWitnessG k i) 1
      (budgetWitnessG (oppPlayer k) j) (P (oppPlayer k) j) ≤ 1 / 5 := by
    rw [effectiveGain_def]
    refine div_le_of_le_mul₀ (by linarith [mul_nonneg (hg_nn j).2 hlo]) (by norm_num) ?_
    rcases fin2_cases i with rfl | rfl <;> simp <;> linarith [mul_nonneg (hg_nn j).2 hlo]
  have hB_ge : (2 : ℝ) / 3 ≤ effectiveGain (budgetWitnessH k i) 1
      (budgetWitnessH (oppPlayer k) j) (P (oppPlayer k) j) := by
    rw [effectiveGain_def, le_div_iff₀ (by linarith [mul_nonneg (hh_nn j).2 hlo])]
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp <;> linarith
  exact ⟨effectiveGain_nonneg (hg_nn i).1 one_pos (hg_nn j).2 hlo, hE_le.trans_lt (by linarith)⟩

private lemma isDiagonallyStrictlyConcaveOn_budget_of_quadForm_le
    {M : Type*} [Fintype M] [DecidableEq M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {pBar c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hsigma : 0 < sigmaSq)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hqf : ∀ P x y : Fin 2 → M → ℝ,
      (∀ k, P k ∈ budgetSimplexSet gamma pBar) → (∀ k, x k ∈ budgetSimplexSet gamma pBar) →
      (∀ k, y k ∈ budgetSimplexSet gamma pBar) →
      let v : Fin 2 × M → ℝ := fun q ↦ y q.1 q.2 - x q.1 q.2
      v ⬝ᵥ (twoUserSecrecyJacMatrix sigmaSq gamma hGain gGain (fun _ ↦ 1) P *ᵥ v) ≤
        -κ * ((∑ i : M, v (0, i) ^ 2) + ∑ j : M, v (1, j) ^ 2)) :
    GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun _ : Fin 2 ↦ lpStrategySet (budgetSimplexSet gamma pBar)) (fun _ ↦ c)
      (fun k P ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (fun j ↦ WithLp.ofLp (P j))) := by
  rw [isDiagonallyStrictlyConcaveOn_const_iff hc]
  refine isDiagonallyStrictlyConcaveOn_of_negDef_jac
    (fun _ ↦ convex_lpStrategySet (convex_budgetSimplexSet _ _))
    (fun z hz ↦ hasFDerivAt_posWeightedPseudogradient_twoUserDegraded hsigma hH hG
      (fun k i ↦ (mem_budgetSimplexSet_iff.mp
        (mem_lpStrategySet_iff.mp (GameTheory.mem_piLpStrategySet_iff.mp hz k))).1 i))
    (fun x hx y hy hxy z hz ↦ ?_)
  have hx' : ∀ k, WithLp.ofLp (x k) ∈ budgetSimplexSet gamma pBar :=
    fun k ↦ mem_lpStrategySet_iff.mp (GameTheory.mem_piLpStrategySet_iff.mp hx k)
  have hy' : ∀ k, WithLp.ofLp (y k) ∈ budgetSimplexSet gamma pBar :=
    fun k ↦ mem_lpStrategySet_iff.mp (GameTheory.mem_piLpStrategySet_iff.mp hy k)
  have hz' : ∀ k, WithLp.ofLp (z k) ∈ budgetSimplexSet gamma pBar :=
    fun k ↦ mem_lpStrategySet_iff.mp (GameTheory.mem_piLpStrategySet_iff.mp hz k)
  have hz_nn : ∀ k i, 0 ≤ z k i := fun k i ↦ (mem_budgetSimplexSet_iff.mp (hz' k)).1 i
  have hH_ne : ∀ k i, sigmaSq + hGain k i * z k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hH k i) (hz_nn k i)).ne'
  have hG_ne : ∀ k i, sigmaSq + gGain k i * z k i ≠ 0 :=
    fun k i ↦ (twoUserInterference_pos hsigma (hG k i) (hz_nn k i)).ne'
  rw [inner_twoUserMatrixCLM_add_adjoint,
    twoUserSecrecyJacMatrix_transpose (gamma := gamma) 1 hH_ne hG_ne, add_mulVec, dotProduct_add]
  have hbound := hqf _ _ _ hz' hx' hy'
  have hpos : 0 < (∑ i : M, (y 0 i - x 0 i) ^ 2) + ∑ j : M, (y 1 j - x 1 j) ^ 2 := by
    by_contra hle
    have hsum_nn : ∀ k : Fin 2, 0 ≤ ∑ i : M, (y k i - x k i) ^ 2 :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0 : ∀ k : Fin 2, ∀ i : M, y k i - x k i = 0 := fun k i ↦ by
      have hk0 : ∑ j : M, (y k j - x k j) ^ 2 = 0 := by
        rcases fin2_cases k with rfl | rfl <;> linarith [hsum_nn 0, hsum_nn 1]
      have hi_le := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y k j - x k j))
        (Finset.mem_univ i)).trans hk0.le
      by_contra hne; exact not_le_of_gt (sq_pos_of_ne_zero hne) hi_le
    apply hxy; ext k i; linarith [h0 k i]
  dsimp only [PiLp.sub_apply] at hbound ⊢; nlinarith

/-- Tangent-hyperplane quadratic bound on `budgetSimplexSet budgetWitnessGamma (1 / 4)`:
`v^T J(P) v ≤ -(8 / 25) * (v_{0,0}^2 + v_{1,0}^2)` for `v = y - x`. -/
theorem budgetWitness_quadForm_le {P x y : Fin 2 → Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ budgetSimplexSet budgetWitnessGamma (1 / 4))
    (hx : ∀ k, x k ∈ budgetSimplexSet budgetWitnessGamma (1 / 4))
    (hy : ∀ k, y k ∈ budgetSimplexSet budgetWitnessGamma (1 / 4)) :
    let v : Fin 2 × Fin 2 → ℝ := fun p ↦ y p.1 p.2 - x p.1 p.2
    v ⬝ᵥ (twoUserSecrecyJacMatrix 1 budgetWitnessGamma budgetWitnessH
      budgetWitnessG (fun _ ↦ 1) P *ᵥ v) ≤ -(8 / 25 : ℝ) * (v (0, 0) ^ 2 + v (1, 0) ^ 2) := by
  intro v
  have hP' : ∀ k, (∀ i, 0 ≤ P k i) ∧ ∑ i, budgetWitnessGamma i * P k i = 1 / 4 :=
    fun k ↦ mem_budgetSimplexSet_iff.mp (hP k)
  have hv1 : ∀ k : Fin 2, v (k, 1) = -v (k, 0) := fun k ↦ by
    have hx_eq := (mem_budgetSimplexSet_iff.mp (hx k)).2
    have hy_eq := (mem_budgetSimplexSet_iff.mp (hy k)).2
    simp only [Fin.sum_univ_two, budgetWitnessGamma_zero, budgetWitnessGamma_one] at hx_eq hy_eq
    dsimp only [v]; linarith
  have hP_le : ∀ k i : Fin 2, P k i ≤ 1 / 2 := fun k i ↦ by
    have hPk := (hP' k).2
    simp only [Fin.sum_univ_two, budgetWitnessGamma_zero, budgetWitnessGamma_one] at hPk
    rcases fin2_cases i with rfl | rfl <;> linarith [(hP' k).1 0, (hP' k).1 1]
  have hH_ne : ∀ k i : Fin 2, 1 + budgetWitnessH k i * P k i ≠ 0 := fun k i ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp <;> linarith [(hP' k).1 0, (hP' k).1 1]
  have hG_ne : ∀ k i : Fin 2, 1 + budgetWitnessG k i * P k i ≠ 0 := fun k i ↦ by
    rcases fin2_cases i with rfl | rfl <;> simp <;> linarith [(hP' k).1 0, (hP' k).1 1]
  rw [twoUserSecrecyJacMatrix_quadForm 1 hH_ne hG_ne v, one_mul]
  have hle : ∑ i : Fin 2, ∑ j : Fin 2, budgetWitnessGamma i * budgetWitnessGamma j *
      (((budgetWitnessG 0 i * v (0, i) + budgetWitnessG 1 j * v (1, j)) /
          (1 + budgetWitnessG 0 i * P 0 i + budgetWitnessG 1 j * P 1 j)) ^ 2 -
        ((budgetWitnessH 0 i * v (0, i) + budgetWitnessH 1 j * v (1, j)) /
          (1 + budgetWitnessH 0 i * P 0 i + budgetWitnessH 1 j * P 1 j)) ^ 2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2, (1 / 4 : ℝ) *
        ((budgetWitnessG 0 i * v (0, i) + budgetWitnessG 1 j * v (1, j)) ^ 2 -
          (budgetWitnessH 0 i * v (0, i) + budgetWitnessH 1 j * v (1, j)) ^ 2 / 25) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hgam : budgetWitnessGamma i * budgetWitnessGamma j = 1 / 4 := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp <;> norm_num
    have hDg : 1 ≤ 1 + budgetWitnessG 0 i * P 0 i + budgetWitnessG 1 j * P 1 j := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp <;> linarith [(hP' 0).1 0, (hP' 0).1 1, (hP' 1).1 0, (hP' 1).1 1]
    have hDh : 0 < 1 + budgetWitnessH 0 i * P 0 i + budgetWitnessH 1 j * P 1 j ∧
        1 + budgetWitnessH 0 i * P 0 i + budgetWitnessH 1 j * P 1 j ≤ 5 := by
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp <;> constructor <;>
        linarith [(hP' 0).1 0, (hP' 0).1 1, (hP' 1).1 0, (hP' 1).1 1,
          hP_le 0 0, hP_le 0 1, hP_le 1 0, hP_le 1 1]
    have heve : ((budgetWitnessG 0 i * v (0, i) + budgetWitnessG 1 j * v (1, j)) /
        (1 + budgetWitnessG 0 i * P 0 i + budgetWitnessG 1 j * P 1 j)) ^ 2 ≤
        (budgetWitnessG 0 i * v (0, i) + budgetWitnessG 1 j * v (1, j)) ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
    have hbob : (budgetWitnessH 0 i * v (0, i) + budgetWitnessH 1 j * v (1, j)) ^ 2 / 25 ≤
        ((budgetWitnessH 0 i * v (0, i) + budgetWitnessH 1 j * v (1, j)) /
          (1 + budgetWitnessH 0 i * P 0 i + budgetWitnessH 1 j * P 1 j)) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hDh.1) (by nlinarith)
    rw [hgam]; linarith
  refine hle.trans ?_
  simp only [Fin.sum_univ_two, budgetWitnessH_zero, budgetWitnessH_one,
    budgetWitnessG_zero, budgetWitnessG_one, hv1]
  nlinarith [sq_nonneg (v (0, 0) + v (1, 0))]

/-- `IsDiagonallyStrictlyConcaveOn` holds on the tight simplex
`budgetSimplexSet budgetWitnessGamma (1 / 4)` for every positive uniform weight `c > 0`. -/
theorem isDiagonallyStrictlyConcaveOn_budgetWitness {c : ℝ} (hc : 0 < c) :
    GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun _ : Fin 2 ↦ lpStrategySet (budgetSimplexSet budgetWitnessGamma (1 / 4))) (fun _ ↦ c)
      (fun k P ↦ twoUserDegradedAvgUtility 1 budgetWitnessGamma budgetWitnessH budgetWitnessG
        k (fun j ↦ WithLp.ofLp (P j))) := by
  refine isDiagonallyStrictlyConcaveOn_budget_of_quadForm_le (κ := 4 / 25) hc (by norm_num)
    one_pos (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) fun P x y hP hx hy ↦ ?_
  have hb := budgetWitness_quadForm_le hP hx hy
  have hv1 : ∀ k : Fin 2, y k 1 - x k 1 = -(y k 0 - x k 0) := fun k ↦ by
    have hx_eq := (mem_budgetSimplexSet_iff.mp (hx k)).2
    have hy_eq := (mem_budgetSimplexSet_iff.mp (hy k)).2
    simp only [Fin.sum_univ_two, budgetWitnessGamma_zero, budgetWitnessGamma_one] at hx_eq hy_eq
    linarith
  dsimp only at hb ⊢; simp only [Fin.sum_univ_two, hv1 0, hv1 1, neg_sq]; linarith

/-- Unique pure-strategy Bayesian equilibrium on `avgPowerStrategySet budgetWitnessGamma (1 / 4)`
obtained via tangent-space diagonal strict concavity on `budgetSimplexSet`. -/
theorem existsUnique_isBayesianEquilibriumOn_avgPower_budgetWitness :
    ∃! P : Fin 2 → Fin 2 → ℝ,
      IsBayesianEquilibriumOn
        (fun _ : Fin 2 ↦ avgPowerStrategySet budgetWitnessGamma (1 / 4))
        (twoUserAvgUtility 1 budgetWitnessGamma budgetWitnessH budgetWitnessG) P :=
  existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc one_pos
    (fun i ↦ by rcases fin2_cases i with rfl | rfl <;> simp) (fun _ ↦ by norm_num) (fun _ ↦ one_pos)
    (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (fun _ i ↦ by rcases fin2_cases i with rfl | rfl <;> simp)
    (fun P hP k i j ↦ (budgetWitness_strictDegraded hP k i j).1)
    (fun P hP k i j ↦ (budgetWitness_strictDegraded hP k i j).2)
    (isDiagonallyStrictlyConcaveOn_budgetWitness one_pos)

end TwoStateBudgetWitness

/-! ### 3. Product-channel ($L = 2$, $\overline{P} = 1/10$) tangent-hyperplane concavity -/

section ProductChannelTightSimplex

private lemma secV_prob_eq (p : Fin 2 × Fin 2) :
    productJointProb secVAlpha secVBeta p = 1 / 4 := by
  rcases p with ⟨i, j⟩
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp <;> norm_num

private lemma secV_budget_sum_diff_zero {x y : Fin 2 × Fin 2 → ℝ}
    (hx : x ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))
    (hy : y ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10)) :
    ∑ p : Fin 2 × Fin 2, (y p - x p) = 0 := by
  have hx_eq := (mem_budgetSimplexSet_iff.mp hx).2
  have hy_eq := (mem_budgetSimplexSet_iff.mp hy).2
  have hsub : (1 / 4 : ℝ) * ∑ p : Fin 2 × Fin 2, (y p - x p) =
      (∑ p, productJointProb secVAlpha secVBeta p * y p) -
        ∑ p, productJointProb secVAlpha secVBeta p * x p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [secV_prob_eq]; ring
  linarith

private lemma secV_budget_coord_le {Pk : Fin 2 × Fin 2 → ℝ}
    (hPk : Pk ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))
    (p : Fin 2 × Fin 2) : Pk p ≤ 2 / 5 := by
  have h := mem_budgetSimplexSet_iff.mp hPk
  have h1 := (Finset.single_le_sum (fun q _ ↦ mul_nonneg (by rw [secV_prob_eq]; norm_num) (h.1 q))
    (Finset.mem_univ p)).trans h.2.le
  rw [secV_prob_eq] at h1; linarith

private lemma secV_eve_sum_sq_le (u w : Fin 2 × Fin 2 → ℝ) :
    ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (secVG p.2 * u p + secVG q.2 * w q) ^ 2 ≤
      (18 / 25 : ℝ) * ((∑ p, u p ^ 2) + ∑ q, w q ^ 2) := by
  have hG_sq : ∀ j : Fin 2, secVG j ^ 2 ≤ 9 / 100 := fun j ↦ by
    rcases fin2_cases j with rfl | rfl <;> simp <;> norm_num
  have hterm : ∀ p q : Fin 2 × Fin 2,
      (secVG p.2 * u p + secVG q.2 * w q) ^ 2 ≤ (9 / 50 : ℝ) * (u p ^ 2 + w q ^ 2) :=
    fun p q ↦ by
      have h1 := hG_sq p.2; have h2 := hG_sq q.2
      nlinarith [sq_nonneg (secVG p.2 * u p - secVG q.2 * w q), sq_nonneg (u p), sq_nonneg (w q)]
  calc ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (secVG p.2 * u p + secVG q.2 * w q) ^ 2
      ≤ ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (9 / 50 : ℝ) * (u p ^ 2 + w q ^ 2) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm p q
    _ = (18 / 25 : ℝ) * ((∑ p, u p ^ 2) + ∑ q, w q ^ 2) := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private lemma sum_add_sq_prod (f g : Fin 2 × Fin 2 → ℝ) :
    ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (f p + g q) ^ 2 =
      4 * (∑ p, f p ^ 2) + 4 * (∑ q, g q ^ 2) + 2 * (∑ p, f p) * (∑ q, g q) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private lemma secV_bob_sum_sq_ge {u w : Fin 2 × Fin 2 → ℝ}
    (hu : ∑ p, u p = 0) (hw : ∑ q, w q = 0) :
    (23 / 2 : ℝ) * ((∑ p, u p ^ 2) + ∑ q, w q ^ 2) ≤
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (secVH p.1 * u p + secVH q.1 * w q) ^ 2 := by
  rw [sum_add_sq_prod (fun p ↦ secVH p.1 * u p) (fun q ↦ secVH q.1 * w q)]
  have h1d : ∀ v : Fin 2 × Fin 2 → ℝ, ∑ p, v p = 0 →
      (23 / 2 : ℝ) * (∑ p, v p ^ 2) ≤
        4 * (∑ p, (secVH p.1 * v p) ^ 2) - (∑ p, secVH p.1 * v p) ^ 2 := fun v hv ↦ by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, secVH_zero, secVH_one] at hv ⊢
    have hlin : 2 * v (0, 0) + 2 * v (0, 1) + (7 / 2 * v (1, 0) + 7 / 2 * v (1, 1)) =
        -(3 / 2 : ℝ) * (v (0, 0) + v (0, 1)) := by linarith
    rw [hlin]
    nlinarith [sq_nonneg (v (0, 0) - v (0, 1)), sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]
  nlinarith [h1d u hu, h1d w hw,
    sq_nonneg ((∑ p, secVH p.1 * u p) + ∑ q, secVH q.1 * w q)]

/-- Tangent-hyperplane negative-definiteness bound on the $L = 2$, $\overline{P} = 1 / 10$
tight budget simplex: for `v = y - x` with `x, y ∈ budgetSimplexSet`,
$v^T J(\mathbf{P}) v \le -(1379 / 288800) \|v\|_2^2$. -/
theorem secV_budget_quadForm_le {P x y : Fin 2 → Fin 2 × Fin 2 → ℝ}
    (hP : ∀ k, P k ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))
    (hx : ∀ k, x k ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))
    (hy : ∀ k, y k ∈ budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10)) :
    let v : Fin 2 × (Fin 2 × Fin 2) → ℝ := fun q ↦ y q.1 q.2 - x q.1 q.2
    v ⬝ᵥ (twoUserSecrecyJacMatrix 1 (productJointProb secVAlpha secVBeta)
      (productBobGain secVH) (productEveGain secVG) (fun _ ↦ 1) P *ᵥ v) ≤
      -(1379 / 288800 : ℝ) *
        ((∑ p : Fin 2 × Fin 2, v (0, p) ^ 2) + ∑ q : Fin 2 × Fin 2, v (1, q) ^ 2) := by
  intro v
  have hP_nn : ∀ k p, 0 ≤ P k p := fun k p ↦ (mem_budgetSimplexSet_iff.mp (hP k)).1 p
  have hH_ne : ∀ k p, 1 + productBobGain secVH k p * P k p ≠ 0 := fun k p ↦
    (twoUserInterference_pos one_pos (by simp [(secVH_pos p.1).le]) (hP_nn k p)).ne'
  have hG_ne : ∀ k p, 1 + productEveGain secVG k p * P k p ≠ 0 := fun k p ↦
    (twoUserInterference_pos one_pos (by simp [(secVG_pos p.2).le]) (hP_nn k p)).ne'
  rw [twoUserSecrecyJacMatrix_quadForm 1 hH_ne hG_ne v, one_mul]
  let u : Fin 2 × Fin 2 → ℝ := fun p ↦ v (0, p)
  let w : Fin 2 × Fin 2 → ℝ := fun q ↦ v (1, q)
  have hterm : ∀ p q : Fin 2 × Fin 2,
      productJointProb secVAlpha secVBeta p * productJointProb secVAlpha secVBeta q *
        (((productEveGain secVG 0 p * v (0, p) + productEveGain secVG 1 q * v (1, q)) /
            (1 + productEveGain secVG 0 p * P 0 p + productEveGain secVG 1 q * P 1 q)) ^ 2 -
          ((productBobGain secVH 0 p * v (0, p) + productBobGain secVH 1 q * v (1, q)) /
            (1 + productBobGain secVH 0 p * P 0 p + productBobGain secVH 1 q * P 1 q)) ^ 2) ≤
        (1 / 16 : ℝ) * ((secVG p.2 * u p + secVG q.2 * w q) ^ 2 -
          (25 / 361 : ℝ) * (secVH p.1 * u p + secVH q.1 * w q) ^ 2) := fun p q ↦ by
    rw [secV_prob_eq p, secV_prob_eq q]
    simp only [productEveGain_apply, productBobGain_apply]
    have hDg : 1 ≤ 1 + secVG p.2 * P 0 p + secVG q.2 * P 1 q := by
      linarith [mul_nonneg (secVG_pos p.2).le (hP_nn 0 p),
        mul_nonneg (secVG_pos q.2).le (hP_nn 1 q)]
    have hDh_pos : 0 < 1 + secVH p.1 * P 0 p + secVH q.1 * P 1 q := by
      linarith [mul_nonneg (secVH_pos p.1).le (hP_nn 0 p),
        mul_nonneg (secVH_pos q.1).le (hP_nn 1 q)]
    have hDh_ub : 1 + secVH p.1 * P 0 p + secVH q.1 * P 1 q ≤ 19 / 5 := by
      have hb0 := mul_le_mul (secVH_bounds p.1).2 (secV_budget_coord_le (hP 0) p)
        (hP_nn 0 p) (by norm_num)
      have hb1 := mul_le_mul (secVH_bounds q.1).2 (secV_budget_coord_le (hP 1) q)
        (hP_nn 1 q) (by norm_num)
      linarith
    have heve : ((secVG p.2 * u p + secVG q.2 * w q) /
        (1 + secVG p.2 * P 0 p + secVG q.2 * P 1 q)) ^ 2 ≤
        (secVG p.2 * u p + secVG q.2 * w q) ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
    have hbob : (25 / 361 : ℝ) * (secVH p.1 * u p + secVH q.1 * w q) ^ 2 ≤
        ((secVH p.1 * u p + secVH q.1 * w q) /
          (1 + secVH p.1 * P 0 p + secVH q.1 * P 1 q)) ^ 2 := by
      rw [div_pow]
      have hdiv : (25 / 361 : ℝ) * (secVH p.1 * u p + secVH q.1 * w q) ^ 2 =
          (secVH p.1 * u p + secVH q.1 * w q) ^ 2 / (361 / 25) := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hDh_pos) (by nlinarith)
    dsimp only [u, w] at heve hbob; linarith
  have hsum_le : ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
      productJointProb secVAlpha secVBeta p * productJointProb secVAlpha secVBeta q *
        (((productEveGain secVG 0 p * v (0, p) + productEveGain secVG 1 q * v (1, q)) /
            (1 + productEveGain secVG 0 p * P 0 p + productEveGain secVG 1 q * P 1 q)) ^ 2 -
          ((productBobGain secVH 0 p * v (0, p) + productBobGain secVH 1 q * v (1, q)) /
            (1 + productBobGain secVH 0 p * P 0 p + productBobGain secVH 1 q * P 1 q)) ^ 2) ≤
      (1 / 16 : ℝ) * ((∑ p, ∑ q, (secVG p.2 * u p + secVG q.2 * w q) ^ 2) -
        (25 / 361 : ℝ) * ∑ p, ∑ q, (secVH p.1 * u p + secVH q.1 * w q) ^ 2) := by
    refine (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm p q).trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have heve_tot := secV_eve_sum_sq_le u w
  have hbob_tot := secV_bob_sum_sq_ge (secV_budget_sum_diff_zero (hx 0) (hy 0))
    (secV_budget_sum_diff_zero (hx 1) (hy 1))
  dsimp only [u, w] at hsum_le heve_tot hbob_tot; linarith

/-- On the $L = 2$ product channel ($\sigma^2 = 1$, `secVAlpha`, `secVBeta`, `secVH`, `secVG`)
with budget $\overline{P} = 1 / 10$, `IsDiagonallyStrictlyConcaveOn` holds on `budgetSimplexSet`
for `twoUserDegradedAvgUtility` ($c > 0$). -/
theorem isDiagonallyStrictlyConcaveOn_secV_budget {c : ℝ} (hc : 0 < c) :
    GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun _ : Fin 2 ↦ lpStrategySet
        (budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))) (fun _ ↦ c)
      (fun k P ↦ twoUserDegradedAvgUtility 1 (productJointProb secVAlpha secVBeta)
        (productBobGain secVH) (productEveGain secVG) k (fun j ↦ WithLp.ofLp (P j))) :=
  isDiagonallyStrictlyConcaveOn_budget_of_quadForm_le (κ := 1379 / 288800) hc (by norm_num) one_pos
    (fun _ p ↦ by simp [(secVH_pos p.1).le]) (fun _ p ↦ by simp [(secVG_pos p.2).le])
    fun _ _ _ hP hx hy ↦ secV_budget_quadForm_le hP hx hy

/-- On the $L = 2$ product channel ($\sigma^2 = 1$, `secVAlpha`, `secVBeta`, `secVH`, `secVG`)
with budget $\overline{P} = 1 / 10$, `IsDiagonallyStrictlyConcaveOn` holds on `budgetSimplexSet`
for `productTwoUserAvgUtility` ($c > 0$). -/
theorem isDiagonallyStrictlyConcaveOn_secV_budget_product {c : ℝ} (hc : 0 < c) :
    GameTheory.IsDiagonallyStrictlyConcaveOn
      (fun _ : Fin 2 ↦ lpStrategySet
        (budgetSimplexSet (productJointProb secVAlpha secVBeta) (1 / 10))) (fun _ ↦ c)
      (fun k P ↦ productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG k
        (fun j ↦ WithLp.ofLp (P j))) := by
  have heq : (fun k (P : Fin 2 → EuclideanSpace ℝ (Fin 2 × Fin 2)) ↦
      productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG k (fun j ↦ WithLp.ofLp (P j))) =
      fun k P ↦ twoUserDegradedAvgUtility 1 (productJointProb secVAlpha secVBeta)
        (productBobGain secVH) (productEveGain secVG) k (fun j ↦ WithLp.ofLp (P j)) :=
    funext fun _ ↦ funext fun _ ↦ productTwoUserAvgUtility_eq_twoUserDegradedAvgUtility ..
  rw [heq]; exact isDiagonallyStrictlyConcaveOn_secV_budget hc

/-- Unique pure-strategy Bayesian equilibrium on `avgPowerStrategySet` ($\overline{P} = 1 / 10$)
for `twoUserAvgUtility` on the $L = 2$ product channel. -/
theorem existsUnique_isBayesianEquilibriumOn_secV_avgPower :
    ∃! P : Fin 2 → Fin 2 × Fin 2 → ℝ,
      IsBayesianEquilibriumOn
        (fun _ : Fin 2 ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))
        (twoUserAvgUtility 1 (productJointProb secVAlpha secVBeta)
          (productBobGain secVH) (productEveGain secVG)) P :=
  existsUnique_isBayesianEquilibriumOn_avgPower_of_tight_dsc one_pos
    (productJointProb_pos secVAlpha_pos secVBeta_pos) (fun _ ↦ by norm_num) (fun _ ↦ one_pos)
    (fun _ p ↦ by simp [(secVH_pos p.1).le]) (fun _ p ↦ by simp [(secVG_pos p.2).le])
    (fun P hP k p q ↦ by
      simpa only [productEveGain_apply] using
        effectiveGain_nonneg (secVG_pos p.2).le one_pos (secVG_pos q.2).le ((hP (oppPlayer k)).1 q))
    (fun P hP k p q ↦ by
      simpa only [productEveGain_apply, productBobGain_apply] using
        secV_strictDegraded_of_pBar_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4)
          (hP (oppPlayer k)) p.1 p.2 q.1 q.2)
    (isDiagonallyStrictlyConcaveOn_secV_budget one_pos)

/-- Unique pure-strategy Bayesian equilibrium on `avgPowerStrategySet` ($\overline{P} = 1 / 10$)
for `productTwoUserAvgUtility` on the $L = 2$ product channel. -/
theorem existsUnique_isBayesianEquilibriumOn_secV_product :
    ∃! P : Fin 2 → Fin 2 × Fin 2 → ℝ,
      IsBayesianEquilibriumOn
        (fun _ : Fin 2 ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))
        (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) P :=
  existsUnique_isBayesianEquilibriumOn_product_of_tight_dsc one_pos secVAlpha_pos secVBeta_pos
    (by norm_num) (fun _ ↦ one_pos) (fun i ↦ (secVH_pos i).le) (fun j ↦ (secVG_pos j).le)
    (fun _ hPopp ↦ secV_strictDegraded_of_pBar_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4) hPopp)
    (isDiagonallyStrictlyConcaveOn_secV_budget one_pos)

end ProductChannelTightSimplex

end Papers.arxiv_2306_09209

end
