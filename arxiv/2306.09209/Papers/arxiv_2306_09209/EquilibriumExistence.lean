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

public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Papers.arxiv_2306_09209.BayesianGame

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence and Uniqueness of Pure-Strategy Bayesian Equilibria

This module formalizes the pure-strategy Bayesian equilibrium existence and uniqueness theory from
Section III-A (`Theorem 1`, lines 119–125 and 235) of Rashid, Haddad, and Shah
(`arXiv:2306.09209v2`):

1. **Unconditional existence via Debreu–Glicksberg–Fan**: pure-strategy Bayesian equilibria exist on
   any nonempty compact convex strategy sets $S_k \subseteq \mathbb{R}_{\ge 0}^{T_k}$ (including
   both box constraints and average-power simplices) for two users and for arbitrary $K$ users
   (`exists_isBayesianEquilibriumOn_twoUser`, `exists_isBayesianEquilibriumOn_multiUser`,
   `exists_isBayesianEquilibriumOn_multiUser_product`).
2. **Unconditional uniqueness on the Section III box strategy space**: on the action sets
   $\mathcal{P}_k = [0, P_k^{\max}]^{T_k}$ of $\mathcal{G}_{\mathrm{F\text{-}MAC\text{-}WT}}$
   (`\label{eq:8}`, line 102), strict degradedness yields a unique pure-strategy Bayesian
   equilibrium for both $2$ users and arbitrary $K$ users
   (`existsUnique_isBayesianEquilibriumOn_box`,
   `existsUnique_isBayesianEquilibriumOn_multiUser_box`,
   `existsUnique_isBayesianEquilibriumOn_multiUser_box_log2`).
3. **Uniqueness under Rosen's diagonal strict concavity**: when unilateral payoffs are concave and
   differentiable and `GameTheory.weightedNegPseudogradient` is continuous and diagonally strictly
   concave on `GameTheory.piLpStrategySet S`, there exists a unique pure-strategy Bayesian
   equilibrium (`existsUnique_isBayesianEquilibriumOn_of_dsc`).

## Main declarations

- `Papers.«arxiv-2306.09209».exists_isBayesianEquilibriumOn_twoUser`
- `Papers.«arxiv-2306.09209».exists_isBayesianEquilibriumOn_multiUser`
- `Papers.«arxiv-2306.09209».exists_isBayesianEquilibriumOn_multiUser_product`
- `Papers.«arxiv-2306.09209».existsUnique_isBayesianEquilibriumOn_box`
- `Papers.«arxiv-2306.09209».existsUnique_isBayesianEquilibriumOn_multiUser_box`
- `Papers.«arxiv-2306.09209».existsUnique_isBayesianEquilibriumOn_multiUser_box_log2`
- `Papers.«arxiv-2306.09209».existsUnique_isBayesianEquilibriumOn_of_dsc`

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`):

- `\label{eq:8}` (lines 94–110) and Theorem 1 (lines 119–125, 235):
  `exists_isBayesianEquilibriumOn_twoUser`, `exists_isBayesianEquilibriumOn_multiUser`,
  `exists_isBayesianEquilibriumOn_multiUser_product`,
  `existsUnique_isBayesianEquilibriumOn_box`,
  `existsUnique_isBayesianEquilibriumOn_multiUser_box`,
  `existsUnique_isBayesianEquilibriumOn_multiUser_box_log2`,
  `existsUnique_isBayesianEquilibriumOn_of_dsc`.
-/

public section

namespace Papers.arxiv_2306_09209

open GameTheory Set

section EquilibriumExistenceAndUniqueness

private lemma continuousAt_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma concaveOn_comp_eval_loc {T : Type*} {S : Set (T → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ P ∈ S, ∀ i, 0 ≤ P i) (i : T) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ S (fun P : T → ℝ ↦ f (P i)) :=
  ⟨hS, fun P₁ hP₁ P₂ hP₂ _ _ ha hb hab ↦
    hf.2 (hS_nonneg P₁ hP₁ i) (hS_nonneg P₂ hP₂ i) ha hb hab⟩

private lemma concaveOn_finset_sum_loc {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab

variable {M : Type*} [Fintype M]

private lemma continuousOn_twoUserAvgUtility {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Fin 2 → Set (M → ℝ)}
    (hsigma : 0 < sigmaSq) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i) (k : Fin 2) :
    ContinuousOn (twoUserAvgUtility sigmaSq gamma hGain gGain k) (Set.pi Set.univ S) := by
  intro P hP
  refine ContinuousAt.continuousWithinAt ?_
  have heq : twoUserAvgUtility sigmaSq gamma hGain gGain k = fun Q ↦
      ∑ j : M, ∑ i : M, gamma j * gamma i * singleStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (Q (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (Q (oppPlayer k) j))
        (Q k i) := funext fun Q ↦ twoUserAvgUtility_def sigmaSq gamma hGain gGain k Q
  rw [heq]
  refine continuousAt_finset_sum_loc Finset.univ fun j _ ↦
    continuousAt_finset_sum_loc Finset.univ fun i _ ↦ ?_
  refine ContinuousAt.mul continuousAt_const ?_
  simp only [singleStateSecrecy_def, posPart_def]
  have hPk : 0 ≤ P k i := hS_nonneg k (P k) (hP k (mem_univ k)) i
  have hPl : 0 ≤ P (oppPlayer k) j :=
    hS_nonneg (oppPlayer k) (P (oppPlayer k)) (hP (oppPlayer k) (mem_univ _)) j
  have hdenB : sigmaSq + hGain (oppPlayer k) j * P (oppPlayer k) j ≠ 0 :=
    (twoUserInterference_pos hsigma (hH (oppPlayer k) j) hPl).ne'
  have hdenE : sigmaSq + gGain (oppPlayer k) j * P (oppPlayer k) j ≠ 0 :=
    (twoUserInterference_pos hsigma (hG (oppPlayer k) j) hPl).ne'
  have hzetaB_nonneg :
      0 ≤ effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j) :=
    effectiveGain_nonneg (hH k i) hsigma (hH (oppPlayer k) j) hPl
  have hzetaE_nonneg :
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) :=
    effectiveGain_nonneg (hG k i) hsigma (hG (oppPlayer k) j) hPl
  have hcoord (l : Fin 2) (m : M) : ContinuousAt (fun Q : Fin 2 → M → ℝ ↦ Q l m) P :=
    ((continuous_apply m).comp (continuous_apply l)).continuousAt
  have hcontZetaB : ContinuousAt
      (fun Q : Fin 2 → M → ℝ ↦
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (Q (oppPlayer k) j)) P :=
    continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul (hcoord (oppPlayer k) j))) hdenB
  have hcontZetaE : ContinuousAt
      (fun Q : Fin 2 → M → ℝ ↦
        effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (Q (oppPlayer k) j)) P :=
    continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul (hcoord (oppPlayer k) j))) hdenE
  have hlogB : ContinuousAt
      (fun Q : Fin 2 → M → ℝ ↦
        Real.log (1 +
          effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (Q (oppPlayer k) j) *
            Q k i)) P :=
    (continuousAt_const.add (hcontZetaB.mul (hcoord k i))).log
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hzetaB_nonneg hPk)).ne'
  have hlogE : ContinuousAt
      (fun Q : Fin 2 → M → ℝ ↦
        Real.log (1 +
          effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (Q (oppPlayer k) j) *
            Q k i)) P :=
    (continuousAt_const.add (hcontZetaE.mul (hcoord k i))).log
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hzetaE_nonneg hPk)).ne'
  exact continuousAt_const.max (hlogB.sub hlogE)

/-- Unconditional existence of a pure-strategy Bayesian equilibrium for the two-user fading
multiple-access wiretap game $\mathcal{G}_{\mathrm{F\text{-}MAC\text{-}WT}}$ on any nonempty
compact convex strategy sets $S_k \subseteq \mathbb{R}_{\ge 0}^M$, proved via the
Debreu–Glicksberg–Fan theorem (`GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn`). -/
theorem exists_isBayesianEquilibriumOn_twoUser {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Fin 2 → Set (M → ℝ)}
    (hne : ∀ k, (S k).Nonempty) (hcomp : ∀ k, IsCompact (S k)) (hconv : ∀ k, Convex ℝ (S k))
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i)
    (hsigma : 0 < sigmaSq) (hgamma : ∀ i, 0 ≤ gamma i)
    (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i) :
    ∃ P : Fin 2 → M → ℝ,
      IsBayesianEquilibriumOn S (twoUserAvgUtility sigmaSq gamma hGain gGain) P := by
  simp_rw [isBayesianEquilibriumOn_iff_isNashEquilibriumOn]
  refine GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp
    (fun k ↦ continuousOn_twoUserAvgUtility hsigma hH hG hS_nonneg k) ?_
  intro k P hP
  have hPopp : ∀ j, 0 ≤ P (oppPlayer k) j :=
    hS_nonneg (oppPlayer k) (P (oppPlayer k)) (hP (oppPlayer k) (mem_univ _))
  exact (concaveOn_twoUserAvgUtility (hconv k) (hS_nonneg k) hsigma hgamma hH hG k P
    hPopp).quasiconcaveOn

/-- Unconditional existence of a pure-strategy Bayesian equilibrium for the $K$-user fading
multiple-access wiretap game on any nonempty compact convex strategy sets
$S_k \subseteq \mathbb{R}_{\ge 0}^{T_k}$. -/
theorem exists_isBayesianEquilibriumOn_multiUser {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)]
    {sigmaSq : ℝ} {jointProb : (∀ k, T k) → ℝ} {hState gState : ∀ k, T k → ℝ}
    {S : ∀ k, Set (T k → ℝ)}
    (hne : ∀ k, (S k).Nonempty) (hcomp : ∀ k, IsCompact (S k)) (hconv : ∀ k, Convex ℝ (S k))
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ i, 0 ≤ Pk i)
    (hsigma : 0 < sigmaSq) (hprob : ∀ s, 0 ≤ jointProb s)
    (hH : ∀ k i, 0 ≤ hState k i) (hG : ∀ k i, 0 ≤ gState k i) :
    ∃ P : ∀ k, T k → ℝ,
      IsBayesianEquilibriumOn S (multiUserAvgUtility sigmaSq jointProb hState gState) P := by
  simp_rw [isBayesianEquilibriumOn_iff_isNashEquilibriumOn]
  have hterm_eq : ∀ (k : K) (s : ∀ j, T j) (P : ∀ j, T j → ℝ) (Pk : T k → ℝ),
      multiUserInstantSecrecy sigmaSq
        (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j))
        (fun j ↦ Function.update P k Pk j (s j)) k =
      singleStateSecrecy
        (hState k (s k) /
          multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k)
        (gState k (s k) /
          multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
        (Pk (s k)) := by
    intro k s P Pk
    have hupd : (fun j ↦ Function.update P k Pk j (s j)) =
        Function.update (fun j ↦ P j (s j)) k (Pk (s k)) := by
      ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    simp only [multiUserInstantSecrecy_def, multiUserInstantCapacity_def, singleStateSecrecy_def,
      hupd, multiUserInterference_update_self, Function.update_self, div_mul_eq_mul_div]
  refine GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp (fun k ↦ ?_)
    (fun k P hP ↦ ?_)
  · intro P hP
    refine ContinuousAt.continuousWithinAt ?_
    have heq : multiUserAvgUtility sigmaSq jointProb hState gState k = fun Q ↦
        ∑ s : ∀ j, T j, jointProb s * multiUserInstantSecrecy sigmaSq
          (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j)) (fun j ↦ Q j (s j)) k :=
      funext fun Q ↦ multiUserAvgUtility_def sigmaSq jointProb hState gState k Q
    rw [heq]
    refine continuousAt_finset_sum_loc Finset.univ fun s _ ↦ ContinuousAt.mul continuousAt_const ?_
    simp only [multiUserInstantSecrecy_def, multiUserInstantCapacity_def, posPart_def]
    have hpow_nonneg : ∀ j, 0 ≤ P j (s j) := fun j ↦ hS_nonneg j (P j) (hP j (mem_univ j)) (s j)
    have hdenH_pos : 0 < multiUserInterference sigmaSq (fun j ↦ hState j (s j))
        (fun j ↦ P j (s j)) k :=
      multiUserInterference_pos hsigma (fun j ↦ hH j (s j)) hpow_nonneg k
    have hdenG_pos : 0 < multiUserInterference sigmaSq (fun j ↦ gState j (s j))
        (fun j ↦ P j (s j)) k :=
      multiUserInterference_pos hsigma (fun j ↦ hG j (s j)) hpow_nonneg k
    have hcoord (j : K) : ContinuousAt (fun Q : ∀ l, T l → ℝ ↦ Q j (s j)) P :=
      ((continuous_apply (s j)).comp (continuous_apply j)).continuousAt
    have hcontIntH : ContinuousAt
        (fun Q : ∀ l, T l → ℝ ↦
          multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ Q j (s j)) k) P := by
      have hint : (fun Q : ∀ l, T l → ℝ ↦
          multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ Q j (s j)) k) =
          fun Q ↦ sigmaSq + ∑ l ∈ Finset.univ.erase k, hState l (s l) * Q l (s l) :=
        funext fun Q ↦ multiUserInterference_def _ _ _ _
      rw [hint]
      exact continuousAt_const.add
        (continuousAt_finset_sum_loc (Finset.univ.erase k) fun l _ ↦
          continuousAt_const.mul (hcoord l))
    have hcontIntG : ContinuousAt
        (fun Q : ∀ l, T l → ℝ ↦
          multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ Q j (s j)) k) P := by
      have hint : (fun Q : ∀ l, T l → ℝ ↦
          multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ Q j (s j)) k) =
          fun Q ↦ sigmaSq + ∑ l ∈ Finset.univ.erase k, gState l (s l) * Q l (s l) :=
        funext fun Q ↦ multiUserInterference_def _ _ _ _
      rw [hint]
      exact continuousAt_const.add
        (continuousAt_finset_sum_loc (Finset.univ.erase k) fun l _ ↦
          continuousAt_const.mul (hcoord l))
    have hnumH_nonneg : 0 ≤ hState k (s k) * P k (s k) := mul_nonneg (hH k (s k)) (hpow_nonneg k)
    have hnumG_nonneg : 0 ≤ gState k (s k) * P k (s k) := mul_nonneg (hG k (s k)) (hpow_nonneg k)
    have hlogH : ContinuousAt
        (fun Q : ∀ l, T l → ℝ ↦
          Real.log (1 + hState k (s k) * Q k (s k) /
            multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ Q j (s j)) k)) P :=
      (continuousAt_const.add ((continuousAt_const.mul (hcoord k)).div hcontIntH
        hdenH_pos.ne')).log
        (add_pos_of_pos_of_nonneg one_pos (div_nonneg hnumH_nonneg hdenH_pos.le)).ne'
    have hlogG : ContinuousAt
        (fun Q : ∀ l, T l → ℝ ↦
          Real.log (1 + gState k (s k) * Q k (s k) /
            multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ Q j (s j)) k)) P :=
      (continuousAt_const.add ((continuousAt_const.mul (hcoord k)).div hcontIntG
        hdenG_pos.ne')).log
        (add_pos_of_pos_of_nonneg one_pos (div_nonneg hnumG_nonneg hdenG_pos.le)).ne'
    exact continuousAt_const.max (hlogH.sub hlogG)
  · have hfun : (fun Pk : T k → ℝ ↦
        multiUserAvgUtility sigmaSq jointProb hState gState k (Function.update P k Pk)) =
        fun Pk : T k → ℝ ↦ ∑ s : ∀ j, T j,
          (jointProb s) •
            singleStateSecrecy
              (hState k (s k) /
                multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k)
              (gState k (s k) /
                multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
              (Pk (s k)) := by
      ext Pk
      rw [multiUserAvgUtility_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hterm_eq, smul_eq_mul]
    rw [hfun]
    refine (concaveOn_finset_sum_loc (hconv k) Finset.univ fun s _ ↦ ?_).quasiconcaveOn
    have hpow_nonneg : ∀ j, 0 ≤ P j (s j) := fun j ↦ hS_nonneg j (P j) (hP j (mem_univ j)) (s j)
    have hB : 0 ≤ hState k (s k) /
        multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k :=
      div_nonneg (hH k (s k))
        (multiUserInterference_pos hsigma (fun j ↦ hH j (s j)) hpow_nonneg k).le
    have hE : 0 ≤ gState k (s k) /
        multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k :=
      div_nonneg (hG k (s k))
        (multiUserInterference_pos hsigma (fun j ↦ hG j (s j)) hpow_nonneg k).le
    exact (concaveOn_comp_eval_loc (hconv k) (hS_nonneg k) (s k)
      (concaveOn_singleStateSecrecy hB hE)).smul (hprob s)

/-- Specialization of `exists_isBayesianEquilibriumOn_multiUser` to the $K$-user product channel
distribution `multiUserProductProb alpha beta` on $\mathcal{T}_k = L \times L$. -/
theorem exists_isBayesianEquilibriumOn_multiUser_product {K L : Type*} [Fintype K] [DecidableEq K]
    [Fintype L] {sigmaSq : ℝ} {alpha beta h g : K → L → ℝ} {S : K → Set (L × L → ℝ)}
    (hne : ∀ k, (S k).Nonempty) (hcomp : ∀ k, IsCompact (S k)) (hconv : ∀ k, Convex ℝ (S k))
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ p, 0 ≤ Pk p)
    (hsigma : 0 < sigmaSq) (ha : ∀ k i, 0 ≤ alpha k i) (hb : ∀ k j, 0 ≤ beta k j)
    (hH : ∀ k i, 0 ≤ h k i) (hG : ∀ k j, 0 ≤ g k j) :
    ∃ P : K → L × L → ℝ,
      IsBayesianEquilibriumOn S
        (multiUserAvgUtilityLog2 sigmaSq (multiUserProductProb alpha beta)
          (fun k p ↦ h k p.1) (fun k p ↦ g k p.2)) P := by
  obtain ⟨P, hP⟩ := exists_isBayesianEquilibriumOn_multiUser hne hcomp hconv hS_nonneg hsigma
    (multiUserProductProb_nonneg ha hb) (fun k p ↦ hH k p.1) (fun k p ↦ hG k p.2)
  exact ⟨P, isBayesianEquilibriumOn_multiUserAvgUtilityLog2_iff.mpr hP⟩

/-- For a strictly degraded two-user fading multiple-access wiretap channel
($\zeta_{lj}^b > \zeta_{lj}^e \ge 0$ on $\mathcal{P}_k = [0, P_k^{\max}]^M$) with positive state
probabilities $\gamma_i > 0$ and $P_k^{\max} \ge 0$, there exists a **unique** pure-strategy
Bayesian equilibrium on `boxStrategySet` (namely full power allocation $P_{ki}^* = P_k^{\max}$). -/
theorem existsUnique_isBayesianEquilibriumOn_box [Nonempty M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {pMax : Fin 2 → ℝ}
    (hpMax : ∀ k, 0 ≤ pMax k) (hgamma : ∀ i, 0 < gamma i)
    (hE : ∀ (P : Fin 2 → M → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) → ∀ k i j,
      0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ (P : Fin 2 → M → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) → ∀ k i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    ∃! P : Fin 2 → M → ℝ,
      IsBayesianEquilibriumOn (fun k ↦ boxStrategySet (pMax k))
        (twoUserAvgUtility sigmaSq gamma hGain gGain) P := by
  let Pstar : Fin 2 → M → ℝ := fun k _ ↦ pMax k
  have hPstar_mem : ∀ k, Pstar k ∈ boxStrategySet (pMax k) :=
    fun k _ ↦ ⟨hpMax k, le_rfl⟩
  have hdom : ∀ (P : Fin 2 → M → ℝ) (hP : ∀ k, P k ∈ boxStrategySet (pMax k)) (k : Fin 2)
      (Pk : M → ℝ) (hPk : Pk ∈ boxStrategySet (pMax k)),
      twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk) ≤
        twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k (Pstar k)) ∧
      (Pk ≠ Pstar k →
        twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk) <
          twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k (Pstar k))) := by
    intro P hP k Pk hPk
    simp only [twoUserAvgUtility_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k)]
    have hle_term : ∀ j i : M,
        gamma j * gamma i *
          singleStateSecrecy
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (Pk i) ≤
        gamma j * gamma i *
          singleStateSecrecy
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (Pstar k i) := by
      intro j i
      rw [singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k i j) (hdeg P hP k i j).le
          (hPk i).1,
        singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k i j) (hdeg P hP k i j).le
          (hpMax k)]
      exact mul_le_mul_of_nonneg_left
        ((strictMonoOn_degradedStateSecrecy (hE P hP k i j) (hdeg P hP k i j)).monotoneOn
          (hPk i).1 (hpMax k) (hPk i).2)
        (mul_nonneg (hgamma j).le (hgamma i).le)
    refine ⟨Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hle_term j i, fun hne ↦ ?_⟩
    classical
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    let j₀ : M := Classical.arbitrary M
    have hlt_i₀ : Pk i₀ < Pstar k i₀ := lt_of_le_of_ne (hPk i₀).2 hi₀
    refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hle_term j i)
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun i _ ↦ hle_term j₀ i)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
    rw [singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k i₀ j₀) (hdeg P hP k i₀ j₀).le
        (hPk i₀).1,
      singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k i₀ j₀) (hdeg P hP k i₀ j₀).le
        (hpMax k)]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_degradedStateSecrecy (hE P hP k i₀ j₀) (hdeg P hP k i₀ j₀)
        (hPk i₀).1 (hpMax k) hlt_i₀)
      (mul_pos (hgamma j₀) (hgamma i₀))
  refine ⟨Pstar, ?_, fun P (hP : IsBayesianEquilibriumOn _ _ P) ↦ ?_⟩
  · change IsBayesianEquilibriumOn (fun k ↦ boxStrategySet (pMax k))
      (twoUserAvgUtility sigmaSq gamma hGain gGain) Pstar
    rw [isBayesianEquilibriumOn_iff]
    refine ⟨hPstar_mem, fun k Pk hPk ↦ ?_⟩
    simpa only [Function.update_eq_self] using (hdom Pstar hPstar_mem k Pk hPk).1
  · rw [isBayesianEquilibriumOn_iff] at hP
    ext k i
    by_contra hne
    have hne_fn : P k ≠ Pstar k := fun h ↦ hne (congrFun h i)
    have hlt := (hdom P hP.1 k (P k) (hP.1 k)).2 hne_fn
    rw [Function.update_eq_self] at hlt
    exact not_le_of_gt hlt (hP.2 k (Pstar k) (hPstar_mem k))

/-- For a strictly degraded $K$-user fading multiple-access wiretap channel on the box strategy
space $\mathcal{P}_k = [0, P_k^{\max}]^{T_k}$ with positive marginal state probabilities and
$P_k^{\max} \ge 0$, there exists a **unique** pure-strategy Bayesian equilibrium (namely full power
allocation $P_{k,t}^* = P_k^{\max}$). -/
theorem existsUnique_isBayesianEquilibriumOn_multiUser_box {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)]
    {sigmaSq : ℝ} {jointProb : (∀ k, T k) → ℝ} {hState gState : ∀ k, T k → ℝ}
    {pMax : K → ℝ}
    (hpMax : ∀ k, 0 ≤ pMax k) (hprob : ∀ s, 0 ≤ jointProb s)
    (hmarg : ∀ (k : K) (t : T k), ∃ s : ∀ j, T j, s k = t ∧ 0 < jointProb s)
    (hE : ∀ (P : ∀ k, T k → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) → ∀ k (s : ∀ j, T j),
      0 ≤ gState k (s k) /
        multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
    (hdeg : ∀ (P : ∀ k, T k → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) → ∀ k (s : ∀ j, T j),
      gState k (s k) /
        multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k <
      hState k (s k) /
        multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k) :
    ∃! P : ∀ k, T k → ℝ,
      IsBayesianEquilibriumOn (fun k ↦ boxStrategySet (pMax k))
        (multiUserAvgUtility sigmaSq jointProb hState gState) P := by
  classical
  let Pstar : ∀ k, T k → ℝ := fun k _ ↦ pMax k
  have hPstar_mem : ∀ k, Pstar k ∈ boxStrategySet (pMax k) :=
    fun k _ ↦ ⟨hpMax k, le_rfl⟩
  have hsec_eq : ∀ (P : ∀ k, T k → ℝ) (k : K) (Pk : T k → ℝ) (s : ∀ j, T j),
      multiUserInstantSecrecy sigmaSq
        (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j))
        (fun j ↦ Function.update P k Pk j (s j)) k =
      singleStateSecrecy
        (hState k (s k) /
          multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k)
        (gState k (s k) /
          multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
        (Pk (s k)) := by
    intro P k Pk s
    have hupd : (fun j ↦ Function.update P k Pk j (s j)) =
        Function.update (fun j ↦ P j (s j)) k (Pk (s k)) := by
      ext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    simp only [multiUserInstantSecrecy_def, multiUserInstantCapacity_def, singleStateSecrecy_def,
      hupd, multiUserInterference_update_self, Function.update_self, div_mul_eq_mul_div]
  have hdom : ∀ (P : ∀ k, T k → ℝ) (hP : ∀ k, P k ∈ boxStrategySet (pMax k)) (k : K)
      (Pk : T k → ℝ) (hPk : Pk ∈ boxStrategySet (pMax k)),
      multiUserAvgUtility sigmaSq jointProb hState gState k (Function.update P k Pk) ≤
        multiUserAvgUtility sigmaSq jointProb hState gState k (Function.update P k (Pstar k)) ∧
      (Pk ≠ Pstar k →
        multiUserAvgUtility sigmaSq jointProb hState gState k (Function.update P k Pk) <
          multiUserAvgUtility sigmaSq jointProb hState gState k
            (Function.update P k (Pstar k))) := by
    intro P hP k Pk hPk
    simp only [multiUserAvgUtility_def, hsec_eq]
    have hle_term : ∀ s : ∀ j, T j,
        jointProb s * singleStateSecrecy
          (hState k (s k) /
            multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k)
          (gState k (s k) /
            multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
          (Pk (s k)) ≤
        jointProb s * singleStateSecrecy
          (hState k (s k) /
            multiUserInterference sigmaSq (fun j ↦ hState j (s j)) (fun j ↦ P j (s j)) k)
          (gState k (s k) /
            multiUserInterference sigmaSq (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k)
          (Pstar k (s k)) := by
      intro s
      rw [singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k s) (hdeg P hP k s).le
          (hPk (s k)).1,
        singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k s) (hdeg P hP k s).le (hpMax k)]
      exact mul_le_mul_of_nonneg_left
        ((strictMonoOn_degradedStateSecrecy (hE P hP k s) (hdeg P hP k s)).monotoneOn
          (hPk (s k)).1 (hpMax k) (hPk (s k)).2)
        (hprob s)
    refine ⟨Finset.sum_le_sum fun s _ ↦ hle_term s, fun hne ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
    obtain ⟨s₀, hs₀_eq, hs₀_pos⟩ := hmarg k t₀
    have hlt_t₀ : Pk (s₀ k) < Pstar k (s₀ k) := by
      rw [hs₀_eq]
      exact lt_of_le_of_ne (hPk t₀).2 ht₀
    refine Finset.sum_lt_sum (fun s _ ↦ hle_term s) ⟨s₀, Finset.mem_univ s₀, ?_⟩
    rw [singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k s₀) (hdeg P hP k s₀).le
        (hPk (s₀ k)).1,
      singleStateSecrecy_eq_degradedStateSecrecy (hE P hP k s₀) (hdeg P hP k s₀).le (hpMax k)]
    exact mul_lt_mul_of_pos_left
      (strictMonoOn_degradedStateSecrecy (hE P hP k s₀) (hdeg P hP k s₀)
        (hPk (s₀ k)).1 (hpMax k) hlt_t₀)
      hs₀_pos
  refine ⟨Pstar, ?_, fun P (hP : IsBayesianEquilibriumOn _ _ P) ↦ ?_⟩
  · change IsBayesianEquilibriumOn (fun k ↦ boxStrategySet (pMax k))
      (multiUserAvgUtility sigmaSq jointProb hState gState) Pstar
    rw [isBayesianEquilibriumOn_iff]
    refine ⟨hPstar_mem, fun k Pk hPk ↦ ?_⟩
    simpa only [Function.update_eq_self] using (hdom Pstar hPstar_mem k Pk hPk).1
  · rw [isBayesianEquilibriumOn_iff] at hP
    ext k t
    by_contra hne
    have hne_fn : P k ≠ Pstar k := fun h ↦ hne (congrFun h t)
    have hlt := (hdom P hP.1 k (P k) (hP.1 k)).2 hne_fn
    rw [Function.update_eq_self] at hlt
    exact not_le_of_gt hlt (hP.2 k (Pstar k) (hPstar_mem k))

/-- Base-2 (`Log2`) uniqueness of pure-strategy Bayesian equilibrium for a strictly degraded
$K$-user product fading wiretap game on $\mathcal{T}_k = L \times L$ and
$\mathcal{P}_k = [0, P_k^{\max}]^{L \times L}$. -/
theorem existsUnique_isBayesianEquilibriumOn_multiUser_box_log2
    {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [Nonempty L]
    {sigmaSq : ℝ} {alpha beta h g : K → L → ℝ} {pMax : K → ℝ}
    (hpMax : ∀ k, 0 ≤ pMax k) (ha : ∀ k i, 0 < alpha k i) (hb : ∀ k j, 0 < beta k j)
    (hE : ∀ (P : K → L × L → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) →
      ∀ k (s : K → L × L),
        0 ≤ g k (s k).2 /
          multiUserInterference sigmaSq (fun j ↦ g j (s j).2) (fun j ↦ P j (s j)) k)
    (hdeg : ∀ (P : K → L × L → ℝ), (∀ k, P k ∈ boxStrategySet (pMax k)) →
      ∀ k (s : K → L × L),
        g k (s k).2 /
          multiUserInterference sigmaSq (fun j ↦ g j (s j).2) (fun j ↦ P j (s j)) k <
        h k (s k).1 /
          multiUserInterference sigmaSq (fun j ↦ h j (s j).1) (fun j ↦ P j (s j)) k) :
    ∃! P : K → L × L → ℝ,
      IsBayesianEquilibriumOn (fun k ↦ boxStrategySet (pMax k))
        (multiUserAvgUtilityLog2 sigmaSq (multiUserProductProb alpha beta)
          (fun k p ↦ h k p.1) (fun k p ↦ g k p.2)) P := by
  classical
  let l₀ : L := Classical.arbitrary L
  simp_rw [isBayesianEquilibriumOn_multiUserAvgUtilityLog2_iff]
  refine existsUnique_isBayesianEquilibriumOn_multiUser_box hpMax
    (multiUserProductProb_nonneg (fun k i ↦ (ha k i).le) (fun k j ↦ (hb k j).le))
    (fun k t ↦ ⟨Function.update (fun _ ↦ (l₀, l₀)) k t, by simp,
      multiUserProductProb_pos ha hb _⟩) hE hdeg

/-- Uniqueness of pure-strategy Bayesian equilibrium via Rosen's diagonal strict concavity
criterion: on any nonempty compact strategy sets $S_k$ where player weights $r_k > 0$, unilateral
payoff sections are concave on $S_k$ and differentiable at own actions, and
`weightedNegPseudogradient r uBar` is continuous and diagonally strictly concave on
`piLpStrategySet S`, there exists a **unique** pure-strategy Bayesian equilibrium. -/
theorem existsUnique_isBayesianEquilibriumOn_of_dsc {K : Type*} [Fintype K] [DecidableEq K]
    {E : K → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, FiniteDimensional ℝ (E k)]
    {S : ∀ k, Set (E k)} {r : K → ℝ} {uBar : K → (∀ k, E k) → ℝ}
    (hne : ∀ k, (S k).Nonempty) (hcomp : ∀ k, IsCompact (S k)) (hr : ∀ k, 0 < r k)
    (hconc : ∀ k, ∀ P ∈ Set.pi Set.univ S,
      ConcaveOn ℝ (S k) (fun Pk ↦ uBar k (Function.update P k Pk)))
    (hdiff : ∀ k, ∀ P ∈ Set.pi Set.univ S,
      DifferentiableAt ℝ (fun Pk ↦ uBar k (Function.update P k Pk)) (P k))
    (hcont : ContinuousOn (GameTheory.weightedNegPseudogradient r uBar)
      (GameTheory.piLpStrategySet S))
    (hdsc : GameTheory.IsDiagonallyStrictlyConcaveOn S r uBar) :
    ∃! P : ∀ k, E k, IsBayesianEquilibriumOn S uBar P := by
  simp_rw [isBayesianEquilibriumOn_iff_isNashEquilibriumOn]
  exact GameTheory.existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn
    hne hcomp hr hconc hdiff hcont hdsc

end EquilibriumExistenceAndUniqueness

end Papers.arxiv_2306_09209
