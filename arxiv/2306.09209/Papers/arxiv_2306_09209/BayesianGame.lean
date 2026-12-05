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

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2306_09209.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Game Formulation, Ergodic Secrecy Utilities, and Unilateral Concavity

This module formalizes the discrete incomplete-information Bayesian game setup, ergodic secrecy
utilities, unilateral concavity, and first partial derivatives from Section III and Section III-A
of Rashid, Haddad, and Shah (`arXiv:2306.09209v1`):

1. **Strategy spaces and Bayesian equilibrium**: nonnegative orthant (`nonnegStrategySet`),
   box-constrained action sets $\mathcal{P}_k = [0, P_k^{\max}]^T$ (`boxStrategySet`), and
   average-power-constrained strategy simplices
   $\{P_k \ge 0 : \sum_i \gamma_i P_{ki} \le \overline{P}_k\}$ (`avgPowerStrategySet`), together
   with their nonemptiness, convexity, closedness, and compactness, and `IsBayesianEquilibriumOn`
   (Definition 1, `\label{eq:10}`) bridged directly to `GameTheory.IsNashEquilibriumOn`.
2. **$K$-user and two-user ergodic secrecy utilities**: product channel-state distribution
   $\prod_{k=1}^K \alpha_{k, i_k} \beta_{k, j_k}$ (`multiUserProductProb`, `\label{eq:8}`),
   $K$-user and two-user average secrecy utilities $\overline{U}_k$ in nats and bits
   (`multiUserAvgUtility`, `multiUserAvgUtilityLog2`, `twoUserAvgUtility`, `twoUserAvgUtilityLog2`,
   `twoUserDegradedAvgUtility`), base-2 / natural-log equilibrium invariance, unconditional
   unilateral concavity (`concaveOn_twoUserAvgUtility`), strict concavity under degradedness
   (`strictConcaveOn_twoUserDegradedAvgUtility`), and first partial derivatives
   $\partial \overline{U}_k / \partial P_{ki} > 0$ (`avgUtilityPartialDeriv`,
   `hasDerivAt_twoUserDegradedAvgUtility_coord`, `avgUtilityPartialDeriv_pos`, `\label{eq:17}`).

## Main declarations

- `Papers.«arxiv-2306.09209».nonnegStrategySet`, `Papers.«arxiv-2306.09209».boxStrategySet`,
  `Papers.«arxiv-2306.09209».avgPowerStrategySet`,
  `Papers.«arxiv-2306.09209».IsBayesianEquilibriumOn`,
  `Papers.«arxiv-2306.09209».isBayesianEquilibriumOn_iff_isNashEquilibriumOn`.
- `Papers.«arxiv-2306.09209».multiUserProductProb`,
  `Papers.«arxiv-2306.09209».multiUserAvgUtility`,
  `Papers.«arxiv-2306.09209».multiUserAvgUtilityLog2`,
  `Papers.«arxiv-2306.09209».oppPlayer`, `Papers.«arxiv-2306.09209».twoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».twoUserAvgUtilityLog2`,
  `Papers.«arxiv-2306.09209».twoUserDegradedAvgUtility`,
  `Papers.«arxiv-2306.09209».concaveOn_twoUserAvgUtility`,
  `Papers.«arxiv-2306.09209».strictConcaveOn_twoUserDegradedAvgUtility`,
  `Papers.«arxiv-2306.09209».avgUtilityPartialDeriv`,
  `Papers.«arxiv-2306.09209».hasDerivAt_twoUserDegradedAvgUtility_coord`,
  `Papers.«arxiv-2306.09209».avgUtilityPartialDeriv_pos`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v1`):

- `\label{eq:5}` (lines 80–83) and `\label{eq:8}` (lines 94–110): `boxStrategySet`,
  `avgPowerStrategySet`, `multiUserProductProb`, `multiUserAvgUtility`, `multiUserAvgUtilityLog2`.
- `\label{eq:10}` (Definition 1, lines 111–117): `IsBayesianEquilibriumOn`,
  `isBayesianEquilibriumOn_iff_isNashEquilibriumOn`, `isBayesianEquilibriumOn_iff`.
- `\label{eq:12}` (lines 145–148): `twoUserAvgUtility`, `twoUserAvgUtilityLog2`,
  `twoUserDegradedAvgUtility`, `twoUserAvgUtility_eq_twoUserDegradedAvgUtility`,
  `concaveOn_twoUserAvgUtility`, `strictConcaveOn_twoUserDegradedAvgUtility`.
- `\label{eq:17}` (lines 182–185): `avgUtilityPartialDeriv`,
  `hasDerivAt_twoUserDegradedAvgUtility_coord`, `avgUtilityPartialDeriv_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09209

open GameTheory Set

/-! ### Section III: Strategy spaces and Definition 1 (Bayesian equilibrium) -/

section StrategySpacesAndEquilibrium

variable {T : Type*}

/-- Nonnegative orthant $\{P : T \to \mathbb{R} \mid \forall i, 0 \le P_i\}$ of state-contingent
power allocations. -/
def nonnegStrategySet : Set (T → ℝ) :=
  {P | ∀ i, 0 ≤ P i}

/-- Definitional equality for `nonnegStrategySet`. -/
theorem nonnegStrategySet_def :
    (nonnegStrategySet : Set (T → ℝ)) = {P | ∀ i, 0 ≤ P i} := rfl

@[simp, grind =]
theorem mem_nonnegStrategySet_iff {P : T → ℝ} :
    P ∈ (nonnegStrategySet : Set (T → ℝ)) ↔ ∀ i, 0 ≤ P i := Iff.rfl

/-- Convexity of `nonnegStrategySet`. -/
theorem convex_nonnegStrategySet : Convex ℝ (nonnegStrategySet : Set (T → ℝ)) := by
  have heq : (nonnegStrategySet : Set (T → ℝ)) = Set.pi Set.univ (fun _ : T ↦ Ici (0 : ℝ)) := by
    ext P
    simp only [mem_nonnegStrategySet_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_const]
  rw [heq]
  exact convex_pi fun _ _ ↦ convex_Ici 0

/-- Box-constrained action set $\mathcal{P}_k = [0, P_k^{\max}]^T$. -/
def boxStrategySet (pMax : ℝ) : Set (T → ℝ) :=
  {P | ∀ i, P i ∈ Icc 0 pMax}

/-- Definitional equality for `boxStrategySet`. -/
theorem boxStrategySet_def (pMax : ℝ) :
    (boxStrategySet pMax : Set (T → ℝ)) = {P | ∀ i, P i ∈ Icc 0 pMax} := rfl

@[simp, grind =]
theorem mem_boxStrategySet_iff {pMax : ℝ} {P : T → ℝ} :
    P ∈ (boxStrategySet pMax : Set (T → ℝ)) ↔ ∀ i, 0 ≤ P i ∧ P i ≤ pMax := Iff.rfl

/-- Every strategy in `boxStrategySet pMax` belongs to `nonnegStrategySet`. -/
theorem boxStrategySet_subset_nonnegStrategySet (pMax : ℝ) :
    (boxStrategySet pMax : Set (T → ℝ)) ⊆ nonnegStrategySet :=
  fun _ hP i ↦ (hP i).1

/-- `boxStrategySet pMax` equals the product set `Set.pi Set.univ (fun _ ↦ Icc 0 pMax)`. -/
theorem boxStrategySet_eq_pi (pMax : ℝ) :
    (boxStrategySet pMax : Set (T → ℝ)) = Set.pi Set.univ (fun _ : T ↦ Icc 0 pMax) := by
  ext P
  simp only [mem_boxStrategySet_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]

/-- `boxStrategySet pMax` is nonempty whenever $0 \le P^{\max}$. -/
theorem nonempty_boxStrategySet {pMax : ℝ} (hp : 0 ≤ pMax) :
    (boxStrategySet pMax : Set (T → ℝ)).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, hp⟩⟩

/-- `boxStrategySet pMax` is convex over $\mathbb{R}$. -/
theorem convex_boxStrategySet (pMax : ℝ) :
    Convex ℝ (boxStrategySet pMax : Set (T → ℝ)) := by
  rw [boxStrategySet_eq_pi]
  exact convex_pi fun _ _ ↦ convex_Icc 0 pMax

/-- `boxStrategySet pMax` is compact in the product topology on $T \to \mathbb{R}$. -/
theorem isCompact_boxStrategySet (pMax : ℝ) :
    IsCompact (boxStrategySet pMax : Set (T → ℝ)) := by
  rw [boxStrategySet_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Average-power-constrained strategy set
$\{P : T \to \mathbb{R} \mid (\forall i, 0 \le P_i) \land \sum_i \gamma_i P_i \le
\overline{P}\}$. -/
def avgPowerStrategySet [Fintype T] (gamma : T → ℝ) (pBar : ℝ) : Set (T → ℝ) :=
  {P | (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i ≤ pBar}

/-- Definitional equality for `avgPowerStrategySet`. -/
theorem avgPowerStrategySet_def [Fintype T] (gamma : T → ℝ) (pBar : ℝ) :
    avgPowerStrategySet gamma pBar =
      {P | (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i ≤ pBar} := rfl

@[simp, grind =]
theorem mem_avgPowerStrategySet_iff [Fintype T] {gamma : T → ℝ} {pBar : ℝ} {P : T → ℝ} :
    P ∈ avgPowerStrategySet gamma pBar ↔ (∀ i, 0 ≤ P i) ∧ ∑ i, gamma i * P i ≤ pBar := Iff.rfl

/-- Every strategy in `avgPowerStrategySet gamma pBar` is coordinatewise nonnegative. -/
theorem avgPowerStrategySet_subset_nonnegStrategySet [Fintype T] (gamma : T → ℝ) (pBar : ℝ) :
    avgPowerStrategySet gamma pBar ⊆ nonnegStrategySet :=
  fun _ hP ↦ hP.1

/-- `avgPowerStrategySet gamma pBar` is nonempty whenever $\overline{P} \ge 0$. -/
theorem nonempty_avgPowerStrategySet [Fintype T] (gamma : T → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar) :
    (avgPowerStrategySet gamma pBar).Nonempty :=
  ⟨0, fun _ ↦ le_rfl, by simpa using hp⟩

/-- `avgPowerStrategySet gamma pBar` is convex over $\mathbb{R}$. -/
theorem convex_avgPowerStrategySet [Fintype T] (gamma : T → ℝ) (pBar : ℝ) :
    Convex ℝ (avgPowerStrategySet gamma pBar) := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hP₁.1 i)) (mul_nonneg hb (hP₂.1 i)), ?_⟩
  have hsum : (∑ i, gamma i * (a * P₁ i + b * P₂ i)) =
      a * (∑ i, gamma i * P₁ i) + b * (∑ i, gamma i * P₂ i) := by
    simp_rw [mul_add, ← mul_assoc, mul_comm (gamma _) a, mul_comm (gamma _) b, mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  calc a * (∑ i, gamma i * P₁ i) + b * (∑ i, gamma i * P₂ i)
      ≤ a * pBar + b * pBar :=
        add_le_add (mul_le_mul_of_nonneg_left hP₁.2 ha) (mul_le_mul_of_nonneg_left hP₂.2 hb)
    _ = (a + b) * pBar := by ring
    _ = pBar := by rw [hab, one_mul]

private lemma continuousAt_finset_sum {α ι : Type*} [TopologicalSpace α]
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

/-- `avgPowerStrategySet gamma pBar` is closed in $T \to \mathbb{R}$. -/
theorem isClosed_avgPowerStrategySet [Fintype T] (gamma : T → ℝ) (pBar : ℝ) :
    IsClosed (avgPowerStrategySet gamma pBar) := by
  have heq : avgPowerStrategySet gamma pBar =
      (⋂ i : T, {P : T → ℝ | 0 ≤ P i}) ∩ {P : T → ℝ | ∑ i, gamma i * P i ≤ pBar} := by
    ext P; simp [avgPowerStrategySet_def]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_le ?_ continuous_const)
  exact continuous_iff_continuousAt.mpr fun P ↦
    continuousAt_finset_sum Finset.univ fun i _ ↦
      (continuous_const.mul (continuous_apply i)).continuousAt

/-- When every state probability $\gamma_i$ is strictly positive, `avgPowerStrategySet gamma pBar`
is compact in $T \to \mathbb{R}$. -/
theorem isCompact_avgPowerStrategySet [Fintype T] {gamma : T → ℝ}
    (hgamma : ∀ i, 0 < gamma i) (pBar : ℝ) :
    IsCompact (avgPowerStrategySet gamma pBar) := by
  refine (isCompact_univ_pi fun i : T ↦ isCompact_Icc (a := (0 : ℝ)) (b := pBar / gamma i))
    |>.of_isClosed_subset (isClosed_avgPowerStrategySet gamma pBar) ?_
  intro P hP i _
  refine ⟨hP.1 i, (le_div_iff₀ (hgamma i)).mpr ?_⟩
  have hsingle : gamma i * P i ≤ ∑ j, gamma j * P j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hgamma j).le (hP.1 j)) (Finset.mem_univ i)
  rw [mul_comm]
  exact hsingle.trans hP.2

/-- Pure-strategy Bayesian equilibrium of a discrete incomplete-information game with feasible
type-contingent strategy sets $S_k$ and average utilities $\overline{U}_k$, defined on the
canonical `GameTheory.IsNashEquilibriumOn` carrier. -/
def IsBayesianEquilibriumOn {K : Type*} [DecidableEq K] {X : K → Type*}
    (S : ∀ k, Set (X k)) (uBar : K → (∀ k, X k) → ℝ) (P : ∀ k, X k) : Prop :=
  GameTheory.IsNashEquilibriumOn S uBar P

/-- Definitional equality for `IsBayesianEquilibriumOn`. -/
theorem isBayesianEquilibriumOn_def {K : Type*} [DecidableEq K] {X : K → Type*}
    (S : ∀ k, Set (X k)) (uBar : K → (∀ k, X k) → ℝ) (P : ∀ k, X k) :
    IsBayesianEquilibriumOn S uBar P = GameTheory.IsNashEquilibriumOn S uBar P := rfl

/-- Exact logical equivalence between `IsBayesianEquilibriumOn` and
`GameTheory.IsNashEquilibriumOn`. -/
@[simp, grind =]
theorem isBayesianEquilibriumOn_iff_isNashEquilibriumOn {K : Type*} [DecidableEq K] {X : K → Type*}
    {S : ∀ k, Set (X k)} {uBar : K → (∀ k, X k) → ℝ} {P : ∀ k, X k} :
    IsBayesianEquilibriumOn S uBar P ↔ GameTheory.IsNashEquilibriumOn S uBar P := Iff.rfl

/-- Unilateral best-response characterization of `IsBayesianEquilibriumOn`. -/
theorem isBayesianEquilibriumOn_iff {K : Type*} [DecidableEq K] {X : K → Type*}
    {S : ∀ k, Set (X k)} {uBar : K → (∀ k, X k) → ℝ} {P : ∀ k, X k} :
    IsBayesianEquilibriumOn S uBar P ↔
      (∀ k, P k ∈ S k) ∧ ∀ k, ∀ Pk ∈ S k, uBar k (Function.update P k Pk) ≤ uBar k P :=
  GameTheory.isNashEquilibriumOn_iff

end StrategySpacesAndEquilibrium

/-! ### Average secrecy utilities, unilateral concavity, and first partial derivatives -/

section AverageUtilities

/-- Product joint channel-state distribution
$\prod_{k \in \mathcal{K}} \alpha_{k, i_k} \beta_{k, j_k}$ for independent $L$-state Bob and Eve
fading gains across $K$ users. -/
def multiUserProductProb {K L : Type*} [Fintype K]
    (alpha beta : K → L → ℝ) (s : K → L × L) : ℝ :=
  ∏ k : K, alpha k (s k).1 * beta k (s k).2

/-- Definitional equality for `multiUserProductProb`. -/
theorem multiUserProductProb_def {K L : Type*} [Fintype K]
    (alpha beta : K → L → ℝ) (s : K → L × L) :
    multiUserProductProb alpha beta s = ∏ k : K, alpha k (s k).1 * beta k (s k).2 := rfl

/-- Nonnegativity of `multiUserProductProb` from nonnegative marginal probabilities. -/
theorem multiUserProductProb_nonneg {K L : Type*} [Fintype K]
    {alpha beta : K → L → ℝ} (ha : ∀ k i, 0 ≤ alpha k i) (hb : ∀ k j, 0 ≤ beta k j)
    (s : K → L × L) :
    0 ≤ multiUserProductProb alpha beta s :=
  Finset.prod_nonneg fun k _ ↦ mul_nonneg (ha k (s k).1) (hb k (s k).2)

/-- Strict positivity of `multiUserProductProb` from positive marginal probabilities. -/
theorem multiUserProductProb_pos {K L : Type*} [Fintype K]
    {alpha beta : K → L → ℝ} (ha : ∀ k i, 0 < alpha k i) (hb : ∀ k j, 0 < beta k j)
    (s : K → L × L) :
    0 < multiUserProductProb alpha beta s :=
  Finset.prod_pos fun k _ ↦ mul_pos (ha k (s k).1) (hb k (s k).2)

variable {M : Type*} [Fintype M]

/-- Opponent player index $1 - k$ in a two-player game indexed by `Fin 2`. -/
def oppPlayer (k : Fin 2) : Fin 2 := 1 - k

/-- Definitional equality for `oppPlayer`. -/
theorem oppPlayer_def (k : Fin 2) : oppPlayer k = 1 - k := rfl

@[simp, grind =] theorem oppPlayer_zero : oppPlayer 0 = 1 := rfl
@[simp, grind =] theorem oppPlayer_one : oppPlayer 1 = 0 := rfl

@[simp, grind =]
theorem oppPlayer_oppPlayer (k : Fin 2) : oppPlayer (oppPlayer k) = k := by
  fin_cases k <;> rfl

/-- The opponent player index `oppPlayer k` is distinct from `k`. -/
theorem oppPlayer_ne_self (k : Fin 2) : oppPlayer k ≠ k := by
  fin_cases k <;> decide

/-- General $K$-user ergodic (average) secrecy utility
$\overline{U}_k(\mathbf{P}) = \mathbb{E}_{\mathbf{H}, \mathbf{G}}[(C_k^b - C_k^e)^+]$ over a finite
joint channel-state space $\prod_j T_j$. -/
noncomputable def multiUserAvgUtility {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] (sigmaSq : ℝ)
    (jointProb : (∀ k, T k) → ℝ) (hState gState : ∀ k, T k → ℝ)
    (k : K) (P : ∀ j, T j → ℝ) : ℝ :=
  ∑ s : ∀ j, T j,
    jointProb s *
      multiUserInstantSecrecy sigmaSq
        (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k

/-- Definitional equality for `multiUserAvgUtility`. -/
theorem multiUserAvgUtility_def {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] (sigmaSq : ℝ)
    (jointProb : (∀ k, T k) → ℝ) (hState gState : ∀ k, T k → ℝ)
    (k : K) (P : ∀ j, T j → ℝ) :
    multiUserAvgUtility sigmaSq jointProb hState gState k P =
      ∑ s : ∀ j, T j,
        jointProb s *
          multiUserInstantSecrecy sigmaSq
            (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k := rfl

/-- Base-2 $K$-user ergodic (average) secrecy utility
$\overline{U}_k(\mathbf{P}) = \mathbb{E}_{\mathbf{H}, \mathbf{G}}[(C_k^b - C_k^e)^+]$ in
bits/s/Hz. -/
noncomputable def multiUserAvgUtilityLog2 {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] (sigmaSq : ℝ)
    (jointProb : (∀ k, T k) → ℝ) (hState gState : ∀ k, T k → ℝ)
    (k : K) (P : ∀ j, T j → ℝ) : ℝ :=
  ∑ s : ∀ j, T j,
    jointProb s *
      multiUserInstantSecrecyLog2 sigmaSq
        (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k

/-- Definitional equality for `multiUserAvgUtilityLog2`. -/
theorem multiUserAvgUtilityLog2_def {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] (sigmaSq : ℝ)
    (jointProb : (∀ k, T k) → ℝ) (hState gState : ∀ k, T k → ℝ)
    (k : K) (P : ∀ j, T j → ℝ) :
    multiUserAvgUtilityLog2 sigmaSq jointProb hState gState k P =
      ∑ s : ∀ j, T j,
        jointProb s *
          multiUserInstantSecrecyLog2 sigmaSq
            (fun j ↦ hState j (s j)) (fun j ↦ gState j (s j)) (fun j ↦ P j (s j)) k := rfl

/-- Base-2 $K$-user average secrecy utility equals the natural-log utility divided by $\ln 2$. -/
theorem multiUserAvgUtilityLog2_eq_div_log_two {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] (sigmaSq : ℝ)
    (jointProb : (∀ k, T k) → ℝ) (hState gState : ∀ k, T k → ℝ)
    (k : K) (P : ∀ j, T j → ℝ) :
    multiUserAvgUtilityLog2 sigmaSq jointProb hState gState k P =
      multiUserAvgUtility sigmaSq jointProb hState gState k P / Real.log 2 := by
  simp only [multiUserAvgUtilityLog2_def, multiUserAvgUtility_def,
    multiUserInstantSecrecyLog2_eq_div_log_two, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- Bayesian equilibria are identical whether ergodic secrecy rates are measured in bits/s/Hz
(`multiUserAvgUtilityLog2`) or nats/s/Hz (`multiUserAvgUtility`). -/
theorem isBayesianEquilibriumOn_multiUserAvgUtilityLog2_iff {K : Type*} [Fintype K] [DecidableEq K]
    {T : K → Type*} [∀ k, Fintype (T k)] {sigmaSq : ℝ}
    {jointProb : (∀ k, T k) → ℝ} {hState gState : ∀ k, T k → ℝ}
    {S : ∀ k, Set (T k → ℝ)} {P : ∀ k, T k → ℝ} :
    IsBayesianEquilibriumOn S (multiUserAvgUtilityLog2 sigmaSq jointProb hState gState) P ↔
      IsBayesianEquilibriumOn S (multiUserAvgUtility sigmaSq jointProb hState gState) P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [isBayesianEquilibriumOn_iff, multiUserAvgUtilityLog2_eq_div_log_two,
    div_le_div_iff_of_pos_right hlog2]

/-- Two-user $M$-state average secrecy utility $\overline{U}_k(\mathbf{P})$ with positive-part
truncation. -/
noncomputable def twoUserAvgUtility (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ j : M, ∑ i : M,
    gamma j * gamma i *
      singleStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i)

/-- Definitional equality for `twoUserAvgUtility`. -/
theorem twoUserAvgUtility_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) :
    twoUserAvgUtility sigmaSq gamma hGain gGain k P =
      ∑ j : M, ∑ i : M,
        gamma j * gamma i *
          singleStateSecrecy
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (P k i) := rfl

/-- Base-2 two-user $M$-state average secrecy utility in bits/s/Hz. -/
noncomputable def twoUserAvgUtilityLog2 (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) : ℝ :=
  twoUserAvgUtility sigmaSq gamma hGain gGain k P / Real.log 2

/-- Definitional equality for `twoUserAvgUtilityLog2`. -/
theorem twoUserAvgUtilityLog2_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) :
    twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain k P =
      twoUserAvgUtility sigmaSq gamma hGain gGain k P / Real.log 2 := rfl

/-- Base-2 and natural-log two-user average secrecy utilities have identical Bayesian equilibria. -/
theorem isBayesianEquilibriumOn_twoUserAvgUtilityLog2_iff {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Fin 2 → Set (M → ℝ)} {P : Fin 2 → M → ℝ} :
    IsBayesianEquilibriumOn S (twoUserAvgUtilityLog2 sigmaSq gamma hGain gGain) P ↔
      IsBayesianEquilibriumOn S (twoUserAvgUtility sigmaSq gamma hGain gGain) P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [isBayesianEquilibriumOn_iff, twoUserAvgUtilityLog2_def,
    div_le_div_iff_of_pos_right hlog2]

/-- Two-user $M$-state degraded-channel average secrecy utility $\overline{U}_k(\mathbf{P})$
without positive-part truncation. -/
noncomputable def twoUserDegradedAvgUtility (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) : ℝ :=
  ∑ j : M, ∑ i : M,
    gamma j * gamma i *
      degradedStateSecrecy
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i)

/-- Definitional equality for `twoUserDegradedAvgUtility`. -/
theorem twoUserDegradedAvgUtility_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (k : Fin 2) (P : Fin 2 → M → ℝ) :
    twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P =
      ∑ j : M, ∑ i : M,
        gamma j * gamma i *
          degradedStateSecrecy
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (P k i) := rfl

/-- Under the degraded channel condition $\zeta_{lj}^b \ge \zeta_{lj}^e \ge 0$ and nonnegative
transmit powers $P_{ki} \ge 0$, `twoUserAvgUtility` coincides with `twoUserDegradedAvgUtility`. -/
theorem twoUserAvgUtility_eq_twoUserDegradedAvgUtility
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {k : Fin 2} {P : Fin 2 → M → ℝ}
    (hE : ∀ i j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) ≤
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hP : ∀ i, 0 ≤ P k i) :
    twoUserAvgUtility sigmaSq gamma hGain gGain k P =
      twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k P := by
  rw [twoUserAvgUtility_def, twoUserDegradedAvgUtility_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleStateSecrecy_eq_degradedStateSecrecy (hE i j) (hdeg i j) (hP i)]

private lemma concaveOn_comp_eval {T : Type*} {S : Set (T → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ P ∈ S, ∀ i, 0 ≤ P i) (i : T) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f) :
    ConcaveOn ℝ S (fun P : T → ℝ ↦ f (P i)) :=
  ⟨hS, fun P₁ hP₁ P₂ hP₂ _ _ ha hb hab ↦
    hf.2 (hS_nonneg P₁ hP₁ i) (hS_nonneg P₂ hP₂ i) ha hb hab⟩

private lemma concaveOn_finset_sum {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab

/-- For all nonnegative state probabilities $\gamma_i \ge 0$, channel gains $H_{ki}, G_{ki} \ge 0$,
and noise variance $\sigma^2 > 0$, player $k$'s unilateral section of `twoUserAvgUtility` is
concave on any convex subset $S_k \subseteq \mathbb{R}_{\ge 0}^M$. -/
theorem concaveOn_twoUserAvgUtility {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Set (M → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ Pk ∈ S, ∀ i, 0 ≤ Pk i) (hsigma : 0 < sigmaSq)
    (hgamma : ∀ i, 0 ≤ gamma i) (hH : ∀ k i, 0 ≤ hGain k i) (hG : ∀ k i, 0 ≤ gGain k i)
    (k : Fin 2) (P : Fin 2 → M → ℝ) (hPopp : ∀ j, 0 ≤ P (oppPlayer k) j) :
    ConcaveOn ℝ S
      (fun Pk ↦ twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk)) := by
  have heq : (fun Pk : M → ℝ ↦
      twoUserAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk)) =
      fun Pk : M → ℝ ↦ ∑ j : M, ∑ i : M,
        (gamma j * gamma i) •
          singleStateSecrecy
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (Pk i) := by
    ext Pk
    simp only [twoUserAvgUtility_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k), smul_eq_mul]
  rw [heq]
  refine concaveOn_finset_sum hS Finset.univ fun j _ ↦
    concaveOn_finset_sum hS Finset.univ fun i _ ↦ ?_
  have hB : 0 ≤ effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j) :=
    effectiveGain_nonneg (hH k i) hsigma (hH (oppPlayer k) j) (hPopp j)
  have hE : 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) :=
    effectiveGain_nonneg (hG k i) hsigma (hG (oppPlayer k) j) (hPopp j)
  exact (concaveOn_comp_eval hS hS_nonneg i (concaveOn_singleStateSecrecy hB hE)).smul
    (mul_nonneg (hgamma j) (hgamma i))

/-- Under the strict degraded channel condition $\zeta_{lj}^b > \zeta_{lj}^e \ge 0$ with positive
state probabilities $\gamma_i > 0$, player $k$'s unilateral section of `twoUserDegradedAvgUtility`
is strictly concave on any convex subset $S_k \subseteq \mathbb{R}_{\ge 0}^M$. -/
theorem strictConcaveOn_twoUserDegradedAvgUtility {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {S : Set (M → ℝ)} (hS : Convex ℝ S)
    (hS_nonneg : ∀ Pk ∈ S, ∀ i, 0 ≤ Pk i) (hgamma : ∀ i, 0 < gamma i) [Nonempty M]
    (k : Fin 2) (P : Fin 2 → M → ℝ)
    (hE : ∀ i j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ i j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    StrictConcaveOn ℝ S
      (fun Pk ↦
        twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k (Function.update P k Pk)) := by
  classical
  refine ⟨hS, fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  let j₀ : M := Classical.arbitrary M
  simp only [twoUserDegradedAvgUtility_def, Function.update_self,
    Function.update_of_ne (oppPlayer_ne_self k), smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩⟩
  · have hc := (concaveOn_degradedStateSecrecy (hE i j) (hdeg i j).le).2
      (hS_nonneg P₁ hP₁ i) (hS_nonneg P₂ hP₂ i) ha.le hb.le hab
    dsimp only [smul_eq_mul] at hc
    have hw : 0 ≤ gamma j * gamma i := mul_nonneg (hgamma j).le (hgamma i).le
    calc a * (gamma j * gamma i * degradedStateSecrecy _ _ (P₁ i)) +
          b * (gamma j * gamma i * degradedStateSecrecy _ _ (P₂ i))
        = (gamma j * gamma i) * (a * degradedStateSecrecy _ _ (P₁ i) +
            b * degradedStateSecrecy _ _ (P₂ i)) := by ring
      _ ≤ (gamma j * gamma i) * degradedStateSecrecy _ _ (a * P₁ i + b * P₂ i) :=
          mul_le_mul_of_nonneg_left hc hw
  · have hc := (concaveOn_degradedStateSecrecy (hE i j₀) (hdeg i j₀).le).2
      (hS_nonneg P₁ hP₁ i) (hS_nonneg P₂ hP₂ i) ha.le hb.le hab
    dsimp only [smul_eq_mul] at hc
    have hw : 0 ≤ gamma j₀ * gamma i := mul_nonneg (hgamma j₀).le (hgamma i).le
    calc a * (gamma j₀ * gamma i * degradedStateSecrecy _ _ (P₁ i)) +
          b * (gamma j₀ * gamma i * degradedStateSecrecy _ _ (P₂ i))
        = (gamma j₀ * gamma i) * (a * degradedStateSecrecy _ _ (P₁ i) +
            b * degradedStateSecrecy _ _ (P₂ i)) := by ring
      _ ≤ (gamma j₀ * gamma i) * degradedStateSecrecy _ _ (a * P₁ i + b * P₂ i) :=
          mul_le_mul_of_nonneg_left hc hw
  · have hsc := (strictConcaveOn_degradedStateSecrecy (hE i₀ j₀) (hdeg i₀ j₀)).2
      (hS_nonneg P₁ hP₁ i₀) (hS_nonneg P₂ hP₂ i₀) hi₀ ha hb hab
    dsimp only [smul_eq_mul] at hsc
    have hw : 0 < gamma j₀ * gamma i₀ := mul_pos (hgamma j₀) (hgamma i₀)
    calc a * (gamma j₀ * gamma i₀ * degradedStateSecrecy _ _ (P₁ i₀)) +
          b * (gamma j₀ * gamma i₀ * degradedStateSecrecy _ _ (P₂ i₀))
        = (gamma j₀ * gamma i₀) * (a * degradedStateSecrecy _ _ (P₁ i₀) +
            b * degradedStateSecrecy _ _ (P₂ i₀)) := by ring
      _ < (gamma j₀ * gamma i₀) * degradedStateSecrecy _ _ (a * P₁ i₀ + b * P₂ i₀) :=
          mul_lt_mul_of_pos_left hsc hw

/-- First partial derivative $\frac{\partial \overline{U}_k(\mathbf{P})}{\partial P_{ki}}$ of the
degraded two-user average utility with respect to player $k$'s power in state $i$. -/
noncomputable def avgUtilityPartialDeriv (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i : M) : ℝ :=
  ∑ j : M,
    gamma j * gamma i *
      degradedStateSecrecyDeriv
        (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
        (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
        (P k i)

/-- Definitional equality for `avgUtilityPartialDeriv`. -/
theorem avgUtilityPartialDeriv_def (sigmaSq : ℝ) (gamma : M → ℝ)
    (hGain gGain : Fin 2 → M → ℝ) (P : Fin 2 → M → ℝ) (k : Fin 2) (i : M) :
    avgUtilityPartialDeriv sigmaSq gamma hGain gGain P k i =
      ∑ j : M,
        gamma j * gamma i *
          degradedStateSecrecyDeriv
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (P k i) := rfl

/-- Coordinatewise derivative of `twoUserDegradedAvgUtility` with respect to player $k$'s power
$P_{ki}$ equals `avgUtilityPartialDeriv`. -/
theorem hasDerivAt_twoUserDegradedAvgUtility_coord [DecidableEq M]
    {sigmaSq : ℝ} {gamma : M → ℝ} {hGain gGain : Fin 2 → M → ℝ}
    {P : Fin 2 → M → ℝ} {k : Fin 2} {i : M}
    (hB : ∀ j,
      1 + effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j) *
        P k i ≠ 0)
    (hE : ∀ j,
      1 + effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) *
        P k i ≠ 0) :
    HasDerivAt
      (fun p ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
        (Function.update P k (Function.update (P k) i p)))
      (avgUtilityPartialDeriv sigmaSq gamma hGain gGain P k i) (P k i) := by
  have hfun : (fun p ↦ twoUserDegradedAvgUtility sigmaSq gamma hGain gGain k
      (Function.update P k (Function.update (P k) i p))) =
      fun p ↦ ∑ j : M, ∑ i' : M,
        gamma j * gamma i' *
          degradedStateSecrecy
            (effectiveGain (hGain k i') sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i') sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (Function.update (P k) i p i') := by
    ext p
    simp only [twoUserDegradedAvgUtility_def, Function.update_self,
      Function.update_of_ne (oppPlayer_ne_self k)]
  rw [hfun, avgUtilityPartialDeriv_def]
  have hinner : ∀ j i' : M, HasDerivAt
      (fun p ↦ gamma j * gamma i' *
        degradedStateSecrecy
          (effectiveGain (hGain k i') sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
          (effectiveGain (gGain k i') sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
          (Function.update (P k) i p i'))
      (if i' = i then
        gamma j * gamma i *
          degradedStateSecrecyDeriv
            (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (P k i)
      else 0) (P k i) := by
    intro j i'
    by_cases hi : i' = i
    · subst hi
      simp only [Function.update_self, ↓reduceIte]
      exact (hasDerivAt_degradedStateSecrecy (hB j) (hE j)).const_mul (gamma j * gamma i')
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
      exact hasDerivAt_const (P k i) _
  have houter (j : M) : HasDerivAt
      (fun p ↦ ∑ i' : M,
        gamma j * gamma i' *
          degradedStateSecrecy
            (effectiveGain (hGain k i') sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
            (effectiveGain (gGain k i') sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
            (Function.update (P k) i p i'))
      (gamma j * gamma i *
        degradedStateSecrecyDeriv
          (effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j))
          (effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
          (P k i))
      (P k i) := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦ hinner j i'
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hsum
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ houter j

/-- Under the strict degraded channel condition $\zeta_{lj}^b > \zeta_{lj}^e \ge 0$ with positive
state probabilities $\gamma_i > 0$ and $P_{ki} \ge 0$, the first partial derivative
$\frac{\partial \overline{U}_k}{\partial P_{ki}}$ is strictly positive. -/
theorem avgUtilityPartialDeriv_pos [Nonempty M] {sigmaSq : ℝ} {gamma : M → ℝ}
    {hGain gGain : Fin 2 → M → ℝ} {P : Fin 2 → M → ℝ} {k : Fin 2} {i : M}
    (hgamma : ∀ j, 0 < gamma j) (hPi : 0 ≤ P k i)
    (hE : ∀ j, 0 ≤ effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j))
    (hdeg : ∀ j,
      effectiveGain (gGain k i) sigmaSq (gGain (oppPlayer k) j) (P (oppPlayer k) j) <
        effectiveGain (hGain k i) sigmaSq (hGain (oppPlayer k) j) (P (oppPlayer k) j)) :
    0 < avgUtilityPartialDeriv sigmaSq gamma hGain gGain P k i := by
  rw [avgUtilityPartialDeriv_def]
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  exact mul_pos (mul_pos (hgamma j) (hgamma i))
    (degradedStateSecrecyDeriv_pos (hE j) (hdeg j) hPi)

end AverageUtilities

end Papers.arxiv_2306_09209
