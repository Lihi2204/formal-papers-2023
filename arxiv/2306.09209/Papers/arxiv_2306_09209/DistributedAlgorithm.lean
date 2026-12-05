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

public import Papers.arxiv_2306_09209.EquilibriumKKT
public import Papers.arxiv_2306_09209.ProductChannel
public import Papers.arxiv_2306_09209.SimplexUniqueness

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distributed Iterative Power-Allocation Algorithm and Exact-Potential Convergence

Formalizes aggregate interference statistics, the best-response map, Jacobi and Gauss–Seidel
dynamics of Algorithm 1 (`\label{alg:loop}`), the Eve interference subscript discrepancy, and
unconditional exact-potential convergence from Sections IV–V of Rashid, Haddad, and Shah
(`arXiv:2306.09209v1`, `main.tex` lines 275, 277–304, 374–375).

- Interference & Erratum 3 (line 275 & `\label{alg:loop}` line 292 print $g_n$ vs $g_m$ in
  `\label{eq:22}`): `aggInterfBob`, `aggInterfEve`, `productTwoUserAvgUtility_eq_aggInterf`,
  `partialDerivFromAggInterf`, `partialDerivFromAggInterf_eq_productAvgUtilityPartialDeriv`,
  `literalAlgLoopEveInterference`, `not_eq_literalAlgLoopEveInterference`,
  `secV_algLoop_eveInterference_ne`.
- Best-response & dynamics: `bestResponseMap`, `bestResponseMap_mem`,
  `bestResponseMap_isBestResponseOn`, `eq_bestResponseMap_of_isBestResponseOn`,
  `isBestResponseKKT_of_bestResponseMap`, `distIterStep`, `distIterSeq`, `distIterStepGS`,
  `distIterSeqGS`, `isFixedPt_distIterStep_iff_isBayesianEquilibriumOn`,
  `isFixedPt_distIterStepGS_iff_isBayesianEquilibriumOn`.
- Continuity, exact potential & convergence: `continuousOn_bestResponseMap`,
  `isBayesianEquilibriumOn_of_tendsto_distIterSeq`,
  `isBayesianEquilibriumOn_of_tendsto_distIterSeqGS`, `productSecrecyPotential`,
  `productTwoUserAvgUtility_sub_eq_potential_sub`, `productSecrecyPotential_le_distIterStepGS`,
  `productSecrecyPotential_distIterStepGS_eq_iff`, `monotone_productSecrecyPotential_distIterSeqGS`,
  `exists_subseq_tendsto_distIterSeqGS_isBayesianEquilibriumOn`,
  `tendsto_distIterSeqGS_of_existsUnique`, `exists_subseq_tendsto_distIterSeqGS_secV`,
  `secV_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2306_09209

open Filter GameTheory Set Topology

section Interference
variable {L : Type*}
/-- Aggregate interference-plus-noise at Bob $\psi_{nm}^{b,k} = \sigma^2 + h_n P_{nm}^l$. -/
def aggInterfBob (sigmaSq : ℝ) (h : L → ℝ) (P : Fin 2 → L × L → ℝ) (k : Fin 2) (n m : L) : ℝ :=
  twoUserInterference sigmaSq (h n) (P (oppPlayer k) (n, m))
/-- Evaluation of `aggInterfBob`. -/
@[simp, grind =] theorem aggInterfBob_apply (sigmaSq : ℝ) (h : L → ℝ) (P : Fin 2 → L × L → ℝ)
    (k : Fin 2) (n m : L) :
    aggInterfBob sigmaSq h P k n m = sigmaSq + h n * P (oppPlayer k) (n, m) := by rfl
/-- Aggregate interference-plus-noise at Eve $\psi_{nm}^{e,k} = \sigma^2 + g_m P_{nm}^l$. -/
def aggInterfEve (sigmaSq : ℝ) (g : L → ℝ) (P : Fin 2 → L × L → ℝ) (k : Fin 2) (n m : L) : ℝ :=
  twoUserInterference sigmaSq (g m) (P (oppPlayer k) (n, m))
/-- Evaluation of `aggInterfEve`. -/
@[simp, grind =] theorem aggInterfEve_apply (sigmaSq : ℝ) (g : L → ℝ) (P : Fin 2 → L × L → ℝ)
    (k : Fin 2) (n m : L) :
    aggInterfEve sigmaSq g P k n m = sigmaSq + g m * P (oppPlayer k) (n, m) := by rfl
/-- Literal printed Eve interference $\sigma^2 + g_n P_{nm}^l$ in `\label{alg:loop}` (line 292). -/
def literalAlgLoopEveInterference (sigmaSq : ℝ) (g : L → ℝ) (P : Fin 2 → L × L → ℝ)
    (k : Fin 2) (n m : L) : ℝ := twoUserInterference sigmaSq (g n) (P (oppPlayer k) (n, m))
/-- Evaluation of `literalAlgLoopEveInterference`. -/
@[simp, grind =] theorem literalAlgLoopEveInterference_apply (sigmaSq : ℝ) (g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) (n m : L) :
    literalAlgLoopEveInterference sigmaSq g P k n m =
      sigmaSq + g n * P (oppPlayer k) (n, m) := by rfl
/-- **Erratum 3 (`\label{alg:loop}`)**: whenever $g_n \ne g_m$ and $P_{nm}^l \ne 0$, the literal
printed expression $\sigma^2 + g_n P_{nm}^l$ differs from `aggInterfEve`. -/
theorem not_eq_literalAlgLoopEveInterference {sigmaSq : ℝ} {g : L → ℝ} {P : Fin 2 → L × L → ℝ}
    {k : Fin 2} {n m : L} (hgne : g n ≠ g m) (hPne : P (oppPlayer k) (n, m) ≠ 0) :
    literalAlgLoopEveInterference sigmaSq g P k n m ≠ aggInterfEve sigmaSq g P k n m := by
  rw [literalAlgLoopEveInterference_apply, aggInterfEve_apply]
  exact fun heq ↦ hgne (mul_right_cancel₀ hPne (add_left_cancel heq))
variable [Fintype L]
/-- Expressing `productTwoUserAvgUtility` via `aggInterfBob` and `aggInterfEve` (line 275). -/
theorem productTwoUserAvgUtility_eq_aggInterf (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (k : Fin 2)
    (P : Fin 2 → L × L → ℝ) : productTwoUserAvgUtility sigmaSq alpha beta h g k P =
      ∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, beta m * alpha n * beta j * alpha i *
        degradedStateSecrecy (h i / aggInterfBob sigmaSq h P k n m)
          (g j / aggInterfEve sigmaSq g P k n m) (P k (i, j)) := by
  rw [productTwoUserAvgUtility_def]
  simp only [aggInterfBob_apply, aggInterfEve_apply, effectiveGain_def]
/-- Decentralized first partial derivative evaluated from own strategy `Pk` and observed Bob/Eve
aggregate interference tables `psiB`, `psiE` (`\label{eq:24}`, `\label{alg:loop}`). -/
noncomputable def partialDerivFromAggInterf (alpha beta h g : L → ℝ) (psiB psiE : L → L → ℝ)
    (Pk : L × L → ℝ) (p : L × L) : ℝ :=
  ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
    (h p.1 / (psiB n m + h p.1 * Pk p) - g p.2 / (psiE n m + g p.2 * Pk p))
/-- Evaluation of `partialDerivFromAggInterf`. -/
@[simp, grind =] theorem partialDerivFromAggInterf_apply (alpha beta h g : L → ℝ)
    (psiB psiE : L → L → ℝ) (Pk : L × L → ℝ) (p : L × L) :
    partialDerivFromAggInterf alpha beta h g psiB psiE Pk p =
      ∑ m : L, ∑ n : L, beta m * alpha n * beta p.2 * alpha p.1 *
        (h p.1 / (psiB n m + h p.1 * Pk p) - g p.2 / (psiE n m + g p.2 * Pk p)) := by rfl
/-- Substituting `aggInterfBob` and `aggInterfEve` into `partialDerivFromAggInterf` recovers
`productAvgUtilityPartialDeriv` without direct knowledge of $P^l$. -/
theorem partialDerivFromAggInterf_eq_productAvgUtilityPartialDeriv (sigmaSq : ℝ)
    (alpha beta h g : L → ℝ) (P : Fin 2 → L × L → ℝ) (k : Fin 2) (p : L × L) :
    partialDerivFromAggInterf alpha beta h g
        (aggInterfBob sigmaSq h P k) (aggInterfEve sigmaSq g P k) (P k) p =
      productAvgUtilityPartialDeriv sigmaSq alpha beta h g P k p := by
  simp only [partialDerivFromAggInterf_apply, productAvgUtilityPartialDeriv_def,
    aggInterfBob_apply, aggInterfEve_apply]
end Interference

section BestResponseAndPotentialDefs
variable {L : Type*} [Fintype L]
private lemma productTwoUserAvgUtility_update_eq (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) (Q : L × L → ℝ) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Q) =
      productTwoUserAvgUtility sigmaSq alpha beta h g k
        (Function.update (fun _ ↦ P (oppPlayer k)) k Q) := by
  simp only [productTwoUserAvgUtility_def, Function.update_self,
    Function.update_of_ne (oppPlayer_ne_self k)]
/-- Constrained single-player best-response map (`\label{alg:loop}`, lines 296–298). -/
noncomputable def bestResponseMap (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (k : Fin 2) (P_opp : L × L → ℝ) : L × L → ℝ := by
  classical
  exact if hEx : ∃ Q, IsBestResponseOn
      (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k (fun _ ↦ P_opp) Q
    then hEx.choose else 0
/-- `bestResponseMap` always lies in `avgPowerStrategySet` when `0 ≤ pBar`. -/
theorem bestResponseMap_mem (sigmaSq : ℝ) (alpha beta h g : L → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar)
    (k : Fin 2) (P_opp : L × L → ℝ) : bestResponseMap sigmaSq alpha beta h g pBar k P_opp ∈
      avgPowerStrategySet (productJointProb alpha beta) pBar := by
  classical
  by_cases hEx : ∃ Q, IsBestResponseOn
      (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k (fun _ ↦ P_opp) Q
  · simp only [bestResponseMap, hEx, ↓reduceDIte]; exact hEx.choose_spec.1
  · simp only [bestResponseMap, hEx, ↓reduceDIte]; exact ⟨fun _ ↦ le_rfl, by simpa using hp⟩
/-- Synchronous (Jacobi) best-response step of Algorithm 1 (`\label{alg:loop}`). -/
noncomputable def distIterStep (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) : Fin 2 → L × L → ℝ :=
  fun k ↦ bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k))
/-- Synchronous iterate sequence of Algorithm 1 initialized at $P^{(0)} = 0$. -/
noncomputable def distIterSeq (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ) (t : ℕ) :
    Fin 2 → L × L → ℝ := (distIterStep sigmaSq alpha beta h g pBar)^[t] 0
/-- Sequential (Gauss–Seidel) best-response step of Algorithm 1 (`\label{alg:loop}`, lines
288–299), updating player `0` against `P 1` and then player `1` against player `0`'s update. -/
noncomputable def distIterStepGS (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) : Fin 2 → L × L → ℝ :=
  let P₀ := bestResponseMap sigmaSq alpha beta h g pBar 0 (P 1)
  ![P₀, bestResponseMap sigmaSq alpha beta h g pBar 1 P₀]
/-- Sequential (Gauss–Seidel) iterate sequence of Algorithm 1 (`\label{alg:loop}`, lines 284–300)
from initial power profile `P₀` (with `P₀ = 0` on line 284). -/
noncomputable def distIterSeqGS (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P₀ : Fin 2 → L × L → ℝ) : ℕ → Fin 2 → L × L → ℝ
  | 0 => P₀
  | t + 1 => distIterStepGS sigmaSq alpha beta h g pBar
      (distIterSeqGS sigmaSq alpha beta h g pBar P₀ t)
section IterSimp
variable (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
/-- Player component of `distIterStep`. -/
@[simp, grind =] theorem distIterStep_apply (P : Fin 2 → L × L → ℝ) (k : Fin 2) :
    distIterStep sigmaSq alpha beta h g pBar P k =
      bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)) := by rfl
/-- Initial iterate of `distIterSeq`. -/
@[simp, grind =] theorem distIterSeq_zero : distIterSeq sigmaSq alpha beta h g pBar 0 = 0 := by rfl
/-- Successor step of `distIterSeq`. -/
@[simp, grind =] theorem distIterSeq_succ (t : ℕ) :
    distIterSeq sigmaSq alpha beta h g pBar (t + 1) =
      distIterStep sigmaSq alpha beta h g pBar (distIterSeq sigmaSq alpha beta h g pBar t) := by
  simp only [distIterSeq, Function.iterate_succ_apply']
/-- Player `0` component of `distIterStepGS`. -/
@[simp, grind =] theorem distIterStepGS_zero (P : Fin 2 → L × L → ℝ) :
    distIterStepGS sigmaSq alpha beta h g pBar P 0 =
      bestResponseMap sigmaSq alpha beta h g pBar 0 (P 1) := by rfl
/-- Player `1` component of `distIterStepGS`. -/
@[simp, grind =] theorem distIterStepGS_one (P : Fin 2 → L × L → ℝ) :
    distIterStepGS sigmaSq alpha beta h g pBar P 1 =
      bestResponseMap sigmaSq alpha beta h g pBar 1
        (bestResponseMap sigmaSq alpha beta h g pBar 0 (P 1)) := by rfl
/-- Initial iterate of `distIterSeqGS`. -/
@[simp, grind =] theorem distIterSeqGS_zero (P₀ : Fin 2 → L × L → ℝ) :
    distIterSeqGS sigmaSq alpha beta h g pBar P₀ 0 = P₀ := by rfl
/-- Successor step of `distIterSeqGS`. -/
@[simp, grind =] theorem distIterSeqGS_succ (P₀ : Fin 2 → L × L → ℝ) (t : ℕ) :
    distIterSeqGS sigmaSq alpha beta h g pBar P₀ (t + 1) =
      distIterStepGS sigmaSq alpha beta h g pBar
        (distIterSeqGS sigmaSq alpha beta h g pBar P₀ t) := by rfl
private lemma isFixedPt_distIterStepGS_iff_distIterStep (P : Fin 2 → L × L → ℝ) :
    Function.IsFixedPt (distIterStepGS sigmaSq alpha beta h g pBar) P ↔
      Function.IsFixedPt (distIterStep sigmaSq alpha beta h g pBar) P := by
  rw [Function.IsFixedPt, Function.IsFixedPt, funext_iff, funext_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [distIterStepGS_zero, distIterStepGS_one, distIterStep_apply, oppPlayer_zero,
    oppPlayer_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h0 ▸ h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h0.symm ▸ h1⟩⟩
end IterSimp
/-- Feasibility of every `distIterSeq` iterate in `avgPowerStrategySet` when `0 ≤ pBar`. -/
theorem distIterSeq_mem (sigmaSq : ℝ) (alpha beta h g : L → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar)
    (t : ℕ) (k : Fin 2) : distIterSeq sigmaSq alpha beta h g pBar t k ∈
      avgPowerStrategySet (productJointProb alpha beta) pBar := by
  cases t with
  | zero => rw [distIterSeq_zero]; exact ⟨fun _ ↦ le_rfl, by simpa using hp⟩
  | succ _ =>
    rw [distIterSeq_succ, distIterStep_apply]
    exact bestResponseMap_mem sigmaSq alpha beta h g hp k _
/-- Feasibility of `distIterStepGS` in `avgPowerStrategySet` when `0 ≤ pBar`. -/
theorem distIterStepGS_mem (sigmaSq : ℝ) (alpha beta h g : L → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar)
    (P : Fin 2 → L × L → ℝ) (k : Fin 2) : distIterStepGS sigmaSq alpha beta h g pBar P k ∈
      avgPowerStrategySet (productJointProb alpha beta) pBar := by
  revert k; rw [Fin.forall_fin_two]
  exact ⟨by rw [distIterStepGS_zero]; exact bestResponseMap_mem sigmaSq alpha beta h g hp 0 _,
    by rw [distIterStepGS_one]; exact bestResponseMap_mem sigmaSq alpha beta h g hp 1 _⟩
/-- Feasibility of every `distIterSeqGS` iterate when `0 ≤ pBar` and `P₀` is feasible. -/
theorem distIterSeqGS_mem (sigmaSq : ℝ) (alpha beta h g : L → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar)
    {P₀ : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) (t : ℕ)
    (k : Fin 2) : distIterSeqGS sigmaSq alpha beta h g pBar P₀ t k ∈
      avgPowerStrategySet (productJointProb alpha beta) pBar := by
  cases t with
  | zero => exact hP₀ k
  | succ _ => exact distIterStepGS_mem sigmaSq alpha beta h g hp _ k
/-- **Exact secrecy potential** $\Phi(\mathbf{P})$ of the symmetric two-user product wiretap
Bayesian game (`\label{eq:22}`). -/
noncomputable def productSecrecyPotential (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) : ℝ :=
  ∑ i : L, ∑ j : L, ∑ n : L, ∑ m : L, alpha i * beta j * alpha n * beta m *
    (Real.log (sigmaSq + h i * P 0 (i, j) + h n * P 1 (n, m)) -
     Real.log (sigmaSq + g j * P 0 (i, j) + g m * P 1 (n, m)))
/-- Definitional equality for `productSecrecyPotential`. -/
theorem productSecrecyPotential_def (sigmaSq : ℝ) (alpha beta h g : L → ℝ)
    (P : Fin 2 → L × L → ℝ) : productSecrecyPotential sigmaSq alpha beta h g P =
      ∑ i : L, ∑ j : L, ∑ n : L, ∑ m : L, alpha i * beta j * alpha n * beta m *
        (Real.log (sigmaSq + h i * P 0 (i, j) + h n * P 1 (n, m)) -
         Real.log (sigmaSq + g j * P 0 (i, j) + g m * P 1 (n, m))) := by rfl
private lemma continuousAt_finset_sum_local {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma continuousOn_productSecrecyPotential {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {S : Fin 2 → Set (L × L → ℝ)} (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (hS_nonneg : ∀ k, ∀ Pk ∈ S k, ∀ p, 0 ≤ Pk p) :
    ContinuousOn (productSecrecyPotential sigmaSq alpha beta h g) (Set.pi Set.univ S) := by
  intro P hP; refine ContinuousAt.continuousWithinAt ?_; unfold productSecrecyPotential
  refine continuousAt_finset_sum_local _ fun i _ ↦ continuousAt_finset_sum_local _ fun j _ ↦
    continuousAt_finset_sum_local _ fun n _ ↦ continuousAt_finset_sum_local _ fun m _ ↦
      continuousAt_const.mul ?_
  have hcoord (l : Fin 2) (q : L × L) : ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦ Q l q) P :=
    ((continuous_apply q).comp (continuous_apply l)).continuousAt
  have hlog (c : L → ℝ) (hc : ∀ x, 0 ≤ c x) (a b : L) :
      ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦
        Real.log (sigmaSq + c a * Q 0 (i, j) + c b * Q 1 (n, m))) P := by
    have hlin : ContinuousAt (fun Q : Fin 2 → L × L → ℝ ↦
        sigmaSq + c a * Q 0 (i, j) + c b * Q 1 (n, m)) P :=
      (continuousAt_const.add (continuousAt_const.mul (hcoord 0 (i, j)))).add
        (continuousAt_const.mul (hcoord 1 (n, m)))
    exact hlin.log (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hsigma (mul_nonneg (hc a) (hS_nonneg 0 _ (hP 0 (mem_univ 0)) _)))
      (mul_nonneg (hc b) (hS_nonneg 1 _ (hP 1 (mem_univ 1)) _))).ne'
  exact (hlog h hH i n).sub (hlog g hG j m)
private lemma log_one_add_effectiveGain_sub {sigmaSq a b q p₁ p₂ : ℝ}
    (hsigma : 0 < sigmaSq) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    Real.log (1 + effectiveGain a sigmaSq b q * p₁) -
        Real.log (1 + effectiveGain a sigmaSq b q * p₂) =
      Real.log (sigmaSq + b * q + a * p₁) - Real.log (sigmaSq + b * q + a * p₂) := by
  have hden : 0 < sigmaSq + b * q := add_pos_of_pos_of_nonneg hsigma (mul_nonneg hb hq)
  have hdiv (p : ℝ) : 1 + effectiveGain a sigmaSq b q * p =
      (sigmaSq + b * q + a * p) / (sigmaSq + b * q) := by
    rw [effectiveGain_def]; field_simp [hden.ne']
  rw [hdiv p₁, hdiv p₂,
    Real.log_div (add_pos_of_pos_of_nonneg hden (mul_nonneg ha hp₁)).ne' hden.ne',
    Real.log_div (add_pos_of_pos_of_nonneg hden (mul_nonneg ha hp₂)).ne' hden.ne']; ring
private lemma quad_sum_swap_1 (F : L → L → L → L → ℝ) :
    (∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, F n m i j) =
      ∑ i : L, ∑ j : L, ∑ n : L, ∑ m : L, F i j n m := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma quad_sum_swap_0 (F : L → L → L → L → ℝ) :
    (∑ m : L, ∑ n : L, ∑ j : L, ∑ i : L, F i j n m) =
      ∑ i : L, ∑ j : L, ∑ n : L, ∑ m : L, F i j n m := by
  rw [quad_sum_swap_1 (fun n m i j ↦ F i j n m)]
  simp_rw [show ∀ n : L, (∑ m : L, ∑ i : L, ∑ j : L, F i j n m) =
    ∑ i : L, ∑ m : L, ∑ j : L, F i j n m from fun _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [show ∀ n : L, (∑ m : L, ∑ j : L, F i j n m) = ∑ j : L, ∑ m : L, F i j n m from
    fun _ ↦ Finset.sum_comm]
  exact Finset.sum_comm
/-- **Fundamental Exact-Potential Difference Identity**: for either player $k \in \{0, 1\}$ and
any nonnegative strategies, unilateral utility differences of `productTwoUserAvgUtility` equal
differences of `productSecrecyPotential`. -/
theorem productTwoUserAvgUtility_sub_eq_potential_sub {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j) (k : Fin 2)
    (P : Fin 2 → L × L → ℝ) {Pk Qk : L × L → ℝ} (hPopp : ∀ q, 0 ≤ P (oppPlayer k) q)
    (hPk : ∀ p, 0 ≤ Pk p) (hQk : ∀ p, 0 ≤ Qk p) :
    productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Pk) -
        productTwoUserAvgUtility sigmaSq alpha beta h g k (Function.update P k Qk) =
      productSecrecyPotential sigmaSq alpha beta h g (Function.update P k Pk) -
        productSecrecyPotential sigmaSq alpha beta h g (Function.update P k Qk) := by
  rw [productTwoUserAvgUtility_def, productTwoUserAvgUtility_def, productSecrecyPotential_def,
    productSecrecyPotential_def]
  simp_rw [← Finset.sum_sub_distrib]
  simp only [Function.update_self, Function.update_of_ne (oppPlayer_ne_self k), ← mul_sub,
    degradedStateSecrecy_def]
  have hrew (m n j i : L) :
      Real.log (1 + effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)) * Pk (i, j)) -
        Real.log (1 + effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) * Pk (i, j)) -
      (Real.log (1 + effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m)) * Qk (i, j)) -
        Real.log (1 + effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) * Qk (i, j))) =
      Real.log (sigmaSq + h n * P (oppPlayer k) (n, m) + h i * Pk (i, j)) -
        Real.log (sigmaSq + h n * P (oppPlayer k) (n, m) + h i * Qk (i, j)) -
      (Real.log (sigmaSq + g m * P (oppPlayer k) (n, m) + g j * Pk (i, j)) -
        Real.log (sigmaSq + g m * P (oppPlayer k) (n, m) + g j * Qk (i, j))) := by
    rw [sub_sub_sub_comm,
      log_one_add_effectiveGain_sub hsigma (hH i) (hH n) (hPopp (n, m)) (hPk (i, j)) (hQk (i, j)),
      log_one_add_effectiveGain_sub hsigma (hG j) (hG m) (hPopp (n, m)) (hPk (i, j)) (hQk (i, j))]
  simp_rw [hrew]; clear hrew hPopp; revert k; rw [Fin.forall_fin_two]; constructor
  · rw [quad_sum_swap_0]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [oppPlayer_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [add_right_comm sigmaSq (h n * P 1 (n, m)), add_right_comm sigmaSq (h n * P 1 (n, m)),
      add_right_comm sigmaSq (g m * P 1 (n, m)), add_right_comm sigmaSq (g m * P 1 (n, m))]; ring
  · rw [quad_sum_swap_1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [oppPlayer_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
private noncomputable def brHalfStep (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (k : Fin 2) (P : Fin 2 → L × L → ℝ) : Fin 2 → L × L → ℝ :=
  Function.update P k (bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)))
private lemma distIterStepGS_eq_brHalfStep (sigmaSq : ℝ) (alpha beta h g : L → ℝ) (pBar : ℝ)
    (P : Fin 2 → L × L → ℝ) : distIterStepGS sigmaSq alpha beta h g pBar P =
      brHalfStep sigmaSq alpha beta h g pBar 1 (brHalfStep sigmaSq alpha beta h g pBar 0 P) := by
  ext k p; revert k; rw [Fin.forall_fin_two]
  exact ⟨by simp only [distIterStepGS_zero, brHalfStep,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self, oppPlayer_zero],
    by simp only [distIterStepGS_one, brHalfStep, Function.update_self, oppPlayer_one,
      oppPlayer_zero]⟩
private lemma brHalfStep_mem (sigmaSq : ℝ) (alpha beta h g : L → ℝ) {pBar : ℝ} (hp : 0 ≤ pBar)
    (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hP : ∀ l, P l ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) (l : Fin 2) :
    brHalfStep sigmaSq alpha beta h g pBar k P l ∈
      avgPowerStrategySet (productJointProb alpha beta) pBar := by
  rcases eq_or_ne l k with rfl | hlk
  · simpa only [brHalfStep, Function.update_self] using
      bestResponseMap_mem sigmaSq alpha beta h g hp l (P (oppPlayer l))
  · simpa only [brHalfStep, Function.update_of_ne hlk] using hP l
end BestResponseAndPotentialDefs

section PositiveProbabilities
variable {L : Type*} [Fintype L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ} {pBar : ℝ}
  (hp : 0 ≤ pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
  (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
include hp halpha hbeta hsigma hH hG
/-- Whenever `P (oppPlayer k) ∈ avgPowerStrategySet`, `bestResponseMap ... k (P (oppPlayer k))`
is a constrained best response for player `k`. -/
theorem bestResponseMap_isBestResponseOn (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hPopp : P (oppPlayer k) ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k P
      (bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k))) := by
  classical
  obtain ⟨Pk, hPk, hmax⟩ := (isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta)
    pBar).exists_isMaxOn (nonempty_avgPowerStrategySet _ hp)
    (continuousOn_productTwoUserAvgUtility_update hsigma hH hG
      (fun _ (hQ : _ ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) ↦ hQ.1) k
      (fun _ ↦ P (oppPlayer k)) hPopp.1)
  have hEx : ∃ Q, IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k (fun _ ↦ P (oppPlayer k)) Q :=
    ⟨Pk, hPk, fun _ hQ ↦ hmax hQ⟩
  simp only [bestResponseMap, hEx, ↓reduceDIte]
  refine ⟨hEx.choose_spec.1, fun Q hQ ↦ ?_⟩
  rw [productTwoUserAvgUtility_update_eq sigmaSq alpha beta h g k P Q,
    productTwoUserAvgUtility_update_eq sigmaSq alpha beta h g k P _]
  exact hEx.choose_spec.2 Q hQ
/-- Under strict degradedness at `P (oppPlayer k)`, any constrained best response `Pk` equals
`bestResponseMap ... k (P (oppPlayer k))` by `existsUnique_bestResponsePower`. -/
theorem eq_bestResponseMap_of_isBestResponseOn [Nonempty L] (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hPopp : P (oppPlayer k) ∈ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (hdeg : ∀ i j n m, effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) <
      effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) {Pk : L × L → ℝ}
    (hPk : IsBestResponseOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) k P Pk) :
    Pk = bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)) := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_bestResponsePower hp halpha hbeta hsigma hH hG k P hPopp.1 hdeg
  exact (huniq Pk hPk).trans
    (huniq _ (bestResponseMap_isBestResponseOn hp halpha hbeta hsigma hH hG k hPopp)).symm
private lemma brHalfStep_potential_le (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hP : ∀ l, P l ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    productSecrecyPotential sigmaSq alpha beta h g P ≤
      productSecrecyPotential sigmaSq alpha beta h g
        (brHalfStep sigmaSq alpha beta h g pBar k P) := by
  have hdiff := productTwoUserAvgUtility_sub_eq_potential_sub (alpha := alpha) (beta := beta)
    hsigma hH hG k P (Pk := bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)))
    (Qk := P k) (hP (oppPlayer k)).1
    (bestResponseMap_mem sigmaSq alpha beta h g hp k (P (oppPlayer k))).1 (hP k).1
  have hle := (bestResponseMap_isBestResponseOn hp halpha hbeta hsigma hH hG k
    (hP (oppPlayer k))).2 (P k) (hP k)
  rw [Function.update_eq_self] at hdiff hle
  change _ ≤ productSecrecyPotential sigmaSq alpha beta h g (Function.update P k _); linarith
/-- Every Gauss–Seidel step `distIterStepGS` of Algorithm 1 monotonically increases (or preserves)
`productSecrecyPotential` on feasible strategy profiles. -/
theorem productSecrecyPotential_le_distIterStepGS {P : Fin 2 → L × L → ℝ}
    (hP : ∀ k, P k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    productSecrecyPotential sigmaSq alpha beta h g P ≤
      productSecrecyPotential sigmaSq alpha beta h g
        (distIterStepGS sigmaSq alpha beta h g pBar P) := by
  rw [distIterStepGS_eq_brHalfStep]
  exact (brHalfStep_potential_le hp halpha hbeta hsigma hH hG 0 hP).trans
    (brHalfStep_potential_le hp halpha hbeta hsigma hH hG 1
      (brHalfStep_mem sigmaSq alpha beta h g hp 0 hP))
/-- Monotonicity of `productSecrecyPotential` along `distIterSeqGS` for feasible `P₀`. -/
theorem monotone_productSecrecyPotential_distIterSeqGS {P₀ : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    Monotone (fun t ↦ productSecrecyPotential sigmaSq alpha beta h g
      (distIterSeqGS sigmaSq alpha beta h g pBar P₀ t)) :=
  monotone_nat_of_le_succ fun t ↦ productSecrecyPotential_le_distIterStepGS
    hp halpha hbeta hsigma hH hG (distIterSeqGS_mem sigmaSq alpha beta h g hp hP₀ t)
private lemma tendsto_potential_diff_distIterSeqGS {P₀ : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    Tendsto (fun t ↦ productSecrecyPotential sigmaSq alpha beta h g
        (distIterStepGS sigmaSq alpha beta h g pBar
          (distIterSeqGS sigmaSq alpha beta h g pBar P₀ t)) -
      productSecrecyPotential sigmaSq alpha beta h g
        (distIterSeqGS sigmaSq alpha beta h g pBar P₀ t)) atTop (𝓝 0) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦
      avgPowerStrategySet (productJointProb alpha beta) pBar) :=
    isCompact_univ_pi fun _ ↦ isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta) pBar
  have hphi := continuousOn_productSecrecyPotential (alpha := alpha) (beta := beta)
    (S := fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
    hsigma hH hG fun _ _ hR ↦ hR.1
  have htend := tendsto_atTop_ciSup
    (monotone_productSecrecyPotential_distIterSeqGS hp halpha hbeta hsigma hH hG hP₀)
    ((hK.image_of_continuousOn hphi).bddAbove.mono (range_subset_iff.mpr fun t ↦
      mem_image_of_mem _ fun k _ ↦ distIterSeqGS_mem sigmaSq alpha beta h g hp hP₀ t k))
  have hsucc := htend.comp (tendsto_add_atTop_nat 1)
  dsimp only [Function.comp_def] at hsucc; simp_rw [distIterSeqGS_succ] at hsucc
  simpa only [sub_self] using hsucc.sub htend
end PositiveProbabilities

/-- Under `0 < pBar` and weak degradedness, `bestResponseMap` satisfies `IsBestResponseKKT`. -/
theorem isBestResponseKKT_of_bestResponseMap {L : Type*} [Fintype L] {sigmaSq : ℝ}
    {alpha beta h g : L → ℝ} {pBar : ℝ} (hp : 0 < pBar) (halpha : ∀ i, 0 < alpha i)
    (hbeta : ∀ j, 0 < beta j) (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
    (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hPopp : P (oppPlayer k) ∈ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (hdeg : ∀ i j n m, effectiveGain (g j) sigmaSq (g m) (P (oppPlayer k) (n, m)) ≤
      effectiveGain (h i) sigmaSq (h n) (P (oppPlayer k) (n, m))) :
    ∃ lam nu, IsBestResponseKKT sigmaSq alpha beta h g pBar P k
      (bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k))) lam nu :=
  (isBestResponseOn_product_iff_exists_isBestResponseKKT hp hsigma
    (fun i ↦ (halpha i).le) (fun j ↦ (hbeta j).le) hH hG hPopp.1
    (bestResponseMap_mem sigmaSq alpha beta h g hp.le k (P (oppPlayer k))).1 hdeg).mp
    (bestResponseMap_isBestResponseOn hp.le halpha hbeta hsigma hH hG k hPopp)

section StrictDegradedConvergence
private lemma tendsto_comp_continuousOn {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {K : Set Y} {f : Y → Z} (hf : ContinuousOn f K) {y : Y} (hy : y ∈ K) {g : X → Y}
    {l : Filter X} (hg : ∀ x, g x ∈ K) (ht : Tendsto g l (𝓝 y)) :
    Tendsto (fun x ↦ f (g x)) l (𝓝 (f y)) :=
  (hf y hy).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht (Eventually.of_forall hg))
variable {L : Type*} [Fintype L] [Nonempty L] {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
  {pBar : ℝ} (hp : 0 ≤ pBar) (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ j, 0 < beta j)
  (hsigma : 0 < sigmaSq) (hH : ∀ i, 0 ≤ h i) (hG : ∀ j, 0 ≤ g j)
  (hdeg : ∀ P_opp ∈ avgPowerStrategySet (productJointProb alpha beta) pBar, ∀ i j n m,
    effectiveGain (g j) sigmaSq (g m) (P_opp (n, m)) <
      effectiveGain (h i) sigmaSq (h n) (P_opp (n, m)))
include hp halpha hbeta hsigma hH hG hdeg
/-- Fixed points of `distIterStep` coincide with pure-strategy Bayesian equilibria. -/
theorem isFixedPt_distIterStep_iff_isBayesianEquilibriumOn {P : Fin 2 → L × L → ℝ} :
    Function.IsFixedPt (distIterStep sigmaSq alpha beta h g pBar) P ↔
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) P := by
  rw [Function.IsFixedPt, isBayesianEquilibriumOn_iff_isNashEquilibriumOn,
    isNashEquilibriumOn_iff_forall_isBestResponseOn]; constructor
  · intro hfix k
    have hmem : ∀ l, P l ∈ avgPowerStrategySet (productJointProb alpha beta) pBar := fun l ↦ by
      rw [← congr_fun hfix l, distIterStep_apply]
      exact bestResponseMap_mem sigmaSq alpha beta h g hp l _
    exact (congr_fun hfix k) ▸
      bestResponseMap_isBestResponseOn hp halpha hbeta hsigma hH hG k (hmem (oppPlayer k))
  · intro hbr; ext k p
    exact congr_fun (eq_bestResponseMap_of_isBestResponseOn hp halpha hbeta hsigma hH hG k
      (hbr (oppPlayer k)).1 (hdeg _ (hbr (oppPlayer k)).1) (hbr k)).symm p
/-- Fixed points of `distIterStepGS` coincide with pure-strategy Bayesian equilibria. -/
theorem isFixedPt_distIterStepGS_iff_isBayesianEquilibriumOn {P : Fin 2 → L × L → ℝ} :
    Function.IsFixedPt (distIterStepGS sigmaSq alpha beta h g pBar) P ↔
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) P :=
  (isFixedPt_distIterStepGS_iff_distIterStep sigmaSq alpha beta h g pBar P).trans
    (isFixedPt_distIterStep_iff_isBayesianEquilibriumOn hp halpha hbeta hsigma hH hG hdeg)
/-- **Continuity of `bestResponseMap`** on the compact convex strategy simplex
`avgPowerStrategySet (productJointProb alpha beta) pBar` under strict degradedness. -/
theorem continuousOn_bestResponseMap (k : Fin 2) :
    ContinuousOn (bestResponseMap sigmaSq alpha beta h g pBar k)
      (avgPowerStrategySet (productJointProb alpha beta) pBar) := by
  let S := avgPowerStrategySet (productJointProb alpha beta) pBar
  have hcont := continuousOn_productTwoUserAvgUtility (alpha := alpha) (beta := beta)
    (S := fun _ ↦ S) hsigma hH hG (fun _ _ hR ↦ hR.1) k
  have hmem_upd {w z : L × L → ℝ} (hw : w ∈ S) (hz : z ∈ S) :
      Function.update (fun _ : Fin 2 ↦ w) k z ∈ Set.pi Set.univ (fun _ ↦ S) := fun l _ ↦ by
    rcases eq_or_ne l k with rfl | hlk
    · simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne hlk] using hw
  intro x₀ hx₀
  refine (isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta)
    pBar).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun x ↦ bestResponseMap_mem sigmaSq alpha beta h g hp k x)
    fun y hy hcl ↦ ?_
  obtain ⟨u, hu, hfy⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hx_tend : Tendsto (fun x : L × L → ℝ ↦ x) (u : Filter _) (𝓝 x₀) :=
    hu.trans nhdsWithin_le_nhds
  have hx_mem : ∀ᶠ x in (u : Filter _), x ∈ S := hu self_mem_nhdsWithin
  have hU {ownMap : (L × L → ℝ) → L × L → ℝ} {ownLim : L × L → ℝ} (hwLim : ownLim ∈ S)
      (hw_mem : ∀ x, ownMap x ∈ S) (hw_tend : Tendsto ownMap (u : Filter _) (𝓝 ownLim)) :=
    (hcont _ (hmem_upd hx₀ hwLim)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pi_nhds.mpr fun l ↦ by
          rcases eq_or_ne l k with rfl | hlk
          · simpa only [Function.update_self] using hw_tend
          · simpa only [Function.update_of_ne hlk] using hx_tend)
        (hx_mem.mono fun x hx ↦ hmem_upd hx (hw_mem x)))
  refine eq_bestResponseMap_of_isBestResponseOn hp halpha hbeta hsigma hH hG k
    (P := fun _ ↦ x₀) hx₀ (hdeg x₀ hx₀) ⟨hy, fun Q hQ ↦ ?_⟩
  exact le_of_tendsto_of_tendsto (hU hQ (fun _ ↦ hQ) tendsto_const_nhds)
    (hU hy (fun x ↦ bestResponseMap_mem sigmaSq alpha beta h g hp k x) hfy)
    (hx_mem.mono fun x hx ↦
      (bestResponseMap_isBestResponseOn hp halpha hbeta hsigma hH hG k (P := fun _ ↦ x) hx).2 Q hQ)
private lemma continuousOn_distIterStep :
    ContinuousOn (distIterStep sigmaSq alpha beta h g pBar)
      (Set.pi Set.univ fun _ : Fin 2 ↦ avgPowerStrategySet (productJointProb alpha beta) pBar) :=
  continuousOn_pi.mpr fun k ↦
    (continuousOn_bestResponseMap hp halpha hbeta hsigma hH hG hdeg k).comp
      (continuous_apply (oppPlayer k)).continuousOn fun _ hP ↦ hP _ (mem_univ _)
private lemma continuousOn_distIterStepGS :
    ContinuousOn (distIterStepGS sigmaSq alpha beta h g pBar)
      (Set.pi Set.univ fun _ : Fin 2 ↦
        avgPowerStrategySet (productJointProb alpha beta) pBar) := by
  have hc0 := (continuousOn_bestResponseMap hp halpha hbeta hsigma hH hG hdeg 0).comp
    (s := Set.pi Set.univ fun _ : Fin 2 ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (continuous_apply 1).continuousOn fun _ hP ↦ hP 1 (mem_univ 1)
  rw [continuousOn_pi]; intro k; revert k; rw [Fin.forall_fin_two]
  exact ⟨hc0, (continuousOn_bestResponseMap hp halpha hbeta hsigma hH hG hdeg 1).comp hc0
    fun P _ ↦ bestResponseMap_mem sigmaSq alpha beta h g hp 0 (P 1)⟩
/-- Any convergent full-sequence limit of `distIterSeq` is a pure-strategy Bayesian equilibrium. -/
theorem isBayesianEquilibriumOn_of_tendsto_distIterSeq {Pstar : Fin 2 → L × L → ℝ}
    (htend : Tendsto (distIterSeq sigmaSq alpha beta h g pBar) atTop (𝓝 Pstar)) :
    IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) Pstar := by
  have hseq : ∀ t, distIterSeq sigmaSq alpha beta h g pBar t ∈
      Set.pi Set.univ fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar :=
    fun t k _ ↦ distIterSeq_mem sigmaSq alpha beta h g hp t k
  have hx := (isClosed_set_pi fun _ _ ↦ isClosed_avgPowerStrategySet _ pBar).mem_of_tendsto htend
    (Eventually.of_forall hseq)
  have hsucc : Tendsto (fun t ↦ distIterStep sigmaSq alpha beta h g pBar
      (distIterSeq sigmaSq alpha beta h g pBar t)) atTop (𝓝 Pstar) := by
    simp_rw [← distIterSeq_succ]; exact htend.comp (tendsto_add_atTop_nat 1)
  exact (isFixedPt_distIterStep_iff_isBayesianEquilibriumOn hp halpha hbeta hsigma hH hG hdeg).mp
    (tendsto_nhds_unique (tendsto_comp_continuousOn
      (continuousOn_distIterStep hp halpha hbeta hsigma hH hG hdeg) hx hseq htend) hsucc)
private lemma brHalfStep_eq_of_potential_eq (k : Fin 2) {P : Fin 2 → L × L → ℝ}
    (hP : ∀ l, P l ∈ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (heq : productSecrecyPotential sigmaSq alpha beta h g
        (brHalfStep sigmaSq alpha beta h g pBar k P) =
      productSecrecyPotential sigmaSq alpha beta h g P) :
    brHalfStep sigmaSq alpha beta h g pBar k P = P := by
  have hdiff := productTwoUserAvgUtility_sub_eq_potential_sub (alpha := alpha) (beta := beta)
    hsigma hH hG k P (Pk := bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)))
    (Qk := P k) (hP (oppPlayer k)).1
    (bestResponseMap_mem sigmaSq alpha beta h g hp k (P (oppPlayer k))).1 (hP k).1
  rw [Function.update_eq_self] at hdiff
  have hu : productTwoUserAvgUtility sigmaSq alpha beta h g k
      (Function.update P k (bestResponseMap sigmaSq alpha beta h g pBar k (P (oppPlayer k)))) =
      productTwoUserAvgUtility sigmaSq alpha beta h g k P := by
    change productSecrecyPotential sigmaSq alpha beta h g (Function.update P k _) = _ at heq
    linarith
  have hbr := bestResponseMap_isBestResponseOn hp halpha hbeta hsigma hH hG k (hP (oppPlayer k))
  have hPk_eq := eq_bestResponseMap_of_isBestResponseOn hp halpha hbeta hsigma hH hG k
    (hP (oppPlayer k)) (hdeg _ (hP (oppPlayer k)))
    ⟨hP k, fun Q hQ ↦ by rw [Function.update_eq_self, ← hu]; exact hbr.2 Q hQ⟩
  simp only [brHalfStep, ← hPk_eq, Function.update_eq_self]
/-- Under strict degradedness, `distIterStepGS` preserves `productSecrecyPotential` iff `P` is a
fixed point of `distIterStepGS` (equivalently, a pure-strategy Bayesian equilibrium). -/
theorem productSecrecyPotential_distIterStepGS_eq_iff {P : Fin 2 → L × L → ℝ}
    (hP : ∀ k, P k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    productSecrecyPotential sigmaSq alpha beta h g
        (distIterStepGS sigmaSq alpha beta h g pBar P) =
      productSecrecyPotential sigmaSq alpha beta h g P ↔
      Function.IsFixedPt (distIterStepGS sigmaSq alpha beta h g pBar) P := by
  refine ⟨fun heq ↦ ?_, fun hfix ↦ congrArg _ hfix⟩
  rw [distIterStepGS_eq_brHalfStep] at heq
  have hle0 := brHalfStep_potential_le hp halpha hbeta hsigma hH hG 0 hP
  have hle1 := brHalfStep_potential_le hp halpha hbeta hsigma hH hG 1
    (brHalfStep_mem sigmaSq alpha beta h g hp 0 hP)
  have h0 := brHalfStep_eq_of_potential_eq hp halpha hbeta hsigma hH hG hdeg 0 hP (by linarith)
  rw [h0] at heq
  rw [Function.IsFixedPt, distIterStepGS_eq_brHalfStep, h0,
    brHalfStep_eq_of_potential_eq hp halpha hbeta hsigma hH hG hdeg 1 hP heq]
private lemma isBayesianEquilibriumOn_of_mapClusterPt_distIterSeqGS
    {P₀ Pstar : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (hcl : MapClusterPt Pstar atTop (distIterSeqGS sigmaSq alpha beta h g pBar P₀)) :
    IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) Pstar := by
  obtain ⟨u, hu, htend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  let K : Set (Fin 2 → L × L → ℝ) :=
    Set.pi Set.univ fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar
  have hseq_K : ∀ t, distIterSeqGS sigmaSq alpha beta h g pBar P₀ t ∈ K := fun t k _ ↦
    distIterSeqGS_mem sigmaSq alpha beta h g hp hP₀ t k
  have hPstar_K : Pstar ∈ K := (isClosed_set_pi fun _ _ ↦
    isClosed_avgPowerStrategySet _ pBar).mem_of_tendsto htend (Eventually.of_forall hseq_K)
  have hstep_tend := tendsto_comp_continuousOn
    (continuousOn_distIterStepGS hp halpha hbeta hsigma hH hG hdeg) hPstar_K hseq_K htend
  have hphi_cont : ContinuousOn (productSecrecyPotential sigmaSq alpha beta h g) K :=
    continuousOn_productSecrecyPotential hsigma hH hG fun _ _ hR ↦ hR.1
  have hdiff_eq := tendsto_nhds_unique
    ((tendsto_comp_continuousOn hphi_cont
      (fun k _ ↦ distIterStepGS_mem sigmaSq alpha beta h g hp Pstar k)
      (fun _ k _ ↦ distIterStepGS_mem sigmaSq alpha beta h g hp _ k) hstep_tend).sub
      (tendsto_comp_continuousOn hphi_cont hPstar_K hseq_K htend))
    ((tendsto_potential_diff_distIterSeqGS hp halpha hbeta hsigma hH hG hP₀).mono_left hu)
  exact (isFixedPt_distIterStepGS_iff_isBayesianEquilibriumOn hp halpha hbeta hsigma hH hG hdeg).mp
    ((productSecrecyPotential_distIterStepGS_eq_iff hp halpha hbeta hsigma hH hG hdeg
      fun k ↦ hPstar_K k (mem_univ k)).mp (sub_eq_zero.mp hdiff_eq))
/-- Any convergent full-sequence limit of `distIterSeqGS` is a pure-strategy Bayesian
equilibrium. -/
theorem isBayesianEquilibriumOn_of_tendsto_distIterSeqGS {P₀ Pstar : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar)
    (htend : Tendsto (distIterSeqGS sigmaSq alpha beta h g pBar P₀) atTop (𝓝 Pstar)) :
    IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) Pstar :=
  isBayesianEquilibriumOn_of_mapClusterPt_distIterSeqGS
    hp halpha hbeta hsigma hH hG hdeg hP₀ htend.mapClusterPt
/-- **Unconditional Subsequential Convergence of Algorithm 1 (`\label{alg:loop}`)**: for any
feasible initial profile `P₀` (including `P₀ = 0` on line 284), `distIterSeqGS` admits a
convergent subsequence whose limit is a pure-strategy Bayesian equilibrium, and every cluster
point / convergent subsequence limit of `distIterSeqGS` is a Bayesian equilibrium. -/
theorem exists_subseq_tendsto_distIterSeqGS_isBayesianEquilibriumOn {P₀ : Fin 2 → L × L → ℝ}
    (hP₀ : ∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Pstar : Fin 2 → L × L → ℝ,
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) Pstar ∧
      Tendsto (distIterSeqGS sigmaSq alpha beta h g pBar P₀ ∘ φ) atTop (𝓝 Pstar)) ∧
    ∀ Pstar : Fin 2 → L × L → ℝ,
      MapClusterPt Pstar atTop (distIterSeqGS sigmaSq alpha beta h g pBar P₀) →
      IsBayesianEquilibriumOn (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
        (productTwoUserAvgUtility sigmaSq alpha beta h g) Pstar := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 ↦
      avgPowerStrategySet (productJointProb alpha beta) pBar) :=
    isCompact_univ_pi fun _ ↦ isCompact_avgPowerStrategySet (productJointProb_pos halpha hbeta) pBar
  obtain ⟨Pstar, _, φ, hφ, htend⟩ := hK.tendsto_subseq fun t k _ ↦
    distIterSeqGS_mem sigmaSq alpha beta h g hp hP₀ t k
  exact ⟨⟨φ, hφ, Pstar, isBayesianEquilibriumOn_of_mapClusterPt_distIterSeqGS
    hp halpha hbeta hsigma hH hG hdeg hP₀ (htend.mapClusterPt.of_comp hφ.tendsto_atTop), htend⟩,
    fun _ ↦ isBayesianEquilibriumOn_of_mapClusterPt_distIterSeqGS
      hp halpha hbeta hsigma hH hG hdeg hP₀⟩
/-- **Full-Sequence Convergence of Algorithm 1 under BE Uniqueness (`\label{alg:loop}`)**: if
`Pstar` is the unique Bayesian equilibrium, then the entire Algorithm 1 sequence
`distIterSeqGS sigmaSq alpha beta h g pBar 0` (and from any feasible `P₀`) converges to `Pstar`. -/
theorem tendsto_distIterSeqGS_of_existsUnique {Pstar : Fin 2 → L × L → ℝ}
    (huniq : ∀ Q, IsBayesianEquilibriumOn
      (fun _ ↦ avgPowerStrategySet (productJointProb alpha beta) pBar)
      (productTwoUserAvgUtility sigmaSq alpha beta h g) Q → Q = Pstar) :
    Tendsto (distIterSeqGS sigmaSq alpha beta h g pBar 0) atTop (𝓝 Pstar) ∧
      ∀ P₀ : Fin 2 → L × L → ℝ,
        (∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) →
        Tendsto (distIterSeqGS sigmaSq alpha beta h g pBar P₀) atTop (𝓝 Pstar) := by
  have hconv : ∀ P₀ : Fin 2 → L × L → ℝ,
      (∀ k, P₀ k ∈ avgPowerStrategySet (productJointProb alpha beta) pBar) →
      Tendsto (distIterSeqGS sigmaSq alpha beta h g pBar P₀) atTop (𝓝 Pstar) := fun P₀ hP₀ ↦
    (isCompact_univ_pi fun _ ↦ isCompact_avgPowerStrategySet
      (productJointProb_pos halpha hbeta) pBar).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun t k _ ↦ distIterSeqGS_mem sigmaSq alpha beta h g hp hP₀ t k)
      fun Q _ hcl ↦ huniq Q (isBayesianEquilibriumOn_of_mapClusterPt_distIterSeqGS
        hp halpha hbeta hsigma hH hG hdeg hP₀ hcl)
  exact ⟨hconv 0 fun _ ↦ ⟨fun _ ↦ le_rfl, by simpa using hp⟩, hconv⟩
end StrictDegradedConvergence

section SectionVConvergenceAndNonvacuity
/-- Concrete feasible Section V witness of Erratum 3 (`\label{alg:loop}`, line 292). -/
theorem secV_algLoop_eveInterference_ne :
    (fun _ : Fin 2 × Fin 2 ↦ (1 / 4 : ℝ)) ∈
        avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4) ∧
      literalAlgLoopEveInterference 1 secVG (fun _ _ ↦ 1 / 4) 0 0 1 ≠
        aggInterfEve 1 secVG (fun _ _ ↦ 1 / 4) 0 0 1 := by
  refine ⟨⟨fun _ ↦ by norm_num, ?_⟩, not_eq_literalAlgLoopEveInterference ?_ (by norm_num)⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, productJointProb_apply, secVAlpha_zero, secVAlpha_one,
      secVBeta_zero, secVBeta_one]
    norm_num
  · simp only [secVG_zero, secVG_one]; norm_num
/-- Unconditional Algorithm 1 subsequential convergence and cluster-point optimality on the
Section V channel model ($L = 2$, $\alpha = \beta = [1/2, 1/2]$, $H = [2, 7/2]$,
$G = [1/5, 3/10]$, $\sigma^2 = 1$, $\overline{P} = 1/4$). -/
theorem exists_subseq_tendsto_distIterSeqGS_secV :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Pstar : Fin 2 → Fin 2 × Fin 2 → ℝ,
      IsBayesianEquilibriumOn
        (fun _ ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4))
        (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) Pstar ∧
      Tendsto (distIterSeqGS 1 secVAlpha secVBeta secVH secVG (1 / 4) 0 ∘ φ) atTop (𝓝 Pstar)) ∧
    ∀ Pstar : Fin 2 → Fin 2 × Fin 2 → ℝ,
      MapClusterPt Pstar atTop (distIterSeqGS 1 secVAlpha secVBeta secVH secVG (1 / 4) 0) →
      IsBayesianEquilibriumOn
        (fun _ ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4))
        (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) Pstar :=
  exists_subseq_tendsto_distIterSeqGS_isBayesianEquilibriumOn
    (by norm_num) secVAlpha_pos secVBeta_pos one_pos
    (fun i ↦ (secVH_pos i).le) (fun j ↦ (secVG_pos j).le)
    (fun _ hPopp ↦ secV_strictDegraded_of_pBar_le le_rfl hPopp)
    (fun _ ↦ ⟨fun _ ↦ le_rfl, by norm_num⟩)
/-- Unconditional full-sequence convergence of Algorithm 1 (`distIterSeqGS`) to the unique
Bayesian equilibrium on the Section V channel model at $\overline{P} = 1 / 10$. -/
theorem tendsto_distIterSeqGS_secV :
    ∃! Pstar : Fin 2 → Fin 2 × Fin 2 → ℝ,
      IsBayesianEquilibriumOn
        (fun _ ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 10))
        (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) Pstar ∧
      Tendsto (distIterSeqGS 1 secVAlpha secVBeta secVH secVG (1 / 10) 0) atTop (𝓝 Pstar) := by
  obtain ⟨Pstar, hBE, huniq⟩ := existsUnique_isBayesianEquilibriumOn_secV_product
  refine ⟨Pstar, ⟨hBE, (tendsto_distIterSeqGS_of_existsUnique (by norm_num) secVAlpha_pos
    secVBeta_pos one_pos (fun i ↦ (secVH_pos i).le) (fun j ↦ (secVG_pos j).le)
    (fun _ hPopp ↦ secV_strictDegraded_of_pBar_le (by norm_num) hPopp) huniq).1⟩,
    fun Q ⟨hQ, _⟩ ↦ huniq Q hQ⟩
/-- Joint intended-domain non-vacuity witness on the concrete Section V channel model. -/
theorem secV_joint_nonvacuity_witness :
    TauCeti.HasSlaterCondition (lpNonnegSet : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        (productBudgetConstraint secVAlpha secVBeta (1 / 4)) ∧
      (∀ P_opp ∈ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4),
        ∀ k : Fin 2, ∃! Pk, IsBestResponseOn
          (fun _ ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4))
          (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) k (fun _ ↦ P_opp) Pk) ∧
      ∃ P : Fin 2 → Fin 2 × Fin 2 → ℝ,
        IsBayesianEquilibriumOn
          (fun _ ↦ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4))
          (productTwoUserAvgUtility 1 secVAlpha secVBeta secVH secVG) P ∧
        Function.IsFixedPt (distIterStep 1 secVAlpha secVBeta secVH secVG (1 / 4)) P ∧
        Function.IsFixedPt (distIterStepGS 1 secVAlpha secVBeta secVH secVG (1 / 4)) P ∧
        ∀ k : Fin 2, ∃ lam nu,
          IsBestResponseKKT 1 secVAlpha secVBeta secVH secVG (1 / 4) P k (P k) lam nu ∧
            0 < lam ∧
            ∑ i : Fin 2, ∑ j : Fin 2, secVBeta j * secVAlpha i * P k (i, j) = 1 / 4 := by
  have hH_nn : ∀ i, 0 ≤ secVH i := fun i ↦ (secVH_pos i).le
  have hG_nn : ∀ j, 0 ≤ secVG j := fun j ↦ (secVG_pos j).le
  have hdeg : ∀ P_opp ∈ avgPowerStrategySet (productJointProb secVAlpha secVBeta) (1 / 4),
      ∀ i j n m, effectiveGain (secVG j) 1 (secVG m) (P_opp (n, m)) <
        effectiveGain (secVH i) 1 (secVH n) (P_opp (n, m)) :=
    fun _ hPopp ↦ secV_strictDegraded_of_pBar_le le_rfl hPopp
  refine ⟨hasSlaterCondition_productAvgPower secVAlpha secVBeta (by norm_num),
    fun P_opp hPopp k ↦ existsUnique_bestResponsePower (by norm_num) secVAlpha_pos secVBeta_pos
      one_pos hH_nn hG_nn k (fun _ ↦ P_opp) hPopp.1 (hdeg P_opp hPopp), ?_⟩
  obtain ⟨P, hP⟩ := exists_isBayesianEquilibriumOn_product (pBar := 1 / 4) (by norm_num)
    secVAlpha_pos secVBeta_pos one_pos hH_nn hG_nn fun Q hQ i j n m ↦ (hdeg Q hQ i j n m).le
  refine ⟨P, hP,
    (isFixedPt_distIterStep_iff_isBayesianEquilibriumOn (by norm_num) secVAlpha_pos secVBeta_pos
      one_pos hH_nn hG_nn hdeg).mpr hP,
    (isFixedPt_distIterStepGS_iff_isBayesianEquilibriumOn (by norm_num) secVAlpha_pos secVBeta_pos
      one_pos hH_nn hG_nn hdeg).mpr hP, fun k ↦ ?_⟩
  have hbr := (isBayesianEquilibriumOn_iff_isNashEquilibriumOn.mp hP |>
    isNashEquilibriumOn_iff_forall_isBestResponseOn.mp) k
  have hPopp := (isBayesianEquilibriumOn_iff.mp hP).1 (oppPlayer k)
  obtain ⟨lam, nu, hkkt⟩ := (isBestResponseOn_product_iff_exists_isBestResponseKKT
    (by norm_num) one_pos (fun i ↦ (secVAlpha_pos i).le) (fun j ↦ (secVBeta_pos j).le)
    hH_nn hG_nn hPopp.1 (isBayesianEquilibriumOn_iff.mp hP |>.1 k).1
    fun i j n m ↦ (hdeg _ hPopp i j n m).le).mp hbr
  exact ⟨lam, nu, hkkt, isBestResponseKKT_lambda_pos_and_budget_tight secVAlpha_pos secVBeta_pos
    one_pos hH_nn hG_nn hPopp.1 (hdeg _ hPopp) hkkt⟩
end SectionVConvergenceAndNonvacuity

end Papers.arxiv_2306_09209
