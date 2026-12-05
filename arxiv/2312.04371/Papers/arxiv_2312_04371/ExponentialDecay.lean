module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Xu, Jialin Zheng, Guannan Qu, "A
   Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
   Inverter-based Voltage Control", arXiv:2312.04371 (v1), https://arxiv.org/abs/2312.04371v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04371.NetworkedMDP

/-!
# Exponential Decay Property and Truncated Critics for Networked MDPs

This module formalizes the exponential decay property of individual Q-functions, truncated
$\kappa$-hop critics, and neighbor-critic actor guidance under standard Lean axioms:

1. **Global Q-functions and $(c, \rho)$-exponential decay**: `avgGlobalQ`, `HasExponentialDecay`,
   equivalent global-restriction characterization, monotonicity, and algebraic closure.
2. **Truncated $\kappa$-hop Q-functions and neighbor-critic guidance**: `truncatedQ` over arbitrary
   remote distributions, joint measurability, uniform boundedness, the $c \rho^{\kappa+1}$ error
   bound (both under explicit integrability and automatically for measurable or bounded
   Q-functions), and `neighborCriticSum` with $2\kappa$-hop locality and
   $|\mathcal{N}_i^\kappa| c \rho^{\kappa+1}$ error bound.
3. **Networked MDP Q-functions and light-cone marginal indistinguishability**: state-action
   Q-functions (`NetworkedMDP.stateIndividualQ`, `NetworkedMDP.stateGlobalQ`) and
   observation-action Q-functions under local initial belief kernels (`NetworkedMDP.obsIndividualQ`,
   `NetworkedMDP.obsGlobalQ`, `NetworkedMDP.IsConsistentBelief`), joint measurability, global
   average decomposition, and inductive light-cone indistinguishability along `trajMeasureFrom` and
   `stepKernel ^ t`.
4. **Exponential decay for networked MDPs and DG voltage control**: sharp oscillation-based
   $(\overline{r} / (1 - \gamma), \gamma)$ exponential decay for state-action and
   observation-action Q-functions, nonnegative-bounded and symmetric-bounded corollaries, and the
   $(201 / 20) / (1 - \gamma)$ bound for `dgStageReward` in $[-10, 0.05]$.

## Main declarations

- `Papers.arxiv_2312_04371.avgGlobalQ`, `Papers.arxiv_2312_04371.HasExponentialDecay`,
  `Papers.arxiv_2312_04371.hasExponentialDecay_iff_restrictHop_eq`
- `Papers.arxiv_2312_04371.truncatedQ`, `Papers.arxiv_2312_04371.measurable_uncurry_truncatedQ`,
  `Papers.arxiv_2312_04371.abs_sub_truncatedQ_le`,
  `Papers.arxiv_2312_04371.abs_sub_truncatedQ_le_of_measurable`,
  `Papers.arxiv_2312_04371.abs_sub_truncatedQ_le_of_bounded`
- `Papers.arxiv_2312_04371.neighborCriticSum`,
  `Papers.arxiv_2312_04371.neighborCriticSum_congr_two_hop`,
  `Papers.arxiv_2312_04371.abs_sum_sub_neighborCriticSum_truncatedQ_le`
- `Papers.arxiv_2312_04371.NetworkedMDP.stateIndividualQ`,
  `Papers.arxiv_2312_04371.NetworkedMDP.stateGlobalQ`,
  `Papers.arxiv_2312_04371.NetworkedMDP.stateGlobalQ_eq_avgGlobalQ`,
  `Papers.arxiv_2312_04371.NetworkedMDP.obsIndividualQ`,
  `Papers.arxiv_2312_04371.NetworkedMDP.obsGlobalQ`,
  `Papers.arxiv_2312_04371.NetworkedMDP.obsGlobalQ_eq_avgGlobalQ`
- `Papers.arxiv_2312_04371.NetworkedMDP.trajMeasureFrom_map_restrictHop_eq_of_eq`,
  `Papers.arxiv_2312_04371.NetworkedMDP.stepKernel_pow_map_restrictHop_eq_of_eq`,
  `Papers.arxiv_2312_04371.NetworkedMDP.integral_trajIndividualReward_eq_of_le`
- `Papers.arxiv_2312_04371.NetworkedMDP.hasExponentialDecay_stateIndividualQ_of_oscillation_le`,
  `Papers.arxiv_2312_04371.NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_oscillation_le`,
  `Papers.arxiv_2312_04371.NetworkedMDP.hasExponentialDecay_of_nonneg_and_le`,
  `Papers.arxiv_2312_04371.NetworkedMDP.hasExponentialDecay_of_abs_le`,
  `Papers.arxiv_2312_04371.NetworkedMDP.hasExponentialDecay_stateIndividualQ_of_dgStageReward`

## Source correspondence

Corresponds to Section IV-A (`main.tex` lines 170--280) of Han Xu, Jialin Zheng, and Guannan Qu,
*A Scalable Network-Aware Multi-Agent Reinforcement Learning Framework for Decentralized
Inverter-based Voltage Control*, `arXiv:2312.04371v1`:
- Eq. (4) (, lines 194--202): `avgGlobalQ`,
  `NetworkedMDP.stateIndividualQ`, `NetworkedMDP.stateGlobalQ`,
  `NetworkedMDP.stateGlobalQ_eq_avgGlobalQ`, `NetworkedMDP.obsIndividualQ`,
  `NetworkedMDP.obsGlobalQ`, `NetworkedMDP.obsGlobalQ_eq_avgGlobalQ`.
- Eq. (5) (, lines 205--227): `HasExponentialDecay`,
  `hasExponentialDecay_iff_restrictHop_eq`,
  `HasExponentialDecay.abs_updateCoord_sub_le_of_mem_hopComplement`.
- Proposition 1 (, lines 228--235, citing Lemma 2 of
  Qu, Wierman, and Li, `arXiv:1912.02906`): `NetworkedMDP.trajMeasureFrom_map_restrictHop_eq_of_eq`,
  `NetworkedMDP.hasExponentialDecay_stateIndividualQ_of_oscillation_le`,
  `NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_oscillation_le`,
  `NetworkedMDP.hasExponentialDecay_of_nonneg_and_le`, `NetworkedMDP.hasExponentialDecay_of_abs_le`,
  `dgVoltageControlMDP_hasExponentialDecay`, `canonicalDGVoltageMDP_hasExponentialDecay`.
- Eqs. (6)--(8) (, ,
  , lines 240--279): `truncatedQ`, `abs_sub_truncatedQ_le`,
  `abs_sub_truncatedQ_restrictHop_le`, `neighborCriticSum`, `abs_sum_sub_neighborCriticSum_le`.

## Formalization Notes

In `arXiv:2312.04371v1` (`main.tex` lines 232--234), Proposition 1 states only that $r_i$ is upper
bounded by $\overline{r}$, omitting the lower bound $0 \le r_i$ assumed in Lemma 2 of Qu, Wierman,
and Li (`arXiv:1912.02906`); for signed rewards such as Eq. (3) in $[-10, 0.05]$, the sharp decay
constant uses the reward oscillation span (`README.md#formalization-notes`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2312_04371

/-! ### 1. Global Q-Functions and the $(c, \rho)$-Exponential Decay Property -/

section GeneralQFunctions

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- Global Q-function $Q^\pi(\mathbf{o}, \mathbf{a}) = \frac{1}{N} \sum_{i \in \iota}
Q_i^\pi(\mathbf{o}, \mathbf{a})$ averaged across all agents' individual Q-functions. -/
noncomputable def avgGlobalQ (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ)
    (o : ∀ j, O j) (a : ∀ j, A j) : ℝ :=
  (∑ i, qInd i o a) / (Fintype.card ι : ℝ)

theorem avgGlobalQ_def (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ)
    (o : ∀ j, O j) (a : ∀ j, A j) :
    avgGlobalQ qInd o a = (∑ i, qInd i o a) / (Fintype.card ι : ℝ) := by rfl

@[simp] theorem avgGlobalQ_zero (o : ∀ j, O j) (a : ∀ j, A j) :
    avgGlobalQ (fun (_ : ι) (_ : ∀ j, O j) (_ : ∀ j, A j) ↦ (0 : ℝ)) o a = 0 := by
  simp [avgGlobalQ_def]

theorem avgGlobalQ_const [Nonempty ι] (C : ℝ) (o : ∀ j, O j) (a : ∀ j, A j) :
    avgGlobalQ (fun (_ : ι) (_ : ∀ j, O j) (_ : ∀ j, A j) ↦ C) o a = C := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avgGlobalQ_def, mul_div_cancel_left₀, hN]

theorem abs_avgGlobalQ_le [Nonempty ι] {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ}
    {B : ℝ} (hB : ∀ i o a, |qInd i o a| ≤ B) (o : ∀ j, O j) (a : ∀ j, A j) :
    |avgGlobalQ qInd o a| ≤ B := by
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgGlobalQ_def, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |∑ i, qInd i o a| ≤ ∑ i, |qInd i o a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ ↦ hB i o a
    _ = B * Fintype.card ι := by simp [mul_comm]

theorem measurable_uncurry_avgGlobalQ [∀ j, MeasurableSpace (O j)] [∀ j, MeasurableSpace (A j)]
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ}
    (hq : ∀ i, Measurable (Function.uncurry (qInd i))) :
    Measurable (Function.uncurry (avgGlobalQ qInd)) := by
  have hfun : Function.uncurry (avgGlobalQ qInd) = fun p : (∀ j, O j) × (∀ j, A j) ↦
      (∑ i, Function.uncurry (qInd i) p) / (Fintype.card ι : ℝ) := rfl
  rw [hfun]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ hq i).div_const _

/-- The $(c, \rho)$-exponential decay property for a family of individual Q-functions `qInd` over
graph `G`: for every agent `i` and radius $\kappa \ge 0$, varying observations and actions outside
$\mathcal{N}_i^\kappa$ alters `qInd i` by at most $c \rho^{\kappa + 1}$. -/
def HasExponentialDecay (G : SimpleGraph ι) (c ρ : ℝ)
    (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ) : Prop :=
  ∀ (i : ι) (κ : ℕ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (oRem oRem' : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j)
    (aRem aRem' : ∀ j : hopComplement G i κ, A j),
    |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
      qInd i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')| ≤ c * ρ ^ (κ + 1)

theorem hasExponentialDecay_def (G : SimpleGraph ι) (c ρ : ℝ)
    (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ) :
    HasExponentialDecay G c ρ qInd =
      (∀ (i : ι) (κ : ℕ)
        (oLoc : ∀ j : hopNeighborhood G i κ, O j)
        (oRem oRem' : ∀ j : hopComplement G i κ, O j)
        (aLoc : ∀ j : hopNeighborhood G i κ, A j)
        (aRem aRem' : ∀ j : hopComplement G i κ, A j),
        |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
          qInd i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')| ≤ c * ρ ^ (κ + 1)) := by
  rfl

theorem hasExponentialDecay_iff (G : SimpleGraph ι) (c ρ : ℝ)
    (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ) :
    HasExponentialDecay G c ρ qInd ↔
      ∀ (i : ι) (κ : ℕ)
        (oLoc : ∀ j : hopNeighborhood G i κ, O j)
        (oRem oRem' : ∀ j : hopComplement G i κ, O j)
        (aLoc : ∀ j : hopNeighborhood G i κ, A j)
        (aRem aRem' : ∀ j : hopComplement G i κ, A j),
        |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
          qInd i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')| ≤ c * ρ ^ (κ + 1) :=
  Iff.rfl

theorem HasExponentialDecay.abs_sub_le {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ} (h : HasExponentialDecay G c ρ qInd)
    (i : ι) (κ : ℕ) (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (oRem oRem' : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j)
    (aRem aRem' : ∀ j : hopComplement G i κ, A j) :
    |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
      qInd i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')| ≤ c * ρ ^ (κ + 1) :=
  h i κ oLoc oRem oRem' aLoc aRem aRem'

/-- Equivalent global-profile form of $(c, \rho)$-exponential decay: whenever two global profiles
`(o, a)` and `(o', a')` agree on $\mathcal{N}_i^\kappa$,
`|qInd i o a - qInd i o' a'| ≤ c * ρ ^ (κ + 1)`. -/
theorem HasExponentialDecay.abs_sub_le_of_restrictHop_eq {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ} (h : HasExponentialDecay G c ρ qInd)
    {i : ι} {κ : ℕ} {o o' : ∀ j, O j} {a a' : ∀ j, A j}
    (ho : restrictHop G i κ o = restrictHop G i κ o')
    (ha : restrictHop G i κ a = restrictHop G i κ a') :
    |qInd i o a - qInd i o' a'| ≤ c * ρ ^ (κ + 1) := by
  have ho_eq : o = mergeHop G i κ (restrictHop G i κ o) (restrictHopComplement G i κ o) :=
    (mergeHop_restrict_self G i κ o).symm
  have ho'_eq : o' = mergeHop G i κ (restrictHop G i κ o) (restrictHopComplement G i κ o') := by
    rw [ho]; exact (mergeHop_restrict_self G i κ o').symm
  have ha_eq : a = mergeHop G i κ (restrictHop G i κ a) (restrictHopComplement G i κ a) :=
    (mergeHop_restrict_self G i κ a).symm
  have ha'_eq : a' = mergeHop G i κ (restrictHop G i κ a) (restrictHopComplement G i κ a') := by
    rw [ha]; exact (mergeHop_restrict_self G i κ a').symm
  rw [ho_eq, ho'_eq, ha_eq, ha'_eq]
  exact h i κ (restrictHop G i κ o) (restrictHopComplement G i κ o)
    (restrictHopComplement G i κ o') (restrictHop G i κ a) (restrictHopComplement G i κ a)
    (restrictHopComplement G i κ a')

/-- Equivalence between `HasExponentialDecay` and bounded sensitivity of `qInd i` on any pair of
joint observation-action profiles agreeing on the $\kappa$-hop neighborhood `hopNeighborhood G i κ`.
-/
theorem hasExponentialDecay_iff_restrictHop_eq (G : SimpleGraph ι) (c ρ : ℝ)
    (qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ) :
    HasExponentialDecay G c ρ qInd ↔
      ∀ (i : ι) (κ : ℕ) (o o' : ∀ j, O j) (a a' : ∀ j, A j),
        restrictHop G i κ o = restrictHop G i κ o' →
        restrictHop G i κ a = restrictHop G i κ a' →
        |qInd i o a - qInd i o' a'| ≤ c * ρ ^ (κ + 1) := by
  refine ⟨fun h i κ o o' a a' ho ha ↦ h.abs_sub_le_of_restrictHop_eq ho ha, ?_⟩
  intro h i κ oLoc oRem oRem' aLoc aRem aRem'
  exact h i κ _ _ _ _
    (by simp only [restrict_hopNeighborhood_mergeHop])
    (by simp only [restrict_hopNeighborhood_mergeHop])

theorem HasExponentialDecay.mul_pow_nonneg_of_nonempty [Nonempty ι]
    [∀ j, Nonempty (O j)] [∀ j, Nonempty (A j)] {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ} (h : HasExponentialDecay G c ρ qInd)
    (κ : ℕ) : 0 ≤ c * ρ ^ (κ + 1) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let o₀ : ∀ j, O j := fun j ↦ Classical.arbitrary (O j)
  let a₀ : ∀ j, A j := fun j ↦ Classical.arbitrary (A j)
  have hle := h.abs_sub_le_of_restrictHop_eq (i := i) (κ := κ) (o := o₀) (o' := o₀)
    (a := a₀) (a' := a₀) rfl rfl
  simpa using hle

theorem HasExponentialDecay.mono {G : SimpleGraph ι} {c₁ c₂ ρ₁ ρ₂ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ}
    (h : HasExponentialDecay G c₁ ρ₁ qInd) (hc : c₁ ≤ c₂)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hc₂ : 0 ≤ c₂) :
    HasExponentialDecay G c₂ ρ₂ qInd := by
  intro i κ oLoc oRem oRem' aLoc aRem aRem'
  have hpow : ρ₁ ^ (κ + 1) ≤ ρ₂ ^ (κ + 1) := pow_le_pow_left₀ hρ₁ hρ (κ + 1)
  calc |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
          qInd i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')|
      ≤ c₁ * ρ₁ ^ (κ + 1) := h i κ oLoc oRem oRem' aLoc aRem aRem'
    _ ≤ c₂ * ρ₁ ^ (κ + 1) := mul_le_mul_of_nonneg_right hc (pow_nonneg hρ₁ (κ + 1))
    _ ≤ c₂ * ρ₂ ^ (κ + 1) := mul_le_mul_of_nonneg_left hpow hc₂

theorem hasExponentialDecay_const (G : SimpleGraph ι) {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (val : ι → ℝ) :
    HasExponentialDecay G c ρ (fun i (_ : ∀ j, O j) (_ : ∀ j, A j) ↦ val i) := by
  intro i κ _ _ _ _ _ _
  simpa using mul_nonneg hc (pow_nonneg hρ (κ + 1))

theorem HasExponentialDecay.neg {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ} (h : HasExponentialDecay G c ρ qInd) :
    HasExponentialDecay G c ρ (fun i o a ↦ -qInd i o a) := by
  intro i κ oLoc oRem oRem' aLoc aRem aRem'
  rw [neg_sub_neg, abs_sub_comm]
  exact h i κ oLoc oRem oRem' aLoc aRem aRem'

theorem HasExponentialDecay.smul {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ} (h : HasExponentialDecay G c ρ qInd)
    (r : ℝ) :
    HasExponentialDecay G (|r| * c) ρ (fun i o a ↦ r * qInd i o a) := by
  intro i κ oLoc oRem oRem' aLoc aRem aRem'
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i κ oLoc oRem oRem' aLoc aRem aRem') (abs_nonneg r)

theorem HasExponentialDecay.add {G : SimpleGraph ι} {c₁ c₂ ρ : ℝ}
    {q₁ q₂ : ∀ _i : ι, (∀ j, O j) → (∀ j, A j) → ℝ}
    (h₁ : HasExponentialDecay G c₁ ρ q₁) (h₂ : HasExponentialDecay G c₂ ρ q₂) :
    HasExponentialDecay G (c₁ + c₂) ρ (fun i o a ↦ q₁ i o a + q₂ i o a) := by
  intro i κ oLoc oRem oRem' aLoc aRem aRem'
  have hsplit : (q₁ i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) +
      q₂ i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem)) -
      (q₁ i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem') +
      q₂ i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')) =
      (q₁ i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        q₁ i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')) +
      (q₂ i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        q₂ i (mergeHop G i κ oLoc oRem') (mergeHop G i κ aLoc aRem')) := by ring
  rw [hsplit, add_mul]
  exact (abs_add_le _ _).trans
    (add_le_add (h₁ i κ oLoc oRem oRem' aLoc aRem aRem')
      (h₂ i κ oLoc oRem oRem' aLoc aRem aRem'))

/-- Under $(c, \rho)$-exponential decay, changing agent `i`'s action alters any remote agent
`j ∈ hopComplement G i κ`'s individual Q-function by at most $c \rho^{\kappa+1}$. -/
theorem HasExponentialDecay.abs_updateCoord_sub_le_of_mem_hopComplement {G : SimpleGraph ι}
    {c ρ : ℝ} {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ}
    (h : HasExponentialDecay G c ρ qInd) {i j : ι} {κ : ℕ} (hj : j ∈ hopComplement G i κ)
    (o : ∀ m, O m) (a : ∀ m, A m) (ai ai' : A i) :
    |qInd j o (updateCoord a i ai) - qInd j o (updateCoord a i ai')| ≤ c * ρ ^ (κ + 1) := by
  refine h.abs_sub_le_of_restrictHop_eq rfl ?_
  rw [restrictHop_updateCoord_of_mem_hopComplement hj a ai,
    restrictHop_updateCoord_of_mem_hopComplement hj a ai']

end GeneralQFunctions

/-! ### 2. Truncated $\kappa$-Hop Q-Functions and Neighbor-Critic Guidance -/

section TruncatedQFunctions

variable {ι : Type*} [Fintype ι] {O A : ι → Type*}

/-- $\kappa$-hop neighbor critics guidance sum
$\sum_{j \in \mathcal{N}_i^\kappa} \hat{Q}_j^\pi(\mathbf{o}_{\mathcal{N}_j^\kappa},
\mathbf{a}_{\mathcal{N}_j^\kappa})$ guiding decentralized actor updates for agent `i`. -/
noncomputable def neighborCriticSum (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) : ℝ :=
  ∑ j ∈ hopNeighborhood G i κ, qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)

theorem neighborCriticSum_def (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) :
    neighborCriticSum G i κ qTrunc o a =
      ∑ j ∈ hopNeighborhood G i κ, qTrunc j (restrictHop G j κ o) (restrictHop G j κ a) := by
  rfl

/-- $2\kappa$-hop locality: `neighborCriticSum G i κ qTrunc o a` depends only on observations and
actions within the $(2\kappa)$-hop neighborhood $\mathcal{N}_i^{2\kappa}$ of agent `i`. -/
theorem neighborCriticSum_congr_two_hop (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    {o o' : ∀ m, O m} {a a' : ∀ m, A m}
    (ho : restrictHop G i (κ + κ) o = restrictHop G i (κ + κ) o')
    (ha : restrictHop G i (κ + κ) a = restrictHop G i (κ + κ) a') :
    neighborCriticSum G i κ qTrunc o a = neighborCriticSum G i κ qTrunc o' a' := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsub : hopNeighborhood G j κ ⊆ hopNeighborhood G i (κ + κ) :=
    fun _ hm ↦ mem_hopNeighborhood_add hj hm
  have ho_j : restrictHop G j κ o = restrictHop G j κ o' := by
    rw [← restrictSub₂_restrictHop hsub o, ← restrictSub₂_restrictHop hsub o', ho]
  have ha_j : restrictHop G j κ a = restrictHop G j κ a' := by
    rw [← restrictSub₂_restrictHop hsub a, ← restrictSub₂_restrictHop hsub a', ha]
  rw [ho_j, ha_j]

/-- Approximation bound between the exact $\kappa$-hop neighbor Q-sum and any truncated critic sum
`neighborCriticSum` with per-agent error at most $\varepsilon$. -/
theorem abs_sum_sub_neighborCriticSum_le (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ)
    (qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ)
    (o : ∀ m, O m) (a : ∀ m, A m) {ε : ℝ}
    (herr : ∀ j ∈ hopNeighborhood G i κ,
      |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| ≤ ε) :
    |(∑ j ∈ hopNeighborhood G i κ, qInd j o a) - neighborCriticSum G i κ qTrunc o a| ≤
      ((hopNeighborhood G i κ).card : ℝ) * ε := by
  rw [neighborCriticSum_def, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ hopNeighborhood G i κ,
          (qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a))|
      ≤ ∑ j ∈ hopNeighborhood G i κ,
          |qInd j o a - qTrunc j (restrictHop G j κ o) (restrictHop G j κ a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ hopNeighborhood G i κ, ε := Finset.sum_le_sum fun j hj ↦ herr j hj
    _ = ((hopNeighborhood G i κ).card : ℝ) * ε := by simp

variable [∀ j, MeasurableSpace (O j)] [∀ j, MeasurableSpace (A j)]

/-- Truncated individual Q-function
$\hat{Q}_i^\pi(\mathbf{o}_{\mathcal{N}_i^\kappa}, \mathbf{a}_{\mathcal{N}_i^\kappa}) =
\mathbb{E}_{(\mathbf{o}_{\mathcal{N}_{-i}^\kappa}, \mathbf{a}_{\mathcal{N}_{-i}^\kappa}) \sim
\mu_{\mathrm{rem}}}[Q_i^\pi(\mathbf{o}, \mathbf{a})]$ over an arbitrary measure `μRem` on
complementary observations and actions. -/
noncomputable def truncatedQ (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    (qInd : (∀ j, O j) → (∀ j, A j) → ℝ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) : ℝ :=
  ∫ p, qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2) ∂μRem

theorem truncatedQ_def (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    (qInd : (∀ j, O j) → (∀ j, A j) → ℝ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    truncatedQ G i κ μRem qInd oLoc aLoc =
      ∫ p, qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2) ∂μRem := by rfl

@[simp] theorem truncatedQ_dirac (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (p₀ : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j))
    {qInd : (∀ j, O j) → (∀ j, A j) → ℝ} (hq : Measurable (Function.uncurry qInd))
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    truncatedQ G i κ (Measure.dirac p₀) qInd oLoc aLoc =
      qInd (mergeHop G i κ oLoc p₀.1) (mergeHop G i κ aLoc p₀.2) := by
  rw [truncatedQ_def]
  have hm : Measurable (fun p : (∀ j : hopComplement G i κ, O j) ×
      (∀ j : hopComplement G i κ, A j) ↦
      qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) :=
    hq.comp (((measurable_mergeHop G i κ).comp (measurable_const.prodMk measurable_fst)).prodMk
      ((measurable_mergeHop G i κ).comp (measurable_const.prodMk measurable_snd)))
  exact integral_dirac' _ p₀ hm.stronglyMeasurable

@[simp] theorem truncatedQ_const (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsProbabilityMeasure μRem] (C : ℝ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    truncatedQ G i κ μRem (fun _ _ ↦ C) oLoc aLoc = C := by
  simp [truncatedQ_def]

private lemma measurable_mergeHop_pair (G : SimpleGraph ι) (i : ι) (κ : ℕ) :
    Measurable (fun x : ((∀ j : hopNeighborhood G i κ, O j) × (∀ j : hopNeighborhood G i κ, A j)) ×
        ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)) ↦
      (mergeHop G i κ x.1.1 x.2.1, mergeHop G i κ x.1.2 x.2.2)) :=
  ((measurable_mergeHop G i κ).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_mergeHop G i κ).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

private lemma measurable_mergeHop_slice (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    {qInd : (∀ j, O j) → (∀ j, A j) → ℝ} (hq : Measurable (Function.uncurry qInd))
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    Measurable (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
      qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) :=
  hq.comp (((measurable_mergeHop G i κ).comp (measurable_const.prodMk measurable_fst)).prodMk
    ((measurable_mergeHop G i κ).comp (measurable_const.prodMk measurable_snd)))

/-- Joint measurability of `(oLoc, aLoc) ↦ truncatedQ G i κ μRem qInd oLoc aLoc` whenever
`Function.uncurry qInd` is measurable and `μRem` is finite. -/
theorem measurable_uncurry_truncatedQ (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsFiniteMeasure μRem] {qInd : (∀ j, O j) → (∀ j, A j) → ℝ}
    (hq : Measurable (Function.uncurry qInd)) :
    Measurable (Function.uncurry (truncatedQ G i κ μRem qInd)) := by
  let L := (∀ j : hopNeighborhood G i κ, O j) × (∀ j : hopNeighborhood G i κ, A j)
  let F : L → ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)) → ℝ :=
    fun la p ↦ qInd (mergeHop G i κ la.1 p.1) (mergeHop G i κ la.2 p.2)
  have hF : StronglyMeasurable (Function.uncurry F) :=
    (hq.comp (measurable_mergeHop_pair G i κ)).stronglyMeasurable
  have hEq : Function.uncurry (truncatedQ G i κ μRem qInd) =
      fun la : L ↦ ∫ p, F la p ∂(Kernel.const L μRem la) := by
    ext la; rfl
  rw [hEq]
  exact hF.integral_kernel_prod_right.measurable

theorem measurable_neighborCriticSum (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    {qTrunc : ∀ j : ι, (∀ m : hopNeighborhood G j κ, O m) →
      (∀ m : hopNeighborhood G j κ, A m) → ℝ}
    (hq : ∀ j, Measurable (Function.uncurry (qTrunc j))) :
    Measurable (Function.uncurry (neighborCriticSum G i κ qTrunc)) :=
  Finset.measurable_sum (hopNeighborhood G i κ) fun j _ ↦
    (hq j).comp
      (((measurable_restrictHop G j κ).comp measurable_fst).prodMk
        ((measurable_restrictHop G j κ).comp measurable_snd))

theorem integrable_mergeHop_of_bounded (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsFiniteMeasure μRem] {qInd : (∀ j, O j) → (∀ j, A j) → ℝ}
    (hq : Measurable (Function.uncurry qInd)) {B : ℝ} (hB : ∀ o a, |qInd o a| ≤ B)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    Integrable (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
      qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) μRem :=
  Integrable.of_bound (measurable_mergeHop_slice G i κ hq oLoc aLoc).aestronglyMeasurable B
    (ae_of_all μRem fun p ↦ by rw [Real.norm_eq_abs]; exact hB _ _)

/-- Uniform bound on `truncatedQ` under any probability measure `μRem` whenever `|qInd o a| ≤ B`. -/
theorem abs_truncatedQ_le (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsProbabilityMeasure μRem] {qInd : (∀ j, O j) → (∀ j, A j) → ℝ}
    {B : ℝ} (hB : ∀ o a, |qInd o a| ≤ B)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    |truncatedQ G i κ μRem qInd oLoc aLoc| ≤ B := by
  obtain ⟨p₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μRem
  have hB₀ : 0 ≤ B :=
    (abs_nonneg _).trans (hB (mergeHop G i κ oLoc p₀.1) (mergeHop G i κ aLoc p₀.2))
  rw [truncatedQ_def]
  by_cases hint : Integrable
      (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
        qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) μRem
  · calc |∫ p, qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2) ∂μRem|
        ≤ ∫ p, |qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)| ∂μRem :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂μRem := integral_mono hint.abs (integrable_const B) (fun p ↦ hB _ _)
      _ = B := by simp
  · rw [integral_undef hint, abs_zero]; exact hB₀

/-- Integral comparison step for the truncated Q-function error bound:
$|Q_i^\pi(\mathbf{o}, \mathbf{a}) - \hat{Q}_i^\pi(\mathbf{o}_{\mathcal{N}_i^\kappa},
\mathbf{a}_{\mathcal{N}_i^\kappa})| \le \mathbb{E}[|Q_i^\pi(\mathbf{o}_{\mathcal{N}_i^\kappa},
\mathbf{o}_{\mathcal{N}_{-i}^\kappa}, \mathbf{a}_{\mathcal{N}_i^\kappa},
\mathbf{a}_{\mathcal{N}_{-i}^\kappa}) - Q_i^\pi(\mathbf{o}_{\mathcal{N}_i^\kappa},
\tilde{\mathbf{o}}_{\mathcal{N}_{-i}^\kappa}, \mathbf{a}_{\mathcal{N}_i^\kappa},
\tilde{\mathbf{a}}_{\mathcal{N}_{-i}^\kappa})|]$. -/
theorem abs_sub_truncatedQ_le_integral (G : SimpleGraph ι) (i : ι) (κ : ℕ)
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsProbabilityMeasure μRem] {qInd : (∀ j, O j) → (∀ j, A j) → ℝ}
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (oRem : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) (aRem : ∀ j : hopComplement G i κ, A j)
    (hint : Integrable
      (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
        qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) μRem) :
    |qInd (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        truncatedQ G i κ μRem qInd oLoc aLoc| ≤
      ∫ p, |qInd (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        qInd (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)| ∂μRem := by
  rw [truncatedQ_def]
  have hconst : qInd (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) =
      ∫ _, qInd (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) ∂μRem := by simp
  conv_lhs => rw [hconst, ← integral_sub (integrable_const _) hint]
  exact abs_integral_le_integral_abs

/-- Truncated Q-function approximation error bound under $(c, \rho)$-exponential decay and
integrability against any remote probability distribution `μRem i κ`. -/
theorem abs_sub_truncatedQ_le {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    (i : ι) (κ : ℕ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (oRem : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) (aRem : ∀ j : hopComplement G i κ, A j)
    (hint : Integrable
      (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
        qInd i (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) (μRem i κ)) :
    |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        truncatedQ G i κ (μRem i κ) (qInd i) oLoc aLoc| ≤ c * ρ ^ (κ + 1) := by
  let C := qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem)
  have hdiff : Integrable
      (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
        |C - qInd i (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)|) (μRem i κ) :=
    ((integrable_const C).sub hint).abs
  calc |C - truncatedQ G i κ (μRem i κ) (qInd i) oLoc aLoc|
      ≤ ∫ p, |C - qInd i (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)| ∂(μRem i κ) :=
        abs_sub_truncatedQ_le_integral G i κ (μRem i κ) oLoc oRem aLoc aRem hint
    _ ≤ ∫ _, (c * ρ ^ (κ + 1)) ∂(μRem i κ) :=
        integral_mono hdiff (integrable_const _) fun p ↦
          hdecay.abs_sub_le i κ oLoc oRem p.1 aLoc aRem p.2
    _ = c * ρ ^ (κ + 1) := by simp

/-- Global-profile form of the truncated Q-function approximation error bound. -/
theorem abs_sub_truncatedQ_restrictHop_le {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    (i : ι) (κ : ℕ) (o : ∀ j, O j) (a : ∀ j, A j)
    (hint : Integrable
      (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
        qInd i (mergeHop G i κ (restrictHop G i κ o) p.1)
          (mergeHop G i κ (restrictHop G i κ a) p.2)) (μRem i κ)) :
    |qInd i o a -
        truncatedQ G i κ (μRem i κ) (qInd i) (restrictHop G i κ o) (restrictHop G i κ a)| ≤
      c * ρ ^ (κ + 1) := by
  have h := abs_sub_truncatedQ_le hdecay μRem i κ (restrictHop G i κ o)
    (restrictHopComplement G i κ o) (restrictHop G i κ a) (restrictHopComplement G i κ a) hint
  simpa only [mergeHop_restrict_self] using h

/-- Under $(c, \rho)$-exponential decay and joint measurability of `qInd i`, the integrand in
`truncatedQ` is automatically bounded and integrable against any finite measure `μRem`. -/
theorem integrable_mergeHop_of_hasExponentialDecay {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    {i : ι} {κ : ℕ}
    (μRem : Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [IsFiniteMeasure μRem] (hq : Measurable (Function.uncurry (qInd i)))
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (aLoc : ∀ j : hopNeighborhood G i κ, A j) :
    Integrable (fun p : (∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j) ↦
      qInd i (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2)) μRem := by
  rcases isEmpty_or_nonempty
      ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)) with hE | hN
  · have hμ0 : μRem = 0 := by ext s _; rw [Set.eq_empty_of_isEmpty s, measure_empty]; simp
    rw [hμ0]; exact integrable_zero_measure
  · obtain ⟨p₀⟩ := hN
    let B := |qInd i (mergeHop G i κ oLoc p₀.1) (mergeHop G i κ aLoc p₀.2)| + c * ρ ^ (κ + 1)
    refine Integrable.of_bound (measurable_mergeHop_slice G i κ hq oLoc aLoc).aestronglyMeasurable
      B (ae_of_all μRem fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hstep := hdecay.abs_sub_le i κ oLoc p.1 p₀.1 aLoc p.2 p₀.2
    linarith [abs_sub_abs_le_abs_sub
      (qInd i (mergeHop G i κ oLoc p.1) (mergeHop G i κ aLoc p.2))
      (qInd i (mergeHop G i κ oLoc p₀.1) (mergeHop G i κ aLoc p₀.2))]

/-- Truncated Q-function error bound assuming only $(c, \rho)$-exponential decay and joint
measurability of `qInd i`, discharging integrability automatically. -/
theorem abs_sub_truncatedQ_le_of_measurable {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    {i : ι} (hq : Measurable (Function.uncurry (qInd i))) (κ : ℕ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (oRem : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) (aRem : ∀ j : hopComplement G i κ, A j) :
    |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        truncatedQ G i κ (μRem i κ) (qInd i) oLoc aLoc| ≤ c * ρ ^ (κ + 1) :=
  abs_sub_truncatedQ_le hdecay μRem i κ oLoc oRem aLoc aRem
    (integrable_mergeHop_of_hasExponentialDecay hdecay (μRem i κ) hq oLoc aLoc)

/-- Global-profile truncated Q-function error bound for measurable `qInd i` with zero manual
integrability hypotheses. -/
theorem abs_sub_truncatedQ_restrictHop_le_of_measurable {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    {i : ι} (hq : Measurable (Function.uncurry (qInd i))) (κ : ℕ)
    (o : ∀ j, O j) (a : ∀ j, A j) :
    |qInd i o a -
        truncatedQ G i κ (μRem i κ) (qInd i) (restrictHop G i κ o) (restrictHop G i κ a)| ≤
      c * ρ ^ (κ + 1) :=
  abs_sub_truncatedQ_restrictHop_le hdecay μRem i κ o a
    (integrable_mergeHop_of_hasExponentialDecay hdecay (μRem i κ) hq _ _)

/-- Bounded-measurable specialization of the truncated Q-function error bound with zero manual
integrability hypotheses. -/
theorem abs_sub_truncatedQ_le_of_bounded {G : SimpleGraph ι} {c ρ B : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    {i : ι} (hq : Measurable (Function.uncurry (qInd i)))
    (hB : ∀ o a, |qInd i o a| ≤ B) (κ : ℕ)
    (oLoc : ∀ j : hopNeighborhood G i κ, O j) (oRem : ∀ j : hopComplement G i κ, O j)
    (aLoc : ∀ j : hopNeighborhood G i κ, A j) (aRem : ∀ j : hopComplement G i κ, A j) :
    |qInd i (mergeHop G i κ oLoc oRem) (mergeHop G i κ aLoc aRem) -
        truncatedQ G i κ (μRem i κ) (qInd i) oLoc aLoc| ≤ c * ρ ^ (κ + 1) :=
  abs_sub_truncatedQ_le hdecay μRem i κ oLoc oRem aLoc aRem
    (integrable_mergeHop_of_bounded G i κ (μRem i κ) hq hB oLoc aLoc)

/-- Global-profile bounded-measurable specialization of the truncated Q-function error bound. -/
theorem abs_sub_truncatedQ_restrictHop_le_of_bounded {G : SimpleGraph ι} {c ρ B : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement G i κ, O j) × (∀ j : hopComplement G i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    {i : ι} (hq : Measurable (Function.uncurry (qInd i)))
    (hB : ∀ o a, |qInd i o a| ≤ B) (κ : ℕ) (o : ∀ j, O j) (a : ∀ j, A j) :
    |qInd i o a -
        truncatedQ G i κ (μRem i κ) (qInd i) (restrictHop G i κ o) (restrictHop G i κ a)| ≤
      c * ρ ^ (κ + 1) :=
  abs_sub_truncatedQ_restrictHop_le hdecay μRem i κ o a
    (integrable_mergeHop_of_bounded G i κ (μRem i κ) hq hB _ _)

/-- Error bound between the exact $\kappa$-hop neighbor Q-sum and the expectation-truncated sum
`neighborCriticSum G i κ (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j))` under $(c, \rho)$-decay
and joint measurability of `qInd`. -/
theorem abs_sum_sub_neighborCriticSum_truncatedQ_le {G : SimpleGraph ι} {c ρ : ℝ}
    {qInd : ∀ _j : ι, (∀ m, O m) → (∀ m, A m) → ℝ} (hdecay : HasExponentialDecay G c ρ qInd)
    (μRem : ∀ j : ι, ∀ κ : ℕ,
      Measure ((∀ m : hopComplement G j κ, O m) × (∀ m : hopComplement G j κ, A m)))
    [∀ j κ, IsProbabilityMeasure (μRem j κ)]
    (hq : ∀ j, Measurable (Function.uncurry (qInd j)))
    (i : ι) (κ : ℕ) (o : ∀ m, O m) (a : ∀ m, A m) :
    |(∑ j ∈ hopNeighborhood G i κ, qInd j o a) -
        neighborCriticSum G i κ (fun j ↦ truncatedQ G j κ (μRem j κ) (qInd j)) o a| ≤
      ((hopNeighborhood G i κ).card : ℝ) * (c * ρ ^ (κ + 1)) :=
  abs_sum_sub_neighborCriticSum_le G i κ qInd _ o a fun j _ ↦
    abs_sub_truncatedQ_restrictHop_le_of_measurable hdecay μRem (hq j) κ o a

end TruncatedQFunctions

/-! ### 3. Networked MDP Q-Functions and Light-Cone Marginal Indistinguishability -/

section NetworkedMDPQFunctions

variable {ι : Type*} [Fintype ι] {S O A : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)]

/-- Individual state-action Q-function
$Q_i^\pi(\mathbf{s}, \mathbf{a}) = \mathbb{E}[\sum_{t=0}^\infty \gamma^t r_{i,t} \mid
\mathbf{s}_0 = \mathbf{s}, \mathbf{a}_0 = \mathbf{a}]$ of agent `i`. -/
noncomputable def NetworkedMDP.stateIndividualQ (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) : ℝ :=
  ∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasureFrom π (s₀, a₀)

theorem NetworkedMDP.stateIndividualQ_def (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.stateIndividualQ π i s₀ a₀ =
      ∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasureFrom π (s₀, a₀) := by rfl

/-- Global state-action Q-function
$Q^\pi(\mathbf{s}, \mathbf{a}) = \mathbb{E}[\sum_{t=0}^\infty \gamma^t r_t \mid
\mathbf{s}_0 = \mathbf{s}, \mathbf{a}_0 = \mathbf{a}]$. -/
noncomputable def NetworkedMDP.stateGlobalQ (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) : ℝ :=
  ∫ ω, M.discountedTrajectoryReturn ω ∂M.trajMeasureFrom π (s₀, a₀)

theorem NetworkedMDP.stateGlobalQ_def (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.stateGlobalQ π s₀ a₀ =
      ∫ ω, M.discountedTrajectoryReturn ω ∂M.trajMeasureFrom π (s₀, a₀) := by rfl

theorem NetworkedMDP.measurable_uncurry_stateIndividualQ (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) :
    Measurable (Function.uncurry (M.stateIndividualQ π i)) := by
  have hfun : Function.uncurry (M.stateIndividualQ π i) =
      fun sa₀ : (∀ j, S j) × (∀ j, A j) ↦
        ∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasureFrom π sa₀ := rfl
  rw [hfun]
  exact M.measurable_integral_individualTrajectoryReturn π i

theorem NetworkedMDP.abs_stateIndividualQ_le (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ j o a, |M.stageReward j o a| ≤ R)
    (i : ι) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    |M.stateIndividualQ π i s₀ a₀| ≤ max R 0 / (1 - M.discount) := by
  rw [M.stateIndividualQ_def]
  calc |∫ ω, M.individualTrajectoryReturn i ω ∂M.trajMeasureFrom π (s₀, a₀)|
      ≤ ∫ ω, |M.individualTrajectoryReturn i ω| ∂M.trajMeasureFrom π (s₀, a₀) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, max R 0 / (1 - M.discount) ∂M.trajMeasureFrom π (s₀, a₀) :=
        integral_mono (M.integrable_individualTrajectoryReturn hR i _).abs (integrable_const _)
          (fun ω ↦ M.abs_individualTrajectoryReturn_le hR i ω)
    _ = max R 0 / (1 - M.discount) := by simp

theorem NetworkedMDP.stateIndividualQ_eq_tsum (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ j o a, |M.stageReward j o a| ≤ R)
    (i : ι) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.stateIndividualQ π i s₀ a₀ =
      ∑' t : ℕ, M.discount ^ t * ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s₀, a₀) :=
  M.integral_individualTrajectoryReturn_eq_tsum hR i (M.trajMeasureFrom π (s₀, a₀))

/-- Global state-action Q-function equals the average of individual state-action Q-functions under
bounded stage rewards: $Q^\pi(\mathbf{s}, \mathbf{a}) = \frac{1}{N} \sum_{i=1}^N
Q_i^\pi(\mathbf{s}, \mathbf{a})$. -/
theorem NetworkedMDP.stateGlobalQ_eq_avgGlobalQ (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ j o a, |M.stageReward j o a| ≤ R)
    (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.stateGlobalQ π s₀ a₀ = avgGlobalQ (M.stateIndividualQ π) s₀ a₀ := by
  rw [M.stateGlobalQ_def, avgGlobalQ_def]
  have hfun : M.discountedTrajectoryReturn =
      fun ω ↦ (∑ i, M.individualTrajectoryReturn i ω) / (Fintype.card ι : ℝ) :=
    funext (M.discountedTrajectoryReturn_eq_sum_div hR)
  rw [hfun, integral_div, integral_finsetSum Finset.univ fun i _ ↦
    M.integrable_individualTrajectoryReturn hR i (M.trajMeasureFrom π (s₀, a₀))]
  rfl

/-- Consistency condition on local initial belief kernels `β₀`: given local observation `oi`,
`β₀ i oi` concentrates on states `si` whose observation `M.obs i si` equals `oi`. -/
def NetworkedMDP.IsConsistentBelief (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) :
    Prop :=
  ∀ i (oi : O i), (β₀ i oi).map (M.obs i) = Measure.dirac oi

theorem NetworkedMDP.isConsistentBelief_id {M : NetworkedMDP ι S S A}
    (hobs : ∀ i, M.obs i = id) :
    M.IsConsistentBelief (fun _ ↦ Kernel.id) := by
  intro i oi
  simp [hobs i, Kernel.id_apply]

/-- Individual observation-action Q-function
$Q_i^\pi(\mathbf{o}, \mathbf{a}) = \mathbb{E}_{\mathbf{s}_0 \sim \bigotimes_j \beta_{0,j}(o_j)}
[Q_i^\pi(\mathbf{s}_0, \mathbf{a})]$ conditioned on initial observations $\mathbf{o}$ and actions
$\mathbf{a}$ via a local initial state belief kernel family `β₀`. -/
noncomputable def NetworkedMDP.obsIndividualQ (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) (π : LocalizedPolicy ι O A) (i : ι)
    (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) : ℝ :=
  ∫ s₀, M.stateIndividualQ π i s₀ a₀ ∂Measure.pi (fun j ↦ β₀ j (o₀ j))

theorem NetworkedMDP.obsIndividualQ_def (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) (π : LocalizedPolicy ι O A) (i : ι)
    (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) :
    M.obsIndividualQ β₀ π i o₀ a₀ =
      ∫ s₀, M.stateIndividualQ π i s₀ a₀ ∂Measure.pi (fun j ↦ β₀ j (o₀ j)) := by rfl

/-- Global observation-action Q-function
$Q^\pi(\mathbf{o}, \mathbf{a}) = \mathbb{E}_{\mathbf{s}_0 \sim \bigotimes_j \beta_{0,j}(o_j)}
[Q^\pi(\mathbf{s}_0, \mathbf{a})]$. -/
noncomputable def NetworkedMDP.obsGlobalQ (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) (π : LocalizedPolicy ι O A)
    (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) : ℝ :=
  ∫ s₀, M.stateGlobalQ π s₀ a₀ ∂Measure.pi (fun j ↦ β₀ j (o₀ j))

theorem NetworkedMDP.obsGlobalQ_def (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) (π : LocalizedPolicy ι O A)
    (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) :
    M.obsGlobalQ β₀ π o₀ a₀ =
      ∫ s₀, M.stateGlobalQ π s₀ a₀ ∂Measure.pi (fun j ↦ β₀ j (o₀ j)) := by rfl

private lemma measure_pi_dirac_eq_dirac {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] (x : ∀ j, X j) :
    Measure.pi (fun j ↦ Measure.dirac (x j)) = Measure.dirac x := by
  refine Measure.pi_eq fun E hE ↦ ?_
  classical
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hE)]
  by_cases hx : x ∈ Set.univ.pi E
  · have hx' : ∀ j, x j ∈ E j := fun j ↦ hx j (Set.mem_univ j)
    simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact (Finset.prod_eq_one fun j _ ↦ by
      rw [Measure.dirac_apply' _ (hE j), Set.indicator_of_mem (hx' j)]; rfl).symm
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_univ_pi] at hx; push Not at hx
    obtain ⟨j₀, hj₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by
      rw [Measure.dirac_apply' _ (hE j₀), Set.indicator_of_notMem hj₀])).symm

/-- In the fully observed setting (`O = S`), `obsIndividualQ` with `β₀ = fun _ ↦ Kernel.id`
recovers `stateIndividualQ` identically. -/
@[simp] theorem NetworkedMDP.obsIndividualQ_id (M : NetworkedMDP ι S S A)
    (π : LocalizedPolicy ι S A) (i : ι) (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.obsIndividualQ (fun _ ↦ Kernel.id) π i s₀ a₀ = M.stateIndividualQ π i s₀ a₀ := by
  rw [M.obsIndividualQ_def]
  have hpi : Measure.pi (fun j ↦ (Kernel.id : Kernel (S j) (S j)) (s₀ j)) = Measure.dirac s₀ := by
    simp_rw [Kernel.id_apply]; exact measure_pi_dirac_eq_dirac s₀
  rw [hpi]
  exact integral_dirac' _ s₀
    ((M.measurable_uncurry_stateIndividualQ π i).comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable

theorem NetworkedMDP.measurable_uncurry_obsIndividualQ (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) (i : ι) :
    Measurable (Function.uncurry (M.obsIndividualQ β₀ π i)) := by
  let κBelief : Kernel ((∀ j, O j) × (∀ j, A j)) (∀ j, S j) :=
    piKernel (fun j ↦ (β₀ j).comap (fun p : (∀ m, O m) × (∀ m, A m) ↦ p.1 j)
      ((measurable_pi_apply j).comp measurable_fst))
  let F : ((∀ j, O j) × (∀ j, A j)) → (∀ j, S j) → ℝ :=
    fun oa s₀ ↦ M.stateIndividualQ π i s₀ oa.2
  have hF : StronglyMeasurable (Function.uncurry F) :=
    ((M.measurable_uncurry_stateIndividualQ π i).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable
  have hEq : Function.uncurry (M.obsIndividualQ β₀ π i) =
      fun oa ↦ ∫ s₀, F oa s₀ ∂κBelief oa := by
    ext oa
    rw [Function.uncurry_apply_pair, M.obsIndividualQ_def]
    simp only [κBelief, piKernel_apply, Kernel.comap_apply, F]
  rw [hEq]
  exact hF.integral_kernel_prod_right.measurable

theorem NetworkedMDP.abs_obsIndividualQ_le (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ j o a, |M.stageReward j o a| ≤ R)
    (i : ι) (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) :
    |M.obsIndividualQ β₀ π i o₀ a₀| ≤ max R 0 / (1 - M.discount) := by
  rw [M.obsIndividualQ_def]
  have hm : Measurable (fun s₀ : ∀ j, S j ↦ M.stateIndividualQ π i s₀ a₀) :=
    (M.measurable_uncurry_stateIndividualQ π i).comp (measurable_id.prodMk measurable_const)
  have hint : Integrable (fun s₀ : ∀ j, S j ↦ M.stateIndividualQ π i s₀ a₀)
      (Measure.pi (fun j ↦ β₀ j (o₀ j))) :=
    Integrable.of_bound hm.aestronglyMeasurable (max R 0 / (1 - M.discount))
      (ae_of_all _ fun s₀ ↦ by
        rw [Real.norm_eq_abs]; exact M.abs_stateIndividualQ_le π hR i s₀ a₀)
  calc |∫ s₀, M.stateIndividualQ π i s₀ a₀ ∂Measure.pi (fun j ↦ β₀ j (o₀ j))|
      ≤ ∫ s₀, |M.stateIndividualQ π i s₀ a₀| ∂Measure.pi (fun j ↦ β₀ j (o₀ j)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, max R 0 / (1 - M.discount) ∂Measure.pi (fun j ↦ β₀ j (o₀ j)) :=
        integral_mono hint.abs (integrable_const _)
          (fun s₀ ↦ M.abs_stateIndividualQ_le π hR i s₀ a₀)
    _ = max R 0 / (1 - M.discount) := by simp

/-- Global observation-action Q-function equals the average of individual observation-action
Q-functions under bounded stage rewards: $Q^\pi(\mathbf{o}, \mathbf{a}) = \frac{1}{N}
\sum_{i=1}^N Q_i^\pi(\mathbf{o}, \mathbf{a})$. -/
theorem NetworkedMDP.obsGlobalQ_eq_avgGlobalQ (M : NetworkedMDP ι S O A)
    (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {R : ℝ} (hR : ∀ j o a, |M.stageReward j o a| ≤ R)
    (o₀ : ∀ j, O j) (a₀ : ∀ j, A j) :
    M.obsGlobalQ β₀ π o₀ a₀ = avgGlobalQ (M.obsIndividualQ β₀ π) o₀ a₀ := by
  rw [M.obsGlobalQ_def, avgGlobalQ_def]
  simp_rw [M.stateGlobalQ_eq_avgGlobalQ π hR _ a₀, avgGlobalQ_def]
  have hint : ∀ i : ι, Integrable (fun s₀ : ∀ j, S j ↦ M.stateIndividualQ π i s₀ a₀)
      (Measure.pi (fun j ↦ β₀ j (o₀ j))) := fun i ↦
    Integrable.of_bound
      ((M.measurable_uncurry_stateIndividualQ π i).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (max R 0 / (1 - M.discount))
      (ae_of_all _ fun s₀ ↦ by
        rw [Real.norm_eq_abs]; exact M.abs_stateIndividualQ_le π hR i s₀ a₀)
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  rfl

/-- In the fully observed setting (`O = S`) with bounded stage rewards, `obsGlobalQ` with
`β₀ = fun _ ↦ Kernel.id` recovers `stateGlobalQ` identically. -/
theorem NetworkedMDP.obsGlobalQ_id (M : NetworkedMDP ι S S A)
    (π : LocalizedPolicy ι S A) {R : ℝ} (hR : ∀ j s a, |M.stageReward j s a| ≤ R)
    (s₀ : ∀ j, S j) (a₀ : ∀ j, A j) :
    M.obsGlobalQ (fun _ ↦ Kernel.id) π s₀ a₀ = M.stateGlobalQ π s₀ a₀ := by
  rw [M.obsGlobalQ_eq_avgGlobalQ _ π hR, M.stateGlobalQ_eq_avgGlobalQ π hR]
  simp [avgGlobalQ_def]

private lemma restrictHop_eq_of_le {G : SimpleGraph ι} {i : ι} {κ₁ κ₂ : ℕ}
    {X : ι → Type*} (hκ : κ₁ ≤ κ₂) {x y : ∀ j, X j}
    (h : restrictHop G i κ₂ x = restrictHop G i κ₂ y) :
    restrictHop G i κ₁ x = restrictHop G i κ₁ y := by
  rw [← restrictSub₂_restrictHop (hopNeighborhood_mono hκ) x,
    ← restrictSub₂_restrictHop (hopNeighborhood_mono hκ) y, h]

private lemma measurable_projHop (G : SimpleGraph ι) (i : ι) (r : ℕ) :
    Measurable (Prod.map (restrictHop (X := S) G i r) (restrictHop (X := A) G i r)) :=
  (measurable_restrictHop G i r).prodMap (measurable_restrictHop G i r)

/-- Light-cone marginal indistinguishability along trajectory measures: if initial states and
actions agree on $\mathcal{N}_i^{t + r}$, then at time `t` the joint law of states and actions on
$\mathcal{N}_i^r$ is identical. -/
theorem NetworkedMDP.trajMeasureFrom_map_restrictHop_eq_of_eq (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) :
    ∀ (t r : ℕ) {s s' : ∀ m, S m} {a a' : ∀ m, A m},
      restrictHop M.graph i (t + r) s = restrictHop M.graph i (t + r) s' →
      restrictHop M.graph i (t + r) a = restrictHop M.graph i (t + r) a' →
      ((M.trajMeasureFrom π (s, a)).map fun ω ↦ ω t).map
          (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r)) =
        ((M.trajMeasureFrom π (s', a')).map fun ω ↦ ω t).map
          (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r))
  | 0, r, s, s', a, a', hs, ha => by
    rw [Nat.zero_add] at hs ha
    rw [M.trajMeasureFrom_map_eval_zero, M.trajMeasureFrom_map_eval_zero]
    rw [Measure.map_dirac' (measurable_projHop M.graph i r),
      Measure.map_dirac' (measurable_projHop M.graph i r)]
    congr 1; exact Prod.ext hs ha
  | t + 1, r, s, s', a, a', hs, ha => by
    have hs_prev : restrictHop M.graph i (t + (r + 1)) s =
        restrictHop M.graph i (t + (r + 1)) s' :=
      restrictHop_eq_of_le (by omega) hs
    have ha_prev : restrictHop M.graph i (t + (r + 1)) a =
        restrictHop M.graph i (t + (r + 1)) a' :=
      restrictHop_eq_of_le (by omega) ha
    have ih := M.trajMeasureFrom_map_restrictHop_eq_of_eq π i t (r + 1) hs_prev ha_prev
    rw [M.trajMeasureFrom_map_eval_succ, M.trajMeasureFrom_map_eval_succ]
    rw [Measure.map_comp _ _ (measurable_projHop M.graph i r),
      Measure.map_comp _ _ (measurable_projHop M.graph i r)]
    let lift : ((∀ j : hopNeighborhood M.graph i (r + 1), S j) ×
        (∀ j : hopNeighborhood M.graph i (r + 1), A j)) → (∀ m, S m) × (∀ m, A m) :=
      fun p ↦ (mergeHop M.graph i (r + 1) p.1 (restrictHopComplement M.graph i (r + 1) s),
        mergeHop M.graph i (r + 1) p.2 (restrictHopComplement M.graph i (r + 1) a))
    have hlift_meas : Measurable lift :=
      ((measurable_mergeHop M.graph i (r + 1)).comp
          (measurable_fst.prodMk measurable_const)).prodMk
        ((measurable_mergeHop M.graph i (r + 1)).comp
          (measurable_snd.prodMk measurable_const))
    let κproj : Kernel ((∀ m, S m) × (∀ m, A m))
        ((∀ j : hopNeighborhood M.graph i r, S j) ×
          (∀ j : hopNeighborhood M.graph i r, A j)) :=
      (M.stepKernel π).map (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r))
    let κlift : Kernel ((∀ j : hopNeighborhood M.graph i (r + 1), S j) ×
        (∀ j : hopNeighborhood M.graph i (r + 1), A j))
        ((∀ j : hopNeighborhood M.graph i r, S j) ×
          (∀ j : hopNeighborhood M.graph i r, A j)) :=
      κproj.comap lift hlift_meas
    have hfactor : κproj = κlift.comap
        (Prod.map (restrictHop M.graph i (r + 1)) (restrictHop M.graph i (r + 1)))
        (measurable_projHop M.graph i (r + 1)) := by
      ext1 p
      rw [Kernel.comap_apply, Kernel.comap_apply,
        Kernel.map_apply _ (measurable_projHop M.graph i r),
        Kernel.map_apply _ (measurable_projHop M.graph i r)]
      exact M.stepKernel_map_restrictHop_eq_of_eq π i r (by simp) (by simp)
    have hcomp_eq : ∀ μ : Measure ((∀ m, S m) × (∀ m, A m)),
        κproj ∘ₘ μ =
          κlift ∘ₘ (μ.map (Prod.map (restrictHop M.graph i (r + 1))
            (restrictHop M.graph i (r + 1)))) := fun μ ↦ by
      rw [hfactor]
      ext E hE
      rw [Measure.bind_apply hE (Kernel.aemeasurable _),
        Measure.bind_apply hE (Kernel.aemeasurable _),
        lintegral_map (κlift.measurable_coe hE) (measurable_projHop M.graph i (r + 1))]
      rfl
    change κproj ∘ₘ ((M.trajMeasureFrom π (s, a)).map fun ω ↦ ω t) =
      κproj ∘ₘ ((M.trajMeasureFrom π (s', a')).map fun ω ↦ ω t)
    rw [hcomp_eq, hcomp_eq, ih]

/-- Kernel-power form of light-cone marginal indistinguishability: `M.stepKernel π ^ t` restricted
to $\mathcal{N}_i^r$ depends only on the initial state and action on $\mathcal{N}_i^{t + r}$. -/
theorem NetworkedMDP.stepKernel_pow_map_restrictHop_eq_of_eq (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) (t r : ℕ) {s s' : ∀ m, S m} {a a' : ∀ m, A m}
    (hs : restrictHop M.graph i (t + r) s = restrictHop M.graph i (t + r) s')
    (ha : restrictHop M.graph i (t + r) a = restrictHop M.graph i (t + r) a') :
    ((M.stepKernel π ^ t) (s, a)).map
        (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r)) =
      ((M.stepKernel π ^ t) (s', a')).map
        (Prod.map (restrictHop M.graph i r) (restrictHop M.graph i r)) := by
  have heval : ∀ sa : (∀ m, S m) × (∀ m, A m),
      (M.stepKernel π ^ t) sa = (M.trajMeasureFrom π sa).map (fun ω ↦ ω t) := fun sa ↦ by
    rw [← M.trajKernel_map_eval π t, Kernel.map_apply _ (measurable_pi_apply t),
      M.trajKernel_apply]
  rw [heval, heval]
  exact M.trajMeasureFrom_map_restrictHop_eq_of_eq π i t r hs ha

/-- Light-cone single-agent marginal equality for all times `t ≤ κ` when initial states and actions
agree on $\mathcal{N}_i^\kappa$. -/
theorem NetworkedMDP.trajMeasureFrom_map_agent_eq_of_le (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) {κ t : ℕ} (ht : t ≤ κ)
    {s s' : ∀ m, S m} {a a' : ∀ m, A m}
    (hs : restrictHop M.graph i κ s = restrictHop M.graph i κ s')
    (ha : restrictHop M.graph i κ a = restrictHop M.graph i κ a') :
    (M.trajMeasureFrom π (s, a)).map (fun ω ↦ ((ω t).1 i, (ω t).2 i)) =
      (M.trajMeasureFrom π (s', a')).map (fun ω ↦ ((ω t).1 i, (ω t).2 i)) := by
  have hs_t : restrictHop M.graph i (t + 0) s = restrictHop M.graph i (t + 0) s' :=
    restrictHop_eq_of_le (by omega) hs
  have ha_t : restrictHop M.graph i (t + 0) a = restrictHop M.graph i (t + 0) a' :=
    restrictHop_eq_of_le (by omega) ha
  have hmarg := M.trajMeasureFrom_map_restrictHop_eq_of_eq π i t 0 hs_t ha_t
  let evalSelf : ((∀ j : hopNeighborhood M.graph i 0, S j) ×
      (∀ j : hopNeighborhood M.graph i 0, A j)) → S i × A i :=
    fun p ↦ (p.1 ⟨i, self_mem_hopNeighborhood M.graph i 0⟩,
      p.2 ⟨i, self_mem_hopNeighborhood M.graph i 0⟩)
  have hevalSelf : Measurable evalSelf :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)
  have hcomp : ∀ sa : (∀ m, S m) × (∀ m, A m),
      (M.trajMeasureFrom π sa).map (fun ω ↦ ((ω t).1 i, (ω t).2 i)) =
        (((M.trajMeasureFrom π sa).map fun ω ↦ ω t).map
          (Prod.map (restrictHop M.graph i 0) (restrictHop M.graph i 0))).map evalSelf := by
    intro sa
    rw [Measure.map_map hevalSelf (measurable_projHop M.graph i 0),
      Measure.map_map (hevalSelf.comp (measurable_projHop M.graph i 0)) (measurable_pi_apply t)]
    congr 1; ext ω
    · dsimp only [Function.comp_apply, evalSelf, Prod.map]; simp only [restrictHop_apply]
    · dsimp only [Function.comp_apply, evalSelf, Prod.map]; simp only [restrictHop_apply]
  rw [hcomp (s, a), hcomp (s', a'), hmarg]

/-- Equal stage-reward expectations at every time `t ≤ κ` whenever initial states and actions
agree on $\mathcal{N}_i^\kappa$. -/
theorem NetworkedMDP.integral_trajIndividualReward_eq_of_le (M : NetworkedMDP ι S O A)
    (π : LocalizedPolicy ι O A) (i : ι) {κ t : ℕ} (ht : t ≤ κ)
    {s s' : ∀ m, S m} {a a' : ∀ m, A m}
    (hs : restrictHop M.graph i κ s = restrictHop M.graph i κ s')
    (ha : restrictHop M.graph i κ a = restrictHop M.graph i κ a') :
    ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s, a) =
      ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s', a') := by
  let rew : S i × A i → ℝ := fun p ↦ M.stageReward i (M.obs i p.1) p.2
  have hrew : Measurable rew :=
    (M.measurable_stageReward i).comp
      (((M.measurable_obs i).comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun ω : ℕ → (∀ m, S m) × (∀ m, A m) ↦ ((ω t).1 i, (ω t).2 i)) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t)))
  have hrewrite : ∀ sa : (∀ m, S m) × (∀ m, A m),
      ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa =
        ∫ p, rew p ∂((M.trajMeasureFrom π sa).map fun ω ↦ ((ω t).1 i, (ω t).2 i)) := by
    intro sa
    rw [integral_map hpair.aemeasurable hrew.aestronglyMeasurable]
    simp only [NetworkedMDP.trajIndividualReward_apply, rew]
  rw [hrewrite (s, a), hrewrite (s', a'), M.trajMeasureFrom_map_agent_eq_of_le π i ht hs ha]

end NetworkedMDPQFunctions

/-! ### 4. Exponential Decay for Networked MDPs and DG Voltage Control -/

section ExponentialDecayTheorems

variable {ι : Type*} [Fintype ι] {S O A : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (O i)] [∀ i, MeasurableSpace (A i)]

private lemma bounded_of_oscillation {M : NetworkedMDP ι S O A} {rBar : ℝ}
    (hosc : ∀ i, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward i o a ∧ M.stageReward i o a ≤ m + rBar) :
    ∃ R : ℝ, ∀ j o a, |M.stageReward j o a| ≤ R := by
  choose mFn hmFn using hosc
  let R : ℝ := ∑ k : ι, max |mFn k| |mFn k + rBar|
  refine ⟨R, fun j o a ↦ ?_⟩
  have hlo := (hmFn j o a).1
  have hhi := (hmFn j o a).2
  have h1 : -max |mFn j| |mFn j + rBar| ≤ M.stageReward j o a := by
    linarith [neg_abs_le (mFn j), le_max_left |mFn j| |mFn j + rBar|]
  have h2 : M.stageReward j o a ≤ max |mFn j| |mFn j + rBar| := by
    linarith [le_abs_self (mFn j + rBar), le_max_right |mFn j| |mFn j + rBar|]
  have hjabs : |M.stageReward j o a| ≤ max |mFn j| |mFn j + rBar| := abs_le.mpr ⟨h1, h2⟩
  exact hjabs.trans (Finset.single_le_sum (f := fun k : ι ↦ max |mFn k| |mFn k + rBar|)
    (fun k _ ↦ le_max_of_le_left (abs_nonneg _)) (Finset.mem_univ j))

/-- General belief-lifting theorem: if a bounded measurable state-action Q-function family
`qState` satisfies $(c, \rho)$-exponential decay, then integrating over any local initial belief
kernel family `β₀` preserves $(c, \rho)$-exponential decay without loss of constant. -/
theorem hasExponentialDecay_piIntegral_of_hasExponentialDecay
    {G : SimpleGraph ι} {c ρ B : ℝ}
    {qState : ∀ _i : ι, (∀ j, S j) → (∀ j, A j) → ℝ}
    (hdecay : HasExponentialDecay G c ρ qState)
    (hqMeas : ∀ i, Measurable (Function.uncurry (qState i)))
    (hqBdd : ∀ i s a, |qState i s a| ≤ B)
    (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)] :
    HasExponentialDecay G c ρ
      (fun i (o : ∀ j, O j) (a : ∀ j, A j) ↦
        ∫ s, qState i s a ∂Measure.pi (fun j ↦ β₀ j (o j))) := by
  rw [hasExponentialDecay_iff_restrictHop_eq]
  intro i κ o o' a a' ho ha
  let μ := Measure.pi (fun j ↦ β₀ j (o j))
  let μ' := Measure.pi (fun j ↦ β₀ j (o' j))
  let μLoc := Measure.pi (fun j : hopNeighborhood G i κ ↦ β₀ j.1 (o j.1))
  let μRem := Measure.pi (fun j : hopComplement G i κ ↦ β₀ j.1 (o j.1))
  let μRem' := Measure.pi (fun j : hopComplement G i κ ↦ β₀ j.1 (o' j.1))
  have hpi_eq : ∀ (ν : ∀ j, Measure (S j)) [∀ j, IsProbabilityMeasure (ν j)],
      Measure.pi ν = (Measure.pi (fun j : hopNeighborhood G i κ ↦ ν j.1) |>.prod
        (Measure.pi fun j : hopComplement G i κ ↦ ν j.1)).map
          (fun p ↦ mergeHop G i κ p.1 p.2) := by
    intro ν _
    refine Measure.pi_eq fun E hE ↦ ?_
    rw [Measure.map_apply (measurable_mergeHop G i κ) (MeasurableSet.univ_pi hE)]
    have hpre : (fun p : (∀ j : hopNeighborhood G i κ, S j) ×
        (∀ j : hopComplement G i κ, S j) ↦ mergeHop G i κ p.1 p.2) ⁻¹' Set.univ.pi E =
        Set.univ.pi (fun j : hopNeighborhood G i κ ↦ E j.1) ×ˢ
          Set.univ.pi (fun j : hopComplement G i κ ↦ E j.1) := by
      ext p; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro hp
        exact ⟨fun ⟨j, hj⟩ ↦ by simpa [hj] using hp j,
          fun ⟨j, hj⟩ ↦ by simpa [hj] using hp j⟩
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j ∈ hopNeighborhood G i κ
        · simpa [hj] using h1 ⟨j, hj⟩
        · have hjc : j ∈ hopComplement G i κ := mem_hopComplement_iff_notMem.mpr hj
          simpa [hjc] using h2 ⟨j, hjc⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hprod_eq : (∏ j : ι, ν j (E j)) =
        (∏ j ∈ hopNeighborhood G i κ, ν j (E j)) *
          (∏ j ∈ hopComplement G i κ, ν j (E j)) := by
      classical
      rw [← Finset.prod_union (disjoint_hopNeighborhood_hopComplement G i κ),
        hopNeighborhood_union_hopComplement]
    rw [hprod_eq]
    congr 1
    · rw [Finset.prod_coe_sort (hopNeighborhood G i κ) (fun j ↦ ν j (E j))]
    · rw [Finset.prod_coe_sort (hopComplement G i κ) (fun j ↦ ν j (E j))]
  have hμLoc_eq : Measure.pi (fun j : hopNeighborhood G i κ ↦ β₀ j.1 (o' j.1)) = μLoc := by
    congr 1; ext j
    have hoj : o' j.1 = o j.1 := by simpa using (congrFun ho j).symm
    rw [hoj]
  have hμ : μ = (μLoc.prod μRem).map (fun p ↦ mergeHop G i κ p.1 p.2) := hpi_eq _
  have hμ' : μ' = (μLoc.prod μRem').map (fun p ↦ mergeHop G i κ p.1 p.2) := by
    dsimp only [μ']; rw [hpi_eq (fun j ↦ β₀ j (o' j)), hμLoc_eq]
  have ha_eq : a = mergeHop G i κ (restrictHop G i κ a) (restrictHopComplement G i κ a) :=
    (mergeHop_restrict_self G i κ a).symm
  have ha'_eq : a' = mergeHop G i κ (restrictHop G i κ a) (restrictHopComplement G i κ a') := by
    rw [ha]; exact (mergeHop_restrict_self G i κ a').symm
  let f : (∀ j : hopNeighborhood G i κ, S j) → (∀ j : hopComplement G i κ, S j) → ℝ :=
    fun sLoc sRem ↦ qState i (mergeHop G i κ sLoc sRem) a
  let f' : (∀ j : hopNeighborhood G i κ, S j) → (∀ j : hopComplement G i κ, S j) → ℝ :=
    fun sLoc sRem' ↦ qState i (mergeHop G i κ sLoc sRem') a'
  have hf_meas : Measurable (Function.uncurry f) :=
    (hqMeas i).comp ((measurable_mergeHop G i κ).prodMk measurable_const)
  have hf'_meas : Measurable (Function.uncurry f') :=
    (hqMeas i).comp ((measurable_mergeHop G i κ).prodMk measurable_const)
  have hf_int : Integrable (Function.uncurry f) (μLoc.prod μRem) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hqBdd i _ a)
  have hf'_int : Integrable (Function.uncurry f') (μLoc.prod μRem') :=
    Integrable.of_bound hf'_meas.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hqBdd i _ a')
  have hmap1 : ∫ s, qState i s a ∂μ = ∫ sLoc, ∫ sRem, f sLoc sRem ∂μRem ∂μLoc := by
    have hq_s : Measurable (fun s ↦ qState i s a) :=
      (hqMeas i).comp (measurable_id.prodMk measurable_const)
    have h1 : ∫ s, qState i s a ∂μ = ∫ p, f p.1 p.2 ∂(μLoc.prod μRem) := by
      rw [hμ, integral_map (measurable_mergeHop G i κ).aemeasurable hq_s.aestronglyMeasurable]
    exact h1.trans (integral_prod _ hf_int)
  have hmap2 : ∫ s, qState i s a' ∂μ' = ∫ sLoc, ∫ sRem', f' sLoc sRem' ∂μRem' ∂μLoc := by
    have hq_s' : Measurable (fun s ↦ qState i s a') :=
      (hqMeas i).comp (measurable_id.prodMk measurable_const)
    have h2 : ∫ s, qState i s a' ∂μ' = ∫ p, f' p.1 p.2 ∂(μLoc.prod μRem') := by
      rw [hμ', integral_map (measurable_mergeHop G i κ).aemeasurable hq_s'.aestronglyMeasurable]
    exact h2.trans (integral_prod _ hf'_int)
  rw [hmap1, hmap2]
  have hint1 : Integrable (fun sLoc ↦ ∫ sRem, f sLoc sRem ∂μRem) μLoc := hf_int.integral_prod_left
  have hint2 : Integrable (fun sLoc ↦ ∫ sRem', f' sLoc sRem' ∂μRem') μLoc :=
    hf'_int.integral_prod_left
  rw [← integral_sub hint1 hint2]
  have hpoint : ∀ sLoc, |(∫ sRem, f sLoc sRem ∂μRem) - (∫ sRem', f' sLoc sRem' ∂μRem')| ≤
      c * ρ ^ (κ + 1) := by
    intro sLoc
    have h1_int : Integrable (fun q : (∀ j : hopComplement G i κ, S j) ×
        (∀ j : hopComplement G i κ, S j) ↦ f sLoc q.1) (μRem.prod μRem') :=
      Integrable.of_bound
        ((hf_meas.comp (measurable_const.prodMk measurable_id)).comp
          measurable_fst).aestronglyMeasurable B
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hqBdd i _ a)
    have h2_int : Integrable (fun q : (∀ j : hopComplement G i κ, S j) ×
        (∀ j : hopComplement G i κ, S j) ↦ f' sLoc q.2) (μRem.prod μRem') :=
      Integrable.of_bound
        ((hf'_meas.comp (measurable_const.prodMk measurable_id)).comp
          measurable_snd).aestronglyMeasurable B
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hqBdd i _ a')
    have hf1 : ∫ sRem, f sLoc sRem ∂μRem =
        ∫ q, f sLoc q.1 ∂(μRem.prod μRem') := by
      rw [integral_prod (fun q : _ × _ ↦ f sLoc q.1) h1_int]
      simp [integral_const]
    have hf2 : ∫ sRem', f' sLoc sRem' ∂μRem' =
        ∫ q, f' sLoc q.2 ∂(μRem.prod μRem') := by
      rw [integral_prod_symm (fun q : _ × _ ↦ f' sLoc q.2) h2_int]
      simp [integral_const]
    have hdiff_eq : (∫ sRem, f sLoc sRem ∂μRem) - (∫ sRem', f' sLoc sRem' ∂μRem') =
        ∫ q, (f sLoc q.1 - f' sLoc q.2) ∂(μRem.prod μRem') := by
      rw [hf1, hf2, ← integral_sub h1_int h2_int]
    rw [hdiff_eq]
    calc |∫ q, (f sLoc q.1 - f' sLoc q.2) ∂(μRem.prod μRem')|
        ≤ ∫ q, |f sLoc q.1 - f' sLoc q.2| ∂(μRem.prod μRem') := abs_integral_le_integral_abs
      _ ≤ ∫ _, c * ρ ^ (κ + 1) ∂(μRem.prod μRem') := by
          refine integral_mono (h1_int.sub h2_int).abs (integrable_const _) fun q ↦ ?_
          dsimp only [f, f']
          rw [ha_eq, ha'_eq]
          exact hdecay i κ sLoc q.1 q.2 (restrictHop G i κ a) (restrictHopComplement G i κ a)
            (restrictHopComplement G i κ a')
      _ = c * ρ ^ (κ + 1) := by simp
  calc |∫ sLoc, ((∫ sRem, f sLoc sRem ∂μRem) - (∫ sRem', f' sLoc sRem' ∂μRem')) ∂μLoc|
      ≤ ∫ sLoc, |(∫ sRem, f sLoc sRem ∂μRem) - (∫ sRem', f' sLoc sRem' ∂μRem')| ∂μLoc :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, c * ρ ^ (κ + 1) ∂μLoc :=
        integral_mono (hint1.sub hint2).abs (integrable_const _) hpoint
    _ = c * ρ ^ (κ + 1) := by simp

/-- Sharp exponential decay theorem for state-action Q-functions of a `NetworkedMDP`: whenever
every agent's stage reward $r_i$ takes values in an interval $[m_i, m_i + \overline{r}]$ of width
at most $\overline{r}$, `M.stateIndividualQ π` satisfies
$(\frac{\overline{r}}{1 - \gamma}, \gamma)$-exponential decay. -/
theorem NetworkedMDP.hasExponentialDecay_stateIndividualQ_of_oscillation_le
    (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hosc : ∀ i, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward i o a ∧ M.stageReward i o a ≤ m + rBar) :
    HasExponentialDecay M.graph (rBar / (1 - M.discount)) M.discount (M.stateIndividualQ π) := by
  rw [hasExponentialDecay_iff_restrictHop_eq]
  intro i κ s s' a a' hs ha
  obtain ⟨R, hR⟩ := bounded_of_oscillation hosc
  choose mFn hmFn using hosc
  have hrBar : 0 ≤ rBar := by
    have h := hmFn i (M.obs i (s i)) (a i)
    linarith
  have hint_rew : ∀ sa t, Integrable (M.trajIndividualReward i t) (M.trajMeasureFrom π sa) :=
    fun sa t ↦ Integrable.of_bound (M.measurable_trajIndividualReward i t).aestronglyMeasurable
      (max R 0) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, M.trajIndividualReward_apply]
        exact (hR i _ _).trans (le_max_left R 0))
  have hrew_abs : ∀ sa t,
      |∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa| ≤ max R 0 := fun sa t ↦ by
    calc |∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa|
        ≤ ∫ ω, |M.trajIndividualReward i t ω| ∂M.trajMeasureFrom π sa :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, max R 0 ∂M.trajMeasureFrom π sa :=
          integral_mono (hint_rew sa t).abs (integrable_const _) fun ω ↦ by
            rw [M.trajIndividualReward_apply]; exact (hR i _ _).trans (le_max_left R 0)
      _ = max R 0 := by simp
  have hsum_sa : ∀ sa, Summable (fun t : ℕ ↦
      M.discount ^ t * ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa) := fun sa ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one).mul_left (max R 0))
      fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hrew_abs sa t) (pow_nonneg M.discount_nonneg t)
  have hdiff_tsum : M.stateIndividualQ π i s a - M.stateIndividualQ π i s' a' =
      ∑' t : ℕ, M.discount ^ t *
        ((∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s, a)) -
          (∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s', a'))) := by
    rw [M.stateIndividualQ_eq_tsum π hR, M.stateIndividualQ_eq_tsum π hR,
      ← (hsum_sa (s, a)).tsum_sub (hsum_sa (s', a'))]
    congr 1 with t; ring
  let d : ℕ → ℝ := fun t ↦
    M.discount ^ t * ((∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s, a)) -
      (∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s', a')))
  have hd_zero : ∀ t ≤ κ, d t = 0 := fun t ht ↦ by
    simp only [d, M.integral_trajIndividualReward_eq_of_le π i ht hs ha, sub_self, mul_zero]
  have hstep_osc : ∀ t, |(∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s, a)) -
      (∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π (s', a'))| ≤ rBar := fun t ↦ by
    have hlo : ∀ sa, mFn i ≤ ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa :=
      fun sa ↦ by
      calc mFn i = ∫ _, mFn i ∂M.trajMeasureFrom π sa := by simp
        _ ≤ ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa :=
            integral_mono (integrable_const _) (hint_rew sa t) fun ω ↦ by
              rw [M.trajIndividualReward_apply]; exact (hmFn i _ _).1
    have hhi : ∀ sa, ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa ≤ mFn i + rBar :=
      fun sa ↦ by
      calc ∫ ω, M.trajIndividualReward i t ω ∂M.trajMeasureFrom π sa
          ≤ ∫ _, (mFn i + rBar) ∂M.trajMeasureFrom π sa :=
            integral_mono (hint_rew sa t) (integrable_const _) fun ω ↦ by
              rw [M.trajIndividualReward_apply]; exact (hmFn i _ _).2
        _ = mFn i + rBar := by simp
    exact abs_le.mpr
      ⟨by linarith [hlo (s, a), hhi (s', a')], by linarith [hhi (s, a), hlo (s', a')]⟩
  have htail_sum : Summable (fun k : ℕ ↦ d (k + (κ + 1))) := by
    have hgeom := (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one).mul_left
      (rBar * M.discount ^ (κ + 1))
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [Real.norm_eq_abs]
    calc |d (k + (κ + 1))|
        = M.discount ^ (k + (κ + 1)) *
            |(∫ ω, M.trajIndividualReward i (k + (κ + 1)) ω ∂M.trajMeasureFrom π (s, a)) -
              (∫ ω, M.trajIndividualReward i (k + (κ + 1)) ω ∂M.trajMeasureFrom π (s', a'))| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg _)]
      _ ≤ M.discount ^ (k + (κ + 1)) * rBar :=
          mul_le_mul_of_nonneg_left (hstep_osc _) (pow_nonneg M.discount_nonneg _)
      _ = (rBar * M.discount ^ (κ + 1)) * M.discount ^ k := by
          rw [pow_add]; ring
  have hd_sum : Summable d := (summable_nat_add_iff (κ + 1)).mp htail_sum
  have hsplit := hd_sum.sum_add_tsum_nat_add (κ + 1)
  have hprefix_zero : ∑ t ∈ Finset.range (κ + 1), d t = 0 :=
    Finset.sum_eq_zero fun t ht ↦ hd_zero t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  rw [hprefix_zero, zero_add] at hsplit
  have htsum_eq : ∑' t : ℕ, d t = ∑' k : ℕ, d (k + (κ + 1)) := hsplit.symm
  have hgeom_sum : HasSum (fun k : ℕ ↦ (rBar * M.discount ^ (κ + 1)) * M.discount ^ k)
      ((rBar / (1 - M.discount)) * M.discount ^ (κ + 1)) := by
    have h := (hasSum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one).mul_left
      (rBar * M.discount ^ (κ + 1))
    convert h using 1
    ring
  rw [hdiff_tsum]
  change |∑' t : ℕ, d t| ≤ _
  rw [htsum_eq]
  calc |∑' k : ℕ, d (k + (κ + 1))|
      = ‖∑' k : ℕ, d (k + (κ + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖d (k + (κ + 1))‖ := norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' k : ℕ, (rBar * M.discount ^ (κ + 1)) * M.discount ^ k := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) htail_sum.norm hgeom_sum.summable
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg _)]
        calc M.discount ^ (k + (κ + 1)) *
              |(∫ ω, M.trajIndividualReward i (k + (κ + 1)) ω ∂M.trajMeasureFrom π (s, a)) -
                (∫ ω, M.trajIndividualReward i (k + (κ + 1)) ω ∂M.trajMeasureFrom π (s', a'))|
            ≤ M.discount ^ (k + (κ + 1)) * rBar :=
              mul_le_mul_of_nonneg_left (hstep_osc _) (pow_nonneg M.discount_nonneg _)
          _ = (rBar * M.discount ^ (κ + 1)) * M.discount ^ k := by rw [pow_add]; ring
    _ = (rBar / (1 - M.discount)) * M.discount ^ (κ + 1) := hgeom_sum.tsum_eq

/-- Sharp exponential decay theorem for observation-action Q-functions of a `NetworkedMDP` under
any local initial belief kernel family `β₀`. -/
theorem NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_oscillation_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hosc : ∀ i, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward i o a ∧ M.stageReward i o a ≤ m + rBar) :
    HasExponentialDecay M.graph (rBar / (1 - M.discount)) M.discount (M.obsIndividualQ β₀ π) := by
  obtain ⟨R, hR⟩ := bounded_of_oscillation hosc
  exact hasExponentialDecay_piIntegral_of_hasExponentialDecay
    (M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π hosc)
    (M.measurable_uncurry_stateIndividualQ π)
    (M.abs_stateIndividualQ_le π hR) β₀

/-- Nonnegative bounded-reward exponential decay for state-action Q-functions: if
$0 \le r_i(o_i, a_i) \le \overline{r}$ for all $i, o_i, a_i$, then `M.stateIndividualQ π`
satisfies $(\frac{\overline{r}}{1 - \gamma}, \gamma)$-exponential decay. -/
theorem NetworkedMDP.hasExponentialDecay_of_nonneg_and_le
    (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hnonneg : ∀ i o a, 0 ≤ M.stageReward i o a)
    (hle : ∀ i o a, M.stageReward i o a ≤ rBar) :
    HasExponentialDecay M.graph (rBar / (1 - M.discount)) M.discount (M.stateIndividualQ π) :=
  M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π fun i ↦
    ⟨0, fun o a ↦ ⟨hnonneg i o a, by simpa using hle i o a⟩⟩

/-- Nonnegative bounded-reward exponential decay for observation-action Q-functions under any local
initial belief kernel family `β₀`. -/
theorem NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_nonneg_and_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hnonneg : ∀ i o a, 0 ≤ M.stageReward i o a)
    (hle : ∀ i o a, M.stageReward i o a ≤ rBar) :
    HasExponentialDecay M.graph (rBar / (1 - M.discount)) M.discount (M.obsIndividualQ β₀ π) :=
  M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π fun i ↦
    ⟨0, fun o a ↦ ⟨hnonneg i o a, by simpa using hle i o a⟩⟩

/-- Symmetric bounded-reward exponential decay for state-action Q-functions: if
$|r_i(o_i, a_i)| \le \overline{r}$, then `M.stateIndividualQ π` satisfies
$(\frac{2 \overline{r}}{1 - \gamma}, \gamma)$-exponential decay. -/
theorem NetworkedMDP.hasExponentialDecay_of_abs_le
    (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (habs : ∀ i o a, |M.stageReward i o a| ≤ rBar) :
    HasExponentialDecay M.graph (2 * rBar / (1 - M.discount)) M.discount
      (M.stateIndividualQ π) :=
  M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π fun i ↦
    ⟨-rBar, fun o a ↦ ⟨(abs_le.mp (habs i o a)).1, by linarith [(abs_le.mp (habs i o a)).2]⟩⟩

/-- Symmetric bounded-reward exponential decay for observation-action Q-functions under any local
initial belief kernel family `β₀`. -/
theorem NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_abs_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (habs : ∀ i o a, |M.stageReward i o a| ≤ rBar) :
    HasExponentialDecay M.graph (2 * rBar / (1 - M.discount)) M.discount
      (M.obsIndividualQ β₀ π) :=
  M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π fun i ↦
    ⟨-rBar, fun o a ↦ ⟨(abs_le.mp (habs i o a)).1, by linarith [(abs_le.mp (habs i o a)).2]⟩⟩

/-- Truncated state-action Q-function error bound for any `NetworkedMDP` with nonnegative rewards
bounded by `rBar`. -/
theorem NetworkedMDP.abs_stateIndividualQ_sub_truncatedQ_le_of_nonneg_and_le
    (M : NetworkedMDP ι S O A) (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hnonneg : ∀ i o a, 0 ≤ M.stageReward i o a)
    (hle : ∀ i o a, M.stageReward i o a ≤ rBar)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement M.graph i κ, S j) ×
        (∀ j : hopComplement M.graph i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    (i : ι) (κ : ℕ) (s : ∀ j, S j) (a : ∀ j, A j) :
    |M.stateIndividualQ π i s a -
        truncatedQ M.graph i κ (μRem i κ) (M.stateIndividualQ π i)
          (restrictHop M.graph i κ s) (restrictHop M.graph i κ a)| ≤
      (rBar / (1 - M.discount)) * M.discount ^ (κ + 1) :=
  abs_sub_truncatedQ_restrictHop_le_of_measurable
    (M.hasExponentialDecay_of_nonneg_and_le π hnonneg hle)
    μRem (M.measurable_uncurry_stateIndividualQ π i) κ s a

/-- Truncated observation-action Q-function error bound for any `NetworkedMDP` under reward
oscillation at most `rBar`. -/
theorem NetworkedMDP.abs_obsIndividualQ_sub_truncatedQ_le_of_oscillation_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hosc : ∀ i, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward i o a ∧ M.stageReward i o a ≤ m + rBar)
    (μRem : ∀ i : ι, ∀ κ : ℕ,
      Measure ((∀ j : hopComplement M.graph i κ, O j) ×
        (∀ j : hopComplement M.graph i κ, A j)))
    [∀ i κ, IsProbabilityMeasure (μRem i κ)]
    (i : ι) (κ : ℕ) (o : ∀ j, O j) (a : ∀ j, A j) :
    |M.obsIndividualQ β₀ π i o a -
        truncatedQ M.graph i κ (μRem i κ) (M.obsIndividualQ β₀ π i)
          (restrictHop M.graph i κ o) (restrictHop M.graph i κ a)| ≤
      (rBar / (1 - M.discount)) * M.discount ^ (κ + 1) :=
  abs_sub_truncatedQ_restrictHop_le_of_measurable
    (M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π hosc)
    μRem (M.measurable_uncurry_obsIndividualQ β₀ π i) κ o a

/-- Neighbor-critic guidance approximation error for any `NetworkedMDP` under reward oscillation at
most `rBar`. -/
theorem NetworkedMDP.abs_sum_obsIndividualQ_sub_neighborCriticSum_le_of_oscillation_le
    (M : NetworkedMDP ι S O A) (β₀ : ∀ i, Kernel (O i) (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι O A) {rBar : ℝ}
    (hosc : ∀ i, ∃ m : ℝ, ∀ o a, m ≤ M.stageReward i o a ∧ M.stageReward i o a ≤ m + rBar)
    (μRem : ∀ j : ι, ∀ κ : ℕ,
      Measure ((∀ m : hopComplement M.graph j κ, O m) ×
        (∀ m : hopComplement M.graph j κ, A m)))
    [∀ j κ, IsProbabilityMeasure (μRem j κ)]
    (i : ι) (κ : ℕ) (o : ∀ m, O m) (a : ∀ m, A m) :
    |(∑ j ∈ hopNeighborhood M.graph i κ, M.obsIndividualQ β₀ π j o a) -
        neighborCriticSum M.graph i κ
          (fun j ↦ truncatedQ M.graph j κ (μRem j κ) (M.obsIndividualQ β₀ π j)) o a| ≤
      ((hopNeighborhood M.graph i κ).card : ℝ) *
        ((rBar / (1 - M.discount)) * M.discount ^ (κ + 1)) :=
  abs_sum_sub_neighborCriticSum_truncatedQ_le
    (M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π hosc)
    μRem (M.measurable_uncurry_obsIndividualQ β₀ π) i κ o a

/-- Exact oscillation bound $-10 \le \mathrm{dgStageReward}(o, a) \le -10 + 201 / 20$ for the
inverter-based DG voltage-control reward. -/
theorem dgStageReward_oscillation_le (o : DGObservation) (a : ℝ) :
    (-10 : ℝ) ≤ dgStageReward o a ∧ dgStageReward o a ≤ (-10 : ℝ) + 201 / 20 := by
  rw [dgStageReward_def]
  refine ⟨neg_ten_le_dgVoltageReward _, ?_⟩
  exact (dgVoltageReward_le_one_twentieth _).trans (by norm_num)

/-- Tight $(\frac{201 / 20}{1 - \gamma}, \gamma)$-exponential decay of state-action Q-functions for
every `NetworkedMDP` whose local stage rewards are `dgStageReward`. -/
theorem NetworkedMDP.hasExponentialDecay_stateIndividualQ_of_dgStageReward
    (M : NetworkedMDP ι S (fun _ ↦ DGObservation) (fun _ ↦ ℝ))
    (hrew : ∀ i o a, M.stageReward i o a = dgStageReward o a)
    (π : LocalizedPolicy ι (fun _ ↦ DGObservation) (fun _ ↦ ℝ)) :
    HasExponentialDecay M.graph ((201 / 20 : ℝ) / (1 - M.discount)) M.discount
      (M.stateIndividualQ π) :=
  M.hasExponentialDecay_stateIndividualQ_of_oscillation_le π fun i ↦
    ⟨-10, fun o a ↦ by simpa only [hrew i o a] using dgStageReward_oscillation_le o a⟩

/-- Tight $(\frac{201 / 20}{1 - \gamma}, \gamma)$-exponential decay of observation-action
Q-functions for every `NetworkedMDP` whose local stage rewards are `dgStageReward` under any local
belief kernel family `β₀`. -/
theorem NetworkedMDP.hasExponentialDecay_obsIndividualQ_of_dgStageReward
    (M : NetworkedMDP ι S (fun _ ↦ DGObservation) (fun _ ↦ ℝ))
    (hrew : ∀ i o a, M.stageReward i o a = dgStageReward o a)
    (β₀ : ∀ i, Kernel DGObservation (S i)) [∀ i, IsMarkovKernel (β₀ i)]
    (π : LocalizedPolicy ι (fun _ ↦ DGObservation) (fun _ ↦ ℝ)) :
    HasExponentialDecay M.graph ((201 / 20 : ℝ) / (1 - M.discount)) M.discount
      (M.obsIndividualQ β₀ π) :=
  M.hasExponentialDecay_obsIndividualQ_of_oscillation_le β₀ π fun i ↦
    ⟨-10, fun o a ↦ by simpa only [hrew i o a] using dgStageReward_oscillation_le o a⟩

/-- Every `dgVoltageControlMDP` instance satisfies $(\frac{201 / 20}{1 - \gamma}, \gamma)$
exponential decay of its state-action individual Q-functions. -/
theorem dgVoltageControlMDP_hasExponentialDecay (G : SimpleGraph ι)
    (obs : ∀ i, S i → DGObservation) (hobs : ∀ i, Measurable (obs i))
    (localTrans : ∀ i, Kernel ((∀ j : hopNeighborhood G i 1, S j) × ℝ) (S i))
    [∀ i, IsMarkovKernel (localTrans i)] (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : LocalizedPolicy ι (fun _ ↦ DGObservation) (fun _ ↦ ℝ)) :
    HasExponentialDecay G ((201 / 20 : ℝ) / (1 - γ)) γ
      ((dgVoltageControlMDP G S obs hobs localTrans γ hγ₀ hγ₁).stateIndividualQ π) :=
  (dgVoltageControlMDP G S obs hobs localTrans γ hγ₀ hγ₁)
    |>.hasExponentialDecay_stateIndividualQ_of_dgStageReward (fun _ _ _ ↦ rfl) π

/-- Every `canonicalDGVoltageMDP` instance satisfies $(\frac{201 / 20}{1 - \gamma}, \gamma)$
exponential decay of its individual Q-functions. -/
theorem canonicalDGVoltageMDP_hasExponentialDecay (G : SimpleGraph ι)
    (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : LocalizedPolicy ι (fun _ ↦ DGObservation) (fun _ ↦ ℝ)) :
    HasExponentialDecay G ((201 / 20 : ℝ) / (1 - γ)) γ
      ((canonicalDGVoltageMDP G γ hγ₀ hγ₁).stateIndividualQ π) :=
  (canonicalDGVoltageMDP G γ hγ₀ hγ₁)
    |>.hasExponentialDecay_stateIndividualQ_of_dgStageReward (fun _ _ _ ↦ rfl) π

end ExponentialDecayTheorems

end Papers.arxiv_2312_04371
