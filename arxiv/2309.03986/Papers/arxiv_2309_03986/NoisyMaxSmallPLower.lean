module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.NoisyMaxLower

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-Query Transcript-TV Bounds and Tight Small-$p$ $\mathsf{MAX}$ Lower Bound

This module formalizes multi-query transcript total-variation bounds for `QueryTree` and
`RandSeqPolicy` together with the tight $(n - 1)(1 - 2\delta)$ small-$p$ $\mathsf{MAX}$ converse
from Section 5 of Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang,
*"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), under
standard Lean axioms.

## Main declarations

- **Multi-query transcript-TV & Le Cam bounds**:
  - `QueryTree.sumTV`, `QueryTree.sumTV_def`, `QueryTree.sumTV_le_one`,
    `QueryTree.sumTV_le_sum_expectedQueryCount`,
    `QueryTree.one_sub_errorProb_le_sum_expectedQueryCount`.
  - `RandSeqPolicy.one_sub_errorProb_le_sum_ennrealExpectedQueryCount`,
    `RandSeqPolicy.one_sub_errorProb_le_sum_expectedQueryCount`.
- **Flip perturbation & tight small-$p$ $\Omega(n)$ lower bound**:
  - `maxFlipSeq`, `maxFlipSeq_def`, `injective_maxFlipSeq`, `strictMaxIndex_maxFlipSeq`,
    `maxIndex_maxFlipSeq`, `maxQueryEnv_maxFlipSeq_eq_of_not_mem`,
    `maxQueryEnv_maxFlipSeq_eq_of_not_directed`.
  - `RandSeqPolicy.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound`,
    `RandSeqPolicy.noisyMax_small_p_expectedTotalQueries_lower_bound`,
    `QueryTree.noisyMax_small_p_expectedTotalQueries_lower_bound`.

## Source correspondence

- `journal_paper.tex`:
  - Section 5 (lines 699 and 707): $(n - 1)(1 - 2\delta)$ small-$p$
    lower bound via disjoint directed flip filters.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Part B: Multi-Query Transcript-TV Bounds and Small-$p$ $\mathsf{MAX}$ Converse -/

private lemma smallP_maxQueryEnv_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → ℝ) (q : Fin n × Fin n) : maxQueryEnv p x q ∈ Set.Icc 0 1 := by
  rw [maxQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

/-- Explicit transcript total-variation distance
$\frac{1}{2}\sum_{\omega} |T.\mathrm{prob}\ \nu\ \omega - T.\mathrm{prob}\ \mu\ \omega|$
matching `QueryTree.transcriptTV` (exposed here with `_def`/`_leaf`/`_node` APIs). -/
noncomputable def QueryTree.sumTV {Q α : Type*} (T : QueryTree Q α) (ν μ : Q → ℝ) : ℝ :=
  (1 / 2) * ∑ ω : T.Transcript, |T.prob ν ω - T.prob μ ω|

theorem QueryTree.sumTV_def {Q α : Type*} (T : QueryTree Q α) (ν μ : Q → ℝ) :
    T.sumTV ν μ = (1 / 2) * ∑ ω : T.Transcript, |T.prob ν ω - T.prob μ ω| := (rfl)

theorem QueryTree.sumTV_le_one {Q α : Type*} (T : QueryTree Q α)
    {ν μ : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hμ : ∀ q, μ q ∈ Set.Icc 0 1) :
    T.sumTV ν μ ≤ 1 := by
  rw [QueryTree.sumTV_def]
  have hpt : ∀ ω : T.Transcript, |T.prob ν ω - T.prob μ ω| ≤ T.prob ν ω + T.prob μ ω := fun ω ↦
    (abs_sub _ _).trans (by rw [abs_of_nonneg (T.prob_nonneg hν ω),
      abs_of_nonneg (T.prob_nonneg hμ ω)])
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦ hpt ω
  rw [Finset.sum_add_distrib, T.sum_prob_eq_one ν, T.sum_prob_eq_one μ] at hsum
  linarith

/-- Multi-query total-variation bound for `QueryTree`: if two query environments
$\nu, \mu : Q \to [0, 1]$ agree on all queries $q \notin S$, then
$$\mathrm{sumTV}(T, \nu, \mu) \le \sum_{q \in S} \mathbb{E}_\nu^T[M_q].$$ -/
theorem QueryTree.sumTV_le_sum_expectedQueryCount {Q α : Type*} [DecidableEq Q]
    (T : QueryTree Q α) {S : Finset Q} {ν μ : Q → ℝ}
    (hν : ∀ q, ν q ∈ Set.Icc 0 1) (hμ : ∀ q, μ q ∈ Set.Icc 0 1)
    (h_other : ∀ q : Q, q ∉ S → ν q = μ q) :
    T.sumTV ν μ ≤ ∑ q ∈ S, T.expectedQueryCount ν q := by
  induction T with
  | leaf out =>
    rw [QueryTree.sumTV_def, QueryTree.sum_transcript_leaf]
    have hp1 : (QueryTree.leaf out).prob ν (() : (QueryTree.leaf out).Transcript) = 1 :=
      QueryTree.prob_leaf _ _ _
    have hp2 : (QueryTree.leaf out).prob μ (() : (QueryTree.leaf out).Transcript) = 1 :=
      QueryTree.prob_leaf _ _ _
    change 1 / 2 * |(QueryTree.leaf out).prob ν (() : (QueryTree.leaf out).Transcript) -
        (QueryTree.leaf out).prob μ (() : (QueryTree.leaf out).Transcript)| ≤
      ∑ q ∈ S, (QueryTree.leaf out).expectedQueryCount ν q
    rw [hp1, hp2]
    simp [QueryTree.expectedQueryCount_leaf]
  | node q₀ onFalse onTrue ihF ihT =>
    simp_rw [QueryTree.expectedQueryCount_node, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases hq : q₀ ∈ S
    · have htv1 := (QueryTree.node q₀ onFalse onTrue).sumTV_le_one hν hμ
      have hhit : (∑ q ∈ S, if q₀ = q then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq]; simp [hq]
      have hF_nn : 0 ≤ (1 - ν q₀) * ∑ q ∈ S, onFalse.expectedQueryCount ν q :=
        mul_nonneg (sub_nonneg.mpr (hν q₀).right)
          (Finset.sum_nonneg fun q _ ↦ onFalse.expectedQueryCount_nonneg hν q)
      have hT_nn : 0 ≤ ν q₀ * ∑ q ∈ S, onTrue.expectedQueryCount ν q :=
        mul_nonneg (hν q₀).left
          (Finset.sum_nonneg fun q _ ↦ onTrue.expectedQueryCount_nonneg hν q)
      linarith
    · have hhit : (∑ q ∈ S, if q₀ = q then (1 : ℝ) else 0) = 0 := by
        rw [Finset.sum_ite_eq]; simp [hq]
      have hq₀_eq : ν q₀ = μ q₀ := h_other q₀ hq
      have h1_nn : 0 ≤ 1 - ν q₀ := sub_nonneg.mpr (hν q₀).right
      have h0_nn : 0 ≤ ν q₀ := (hν q₀).left
      have htv_eq :
          (QueryTree.node q₀ onFalse onTrue).sumTV ν μ =
            (1 - ν q₀) * onFalse.sumTV ν μ + ν q₀ * onTrue.sumTV ν μ := by
        simp only [QueryTree.sumTV_def, QueryTree.sum_transcript_node]
        have hL :
            ∑ ω : onFalse.Transcript,
                |(QueryTree.node q₀ onFalse onTrue).prob ν (Sum.inl ω) -
                  (QueryTree.node q₀ onFalse onTrue).prob μ (Sum.inl ω)| =
              (1 - ν q₀) * ∑ ω : onFalse.Transcript,
                |onFalse.prob ν ω - onFalse.prob μ ω| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [QueryTree.prob_node_inl, ← hq₀_eq, ← mul_sub, abs_mul, abs_of_nonneg h1_nn]
        have hR :
            ∑ ω : onTrue.Transcript,
                |(QueryTree.node q₀ onFalse onTrue).prob ν (Sum.inr ω) -
                  (QueryTree.node q₀ onFalse onTrue).prob μ (Sum.inr ω)| =
              ν q₀ * ∑ ω : onTrue.Transcript,
                |onTrue.prob ν ω - onTrue.prob μ ω| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [QueryTree.prob_node_inr, ← hq₀_eq, ← mul_sub, abs_mul, abs_of_nonneg h0_nn]
        rw [hL, hR]; ring
      rw [htv_eq, hhit, zero_add]
      exact add_le_add (mul_le_mul_of_nonneg_left ihF h1_nn)
        (mul_le_mul_of_nonneg_left ihT h0_nn)

private lemma queryTree_errorProb_eq_sum {Q α : Type*} [DecidableEq α]
    (T : QueryTree Q α) (ν : Q → ℝ) (target : α) :
    T.errorProb ν target =
      ∑ ω : T.Transcript, T.prob ν ω * (if T.output ω ≠ target then 1 else 0) := by
  induction T with
  | leaf out =>
    rw [QueryTree.errorProb_leaf, QueryTree.sum_transcript_leaf]
    have hp : (QueryTree.leaf out : QueryTree Q α).prob ν
        (() : (QueryTree.leaf out : QueryTree Q α).Transcript) = 1 :=
      QueryTree.prob_leaf _ _ _
    have ho : (QueryTree.leaf out : QueryTree Q α).output
        (() : (QueryTree.leaf out : QueryTree Q α).Transcript) = out :=
      QueryTree.output_leaf _ _
    change (if out ≠ target then 1 else 0) =
      (QueryTree.leaf out : QueryTree Q α).prob ν
          (() : (QueryTree.leaf out : QueryTree Q α).Transcript) *
        (if (QueryTree.leaf out : QueryTree Q α).output
            (() : (QueryTree.leaf out : QueryTree Q α).Transcript) ≠ target
          then 1 else 0)
    rw [hp, ho, one_mul]
  | node q onF onT ihF ihT =>
    rw [QueryTree.errorProb_node, ihF, ihT, QueryTree.sum_transcript_node]
    simp only [QueryTree.prob_node_inl, QueryTree.prob_node_inr,
      QueryTree.output_node_inl, QueryTree.output_node_inr, mul_assoc, ← Finset.mul_sum]

/-- Multi-query Le Cam + TV error lower bound for `QueryTree`:
if $\nu_0, \nu_1 : Q \to [0, 1]$ agree outside $S \subseteq Q$ and $y_0 \neq y_1$, then
$$1 - \left(T.\mathrm{errorProb}\ \nu_0\ y_0 + T.\mathrm{errorProb}\ \nu_1\ y_1\right)
  \le \sum_{q \in S} T.\mathrm{expectedQueryCount}\ \nu_0\ q.$$ -/
theorem QueryTree.one_sub_errorProb_le_sum_expectedQueryCount {Q α : Type*}
    [DecidableEq Q] [DecidableEq α] (T : QueryTree Q α) {S : Finset Q}
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Icc 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Icc 0 1)
    (h_other : ∀ q : Q, q ∉ S → ν₀ q = ν₁ q) (hne : y₀ ≠ y₁) :
    1 - (T.errorProb ν₀ y₀ + T.errorProb ν₁ y₁) ≤
      ∑ q ∈ S, T.expectedQueryCount ν₀ q := by
  let L : Bool → α → ℝ := fun b y ↦ if y ≠ (if b then y₁ else y₀) then 1 else 0
  have hsep : ∀ y : α, (1 : ℝ) ≤ L false y + L true y := fun y ↦ by
    dsimp only [L]; by_cases hy0 : y = y₀
    · subst hy0; simp [hne]
    · simp only [hy0, ne_eq, Bool.false_eq_true, ↓reduceIte, not_false_eq_true]
      split_ifs <;> norm_num
  have hlecam := (leCam_two_point_pmf L false true (T.prob ν₀) (T.prob ν₁) T.output 1
    (T.prob_nonneg hν₀) (T.prob_nonneg hν₁) (T.sum_prob_eq_one ν₀) (T.sum_prob_eq_one ν₁)
    (fun _ ↦ by dsimp only [L]; split_ifs <;> norm_num)
    (fun _ ↦ by dsimp only [L]; split_ifs <;> norm_num) hsep).left
  have heq0 : (∑ ω : T.Transcript, T.prob ν₀ ω * L false (T.output ω)) = T.errorProb ν₀ y₀ := by
    simpa [L] using (queryTree_errorProb_eq_sum T ν₀ y₀).symm
  have heq1 : (∑ ω : T.Transcript, T.prob ν₁ ω * L true (T.output ω)) = T.errorProb ν₁ y₁ := by
    simpa [L] using (queryTree_errorProb_eq_sum T ν₁ y₁).symm
  rw [heq0, heq1, ← QueryTree.sumTV_def] at hlecam
  have htv := T.sumTV_le_sum_expectedQueryCount hν₀ hν₁ h_other
  linarith

private lemma pol_tendsto_evalTree_errorProb {Ω Q α : Type*} [MeasurableSpace Ω]
    [Countable Q] [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α)
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (y : α) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).errorProb ν (some y) ∂pol.μ)
      atTop (nhds (pol.errorProb ν y)) := by
  have hmeas_out : ∀ n, Measurable fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some y) :=
    fun n ↦ by
      simp_rw [SeqStrategy.evalTree_def]
      exact pol.measurable_evalTreeAux_outputProb _ _ n []
  have hbound_out : ∀ n ω, ‖((pol.strategy ω).evalTree n).outputProb ν (some y)‖ ≤ 1 := fun n ω ↦ by
    rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).outputProb_nonneg hν (some y))]
    exact ((pol.strategy ω).evalTree n).outputProb_le_one hν (some y)
  have hint_out : ∀ n, Integrable (fun ω ↦ ((pol.strategy ω).evalTree n).outputProb ν (some y))
      pol.μ := fun n ↦
    Integrable.of_bound (hmeas_out n).aestronglyMeasurable 1 (Eventually.of_forall (hbound_out n))
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some y) ∂pol.μ)
      atTop (nhds (∫ ω, (pol.strategy ω).outputProb ν y ∂pol.μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hmeas_out n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ Eventually.of_forall (hbound_out n))
      (Eventually.of_forall fun ω ↦ (pol.strategy ω).tendsto_evalTree_outputProb hν y)
  have hint_lim : ∫ ω, (pol.strategy ω).outputProb ν y ∂pol.μ = pol.outputProb ν y := by
    have hmeas_lim : Measurable fun ω ↦ (pol.strategy ω).outputProb ν y := by
      simp_rw [SeqStrategy.outputProb_def]
      exact (pol.measurable_strategy_ennrealOutputProb ν y).ennreal_toReal
    have hint_lim_out : Integrable (fun ω ↦ (pol.strategy ω).outputProb ν y) pol.μ :=
      Integrable.of_bound hmeas_lim.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((pol.strategy ω).outputProb_nonneg ν y)]
        exact (pol.strategy ω).outputProb_le_one hν y)
    have hofReal : ENNReal.ofReal (∫ ω, (pol.strategy ω).outputProb ν y ∂pol.μ) =
        pol.ennrealOutputProb ν y := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_lim_out
        (Eventually.of_forall fun ω ↦ (pol.strategy ω).outputProb_nonneg ν y),
        RandSeqPolicy.ennrealOutputProb_def]
      exact lintegral_congr_ae
        (Eventually.of_forall fun ω ↦ (pol.strategy ω).ofReal_outputProb hν y)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (pol.strategy ω).outputProb_nonneg ν y),
      hofReal, RandSeqPolicy.outputProb_def]
  have herr_eq : (fun n : ℕ ↦ ∫ ω, ((pol.strategy ω).evalTree n).errorProb ν (some y) ∂pol.μ) =
      fun n ↦ 1 - ∫ ω, ((pol.strategy ω).evalTree n).outputProb ν (some y) ∂pol.μ := by
    ext n; simp_rw [QueryTree.errorProb_eq_one_sub_outputProb]
    rw [integral_sub (integrable_const _) (hint_out n), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [herr_eq, RandSeqPolicy.errorProb_def]; exact tendsto_const_nhds.sub (hint_lim ▸ hconv)

/-- Multi-query Le Cam + TV lower bound for `RandSeqPolicy` in `ℝ≥0∞`:
if $\nu_0, \nu_1 : Q \to [0, 1]$ agree outside $S \subseteq Q$ and $y_0 \neq y_1$, then
$$\mathrm{ENNReal.ofReal}\left(1 - (\mathrm{pol}.\mathrm{errorProb}\ \nu_0\ y_0 +
    \mathrm{pol}.\mathrm{errorProb}\ \nu_1\ y_1)\right)
  \le \sum_{q \in S} \mathrm{pol}.\mathrm{ennrealExpectedQueryCount}\ \nu_0\ q.$$ -/
theorem RandSeqPolicy.one_sub_errorProb_le_sum_ennrealExpectedQueryCount
    {Ω Q α : Type*} [MeasurableSpace Ω] [Countable Q] [DecidableEq Q]
    [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {S : Finset Q}
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Icc 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Icc 0 1)
    (h_other : ∀ q : Q, q ∉ S → ν₀ q = ν₁ q) (hne : y₀ ≠ y₁) :
    ENNReal.ofReal (1 - (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁)) ≤
      ∑ q ∈ S, pol.ennrealExpectedQueryCount ν₀ q := by
  have hmeas_q : ∀ q n, Measurable fun ω ↦ ((pol.strategy ω).evalTree n).expectedQueryCount ν₀ q :=
    fun q n ↦ by
      simp_rw [SeqStrategy.evalTree_def]
      exact pol.measurable_evalTreeAux_expectedQueryCount _ _ n []
  have hint_q : ∀ q n, Integrable
      (fun ω ↦ ((pol.strategy ω).evalTree n).expectedQueryCount ν₀ q) pol.μ := fun q n ↦
    Integrable.of_bound (hmeas_q q n).aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).expectedQueryCount_nonneg hν₀ q),
        SeqStrategy.evalTree_def]
      exact (pol.strategy ω).evalTreeAux_expectedQueryCount_le_nat hν₀ n [] q)
  have hint_err : ∀ (ν : Q → ℝ), (∀ q, ν q ∈ Set.Icc 0 1) → ∀ n y, Integrable
      (fun ω ↦ ((pol.strategy ω).evalTree n).errorProb ν (some y)) pol.μ := fun ν hν n y ↦
    Integrable.of_bound (by
      simp_rw [QueryTree.errorProb_eq_one_sub_outputProb, SeqStrategy.evalTree_def]
      exact (measurable_const.sub
        (pol.measurable_evalTreeAux_outputProb ν (some y) n [])).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (((pol.strategy ω).evalTree n).errorProb_nonneg hν (some y))]
        exact ((pol.strategy ω).evalTree n).errorProb_le_one hν (some y))
  have htrunc : ∀ n : ℕ, ENNReal.ofReal (1 -
      ((∫ ω, ((pol.strategy ω).evalTree n).errorProb ν₀ (some y₀) ∂pol.μ) +
        ∫ ω, ((pol.strategy ω).evalTree n).errorProb ν₁ (some y₁) ∂pol.μ)) ≤
      ∑ q ∈ S, pol.ennrealExpectedQueryCount ν₀ q := fun n ↦ by
    let T_n : Ω → QueryTree Q (Option α) := fun ω ↦ (pol.strategy ω).evalTree n
    let g : Ω → ℝ := fun ω ↦ ∑ q ∈ S, (T_n ω).expectedQueryCount ν₀ q
    have h0 := hint_err ν₀ hν₀ n y₀; have h1 := hint_err ν₁ hν₁ n y₁
    have h01 : Integrable (fun ω ↦ (T_n ω).errorProb ν₀ (some y₀) +
        (T_n ω).errorProb ν₁ (some y₁)) pol.μ := h0.add h1
    have hint_le : (∫ ω, (1 - ((T_n ω).errorProb ν₀ (some y₀) +
        (T_n ω).errorProb ν₁ (some y₁))) ∂pol.μ) ≤ ∫ ω, g ω ∂pol.μ :=
      integral_mono ((integrable_const 1).sub h01)
        (integrable_finsetSum S fun q _ ↦ hint_q q n)
        fun ω ↦ (T_n ω).one_sub_errorProb_le_sum_expectedQueryCount hν₀ hν₁ h_other
          (fun h ↦ hne (Option.some.inj h))
    rw [integral_sub (integrable_const 1) h01, integral_add h0 h1, integral_const,
      smul_eq_mul, probReal_univ, one_mul] at hint_le
    refine (ENNReal.ofReal_le_ofReal hint_le).trans ?_
    have hmeas_enn : ∀ q, Measurable fun ω ↦
        ENNReal.ofReal (((pol.strategy ω).evalTree n).expectedQueryCount ν₀ q) :=
      fun q ↦ ENNReal.measurable_ofReal.comp (hmeas_q q n)
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum S fun q _ ↦ hint_q q n)
      (Eventually.of_forall fun ω ↦
        Finset.sum_nonneg fun q _ ↦ (T_n ω).expectedQueryCount_nonneg hν₀ q),
      show (fun ω ↦ ENNReal.ofReal (g ω)) =
          fun ω ↦ ∑ q ∈ S, ENNReal.ofReal (((pol.strategy ω).evalTree n).expectedQueryCount ν₀ q)
        from funext fun ω ↦
          ENNReal.ofReal_sum_of_nonneg fun q _ ↦ (T_n ω).expectedQueryCount_nonneg hν₀ q,
      lintegral_finsetSum S fun q _ ↦ hmeas_enn q]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [RandSeqPolicy.ennrealExpectedQueryCount_def]
    refine lintegral_mono fun ω ↦ ?_
    rw [SeqStrategy.ennrealExpectedQueryCount_def]
    exact le_iSup (fun k ↦ ENNReal.ofReal (((pol.strategy ω).evalTree k).expectedQueryCount ν₀ q)) n
  exact le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub
    ((pol_tendsto_evalTree_errorProb pol hν₀ y₀).add (pol_tendsto_evalTree_errorProb pol hν₁ y₁))))
    (Eventually.of_forall htrunc)

/-- Real-valued multi-query Le Cam + TV lower bound for `RandSeqPolicy`. -/
theorem RandSeqPolicy.one_sub_errorProb_le_sum_expectedQueryCount
    {Ω Q α : Type*} [MeasurableSpace Ω] [Countable Q] [DecidableEq Q]
    [Countable α] [DecidableEq α] (pol : RandSeqPolicy Ω Q α) {S : Finset Q}
    {ν₀ ν₁ : Q → ℝ} {y₀ y₁ : α}
    (hν₀ : ∀ q, ν₀ q ∈ Set.Icc 0 1) (hν₁ : ∀ q, ν₁ q ∈ Set.Icc 0 1)
    (h_other : ∀ q : Q, q ∉ S → ν₀ q = ν₁ q) (hne : y₀ ≠ y₁)
    (hfin : ∀ q ∈ S, pol.ennrealExpectedQueryCount ν₀ q ≠ ⊤) :
    1 - (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁) ≤
      ∑ q ∈ S, pol.expectedQueryCount ν₀ q := by
  have hq_nn : ∀ q : Q, 0 ≤ pol.expectedQueryCount ν₀ q := fun q ↦ by
    rw [RandSeqPolicy.expectedQueryCount_def]; exact ENNReal.toReal_nonneg
  have hnn : 0 ≤ ∑ q ∈ S, pol.expectedQueryCount ν₀ q :=
    Finset.sum_nonneg fun q _ ↦ hq_nn q
  have h := pol.one_sub_errorProb_le_sum_ennrealExpectedQueryCount hν₀ hν₁ h_other hne
  have heq : (∑ q ∈ S, pol.ennrealExpectedQueryCount ν₀ q) =
      ENNReal.ofReal (∑ q ∈ S, pol.expectedQueryCount ν₀ q) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ hq_nn q)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [RandSeqPolicy.expectedQueryCount_def, ENNReal.ofReal_toReal (hfin q hq)]
  rw [heq] at h
  by_cases hpos : 0 ≤ 1 - (pol.errorProb ν₀ y₀ + pol.errorProb ν₁ y₁)
  · exact (ENNReal.ofReal_le_ofReal_iff hnn).mp h
  · linarith

/-- Perturbed input sequence lifting a non-maximum coordinate $j$ strictly above the maximum
$x_{\mathsf{MAX}(x)}$. -/
noncomputable def maxFlipSeq {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) (k : Fin n) : ℝ :=
  if k = j then x (maxIndex x) + 1 else x k

theorem maxFlipSeq_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j k : Fin n) :
    maxFlipSeq x j k = if k = j then x (maxIndex x) + 1 else x k := (rfl)

theorem injective_maxFlipSeq {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : Function.Injective x)
    (j : Fin n) : Function.Injective (maxFlipSeq x j) := by
  intro a b hab
  rw [maxFlipSeq_def, maxFlipSeq_def] at hab
  by_cases ha : a = j <;> by_cases hb : b = j
  · rw [ha, hb]
  · simp only [ha, ↓reduceIte, hb] at hab
    linarith [(isMaxIndex_def x (maxIndex x)).mp (isMaxIndex_maxIndex x) b]
  · simp only [ha, ↓reduceIte, hb] at hab
    linarith [(isMaxIndex_def x (maxIndex x)).mp (isMaxIndex_maxIndex x) a]
  · simp only [ha, ↓reduceIte, hb] at hab; exact hx hab

theorem strictMaxIndex_maxFlipSeq {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) :
    StrictMaxIndex (maxFlipSeq x j) j := by
  rw [strictMaxIndex_def]; intro k hk
  rw [maxFlipSeq_def, maxFlipSeq_def]; simp only [hk, ↓reduceIte]
  linarith [(isMaxIndex_def x (maxIndex x)).mp (isMaxIndex_maxIndex x) k]

@[simp, grind =]
theorem maxIndex_maxFlipSeq {n : ℕ} [NeZero n] (x : Fin n → ℝ) (j : Fin n) :
    maxIndex (maxFlipSeq x j) = j :=
  maxIndex_eq_of_strictMaxIndex (strictMaxIndex_maxFlipSeq x j)

theorem maxQueryEnv_maxFlipSeq_eq_of_not_mem {n : ℕ} [NeZero n] (p : ℝ) (x : Fin n → ℝ)
    (j : Fin n) {q : Fin n × Fin n} (hq : q.fst ≠ j ∧ q.snd ≠ j) :
    maxQueryEnv p x q = maxQueryEnv p (maxFlipSeq x j) q := by
  simp [maxQueryEnv_apply, maxFlipSeq_def, hq.left, hq.right]

/-- On injective `x`, lifting coordinate `j` above `x (maxIndex x)` only alters comparisons
`(q.fst, q.snd)` where `j` appears as the strictly smaller coordinate (`(q.fst = j ∧ x j < x q.snd)
∨ (q.snd = j ∧ x j < x q.fst)`). -/
theorem maxQueryEnv_maxFlipSeq_eq_of_not_directed {n : ℕ} [NeZero n] (p : ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) (j : Fin n) {q : Fin n × Fin n}
    (hq : ¬((q.fst = j ∧ x j < x q.snd) ∨ (q.snd = j ∧ x j < x q.fst))) :
    maxQueryEnv p x q = maxQueryEnv p (maxFlipSeq x j) q := by
  have hmax : ∀ k : Fin n, x k ≤ x (maxIndex x) :=
    (isMaxIndex_def x (maxIndex x)).mp (isMaxIndex_maxIndex x)
  rw [maxQueryEnv_apply, maxQueryEnv_apply, maxFlipSeq_def, maxFlipSeq_def]
  by_cases h1 : q.fst = j <;> by_cases h2 : q.snd = j
  · simp [h1, h2]
  · rw [h1]
    have hnot : ¬(x j < x q.snd) := fun hlt ↦ hq (Or.inl ⟨h1, hlt⟩)
    have hnot' : ¬(x (maxIndex x) + 1 < x q.snd) := by linarith [hmax q.snd]
    simp [h2, hnot, hnot']
  · rw [h2]
    have hle : x q.fst ≤ x j := not_lt.mp fun hlt ↦ hq (Or.inr ⟨h2, hlt⟩)
    have hlt : x q.fst < x j := lt_of_le_of_ne hle (hx.ne h1)
    have hlt' : x q.fst < x (maxIndex x) + 1 := by linarith [hmax q.fst]
    simp [h1, hlt, hlt']
  · simp [h1, h2]

private noncomputable def directedFlipSet {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun q : Fin n × Fin n ↦
    (q.fst = j ∧ x j < x q.snd) ∨ (q.snd = j ∧ x j < x q.fst)

private lemma mem_directedFlipSet_iff {n : ℕ} {x : Fin n → ℝ} {j : Fin n}
    {q : Fin n × Fin n} :
    q ∈ directedFlipSet x j ↔ (q.fst = j ∧ x j < x q.snd) ∨ (q.snd = j ∧ x j < x q.fst) := by
  unfold directedFlipSet
  classical
  simp

private lemma disjoint_directedFlipSet {n : ℕ} (x : Fin n → ℝ) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) : Disjoint (directedFlipSet x j₁) (directedFlipSet x j₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [mem_directedFlipSet_iff] at hq₁ hq₂
  rcases hq₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hq₂ with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact hne h2
  · rw [h2] at h1; exact lt_asymm h1 h3
  · rw [h2] at h1; exact lt_asymm h1 h3
  · exact hne h2

private lemma sum_erase_directedFlipSet_le {M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] {n : ℕ} (i₀ : Fin n) (x : Fin n → ℝ)
    (f : Fin n × Fin n → M) (hf : ∀ q, 0 ≤ f q) :
    (∑ j ∈ Finset.univ.erase i₀, ∑ q ∈ directedFlipSet x j, f q) ≤
      ∑ q : Fin n × Fin n, f q := by
  rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ disjoint_directedFlipSet x hne]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- **Small-$p$ $\Omega(n)$ Lower Bound for Noisy $\mathsf{MAX}$ on Arbitrary `RandSeqPolicy`
(Section 5, lines 699 & 707, `ℝ≥0∞` form)**. -/
theorem RandSeqPolicy.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ y : Fin n → ℝ, Function.Injective y →
      pol.errorProb (maxQueryEnv p y) (maxIndex y) ≤ δ)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    ENNReal.ofReal (((n : ℝ) - 1) * (1 - 2 * δ)) ≤
      pol.ennrealExpectedTotalQueries (maxQueryEnv p x) := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    smallP_maxQueryEnv_mem_Icc hp0 hp1 x
  have hcoord : ∀ j ∈ Finset.univ.erase (maxIndex x),
      ENNReal.ofReal (1 - 2 * δ) ≤
        ∑ q ∈ directedFlipSet x j, pol.ennrealExpectedQueryCount (maxQueryEnv p x) q :=
    fun j hj ↦ by
      have hj_ne : j ≠ maxIndex x := (Finset.mem_erase.mp hj).left
      have hμ : ∀ q : Fin n × Fin n, maxQueryEnv p (maxFlipSeq x j) q ∈ Set.Icc 0 1 :=
        smallP_maxQueryEnv_mem_Icc hp0 hp1 (maxFlipSeq x j)
      have h_other : ∀ q : Fin n × Fin n, q ∉ directedFlipSet x j →
          maxQueryEnv p x q = maxQueryEnv p (maxFlipSeq x j) q := fun q hq ↦
        maxQueryEnv_maxFlipSeq_eq_of_not_directed p hx j
          (fun h ↦ hq (mem_directedFlipSet_iff.mpr h))
      have htv := pol.one_sub_errorProb_le_sum_ennrealExpectedQueryCount
        (S := directedFlipSet x j) hν hμ h_other (by simpa using hj_ne.symm)
      have herr_x := herr x hx
      have herr_j : pol.errorProb (maxQueryEnv p (maxFlipSeq x j)) j ≤ δ := by
        simpa using herr (maxFlipSeq x j) (injective_maxFlipSeq hx j)
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans htv
  have hcard : (Finset.univ.erase (maxIndex x) : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hL :
      ∑ _j ∈ Finset.univ.erase (maxIndex x), ENNReal.ofReal (1 - 2 * δ) =
        ENNReal.ofReal (((n : ℝ) - 1) * (1 - 2 * δ)) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hR := sum_erase_directedFlipSet_le (maxIndex x) x
    (fun q ↦ pol.ennrealExpectedQueryCount (maxQueryEnv p x) q) (fun _ ↦ bot_le)
  rw [pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries hν] at hR
  exact (hL ▸ Finset.sum_le_sum hcoord).trans hR

/-- **Small-$p$ $\Omega(n)$ Lower Bound for Noisy $\mathsf{MAX}$ on Arbitrary `RandSeqPolicy`
(Section 5, lines 699 & 707, real-valued form)**. -/
theorem RandSeqPolicy.noisyMax_small_p_expectedTotalQueries_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (pol : RandSeqPolicy Ω (Fin n × Fin n) (Fin n)) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ y : Fin n → ℝ, Function.Injective y →
      pol.errorProb (maxQueryEnv p y) (maxIndex y) ≤ δ)
    {x : Fin n → ℝ} (hx : Function.Injective x)
    (hfin : pol.ennrealExpectedTotalQueries (maxQueryEnv p x) ≠ ⊤) :
    ((n : ℝ) - 1) * (1 - 2 * δ) ≤ pol.expectedTotalQueries (maxQueryEnv p x) := by
  have henn := pol.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound hn hp0 hp1 herr hx
  rw [pol.expectedTotalQueries_def]
  have hreal := ENNReal.toReal_mono hfin henn
  by_cases hnn : 0 ≤ ((n : ℝ) - 1) * (1 - 2 * δ)
  · rwa [ENNReal.toReal_ofReal hnn] at hreal
  · exact (not_le.mp hnn).le.trans ENNReal.toReal_nonneg

/-- **Small-$p$ $\Omega(n)$ Lower Bound for Deterministic `QueryTree`**. -/
theorem QueryTree.noisyMax_small_p_expectedTotalQueries_lower_bound
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) (T : QueryTree (Fin n × Fin n) (Fin n))
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ y : Fin n → ℝ, Function.Injective y →
      T.errorProb (maxQueryEnv p y) (maxIndex y) ≤ δ)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    ((n : ℝ) - 1) * (1 - 2 * δ) ≤ T.expectedTotalQueries (maxQueryEnv p x) := by
  have hν : ∀ q : Fin n × Fin n, maxQueryEnv p x q ∈ Set.Icc 0 1 :=
    smallP_maxQueryEnv_mem_Icc hp0 hp1 x
  have hcoord : ∀ j ∈ Finset.univ.erase (maxIndex x),
      1 - 2 * δ ≤ ∑ q ∈ directedFlipSet x j, T.expectedQueryCount (maxQueryEnv p x) q :=
    fun j hj ↦ by
      have hj_ne : j ≠ maxIndex x := (Finset.mem_erase.mp hj).left
      have hμ : ∀ q : Fin n × Fin n, maxQueryEnv p (maxFlipSeq x j) q ∈ Set.Icc 0 1 :=
        smallP_maxQueryEnv_mem_Icc hp0 hp1 (maxFlipSeq x j)
      have h_other : ∀ q : Fin n × Fin n, q ∉ directedFlipSet x j →
          maxQueryEnv p x q = maxQueryEnv p (maxFlipSeq x j) q := fun q hq ↦
        maxQueryEnv_maxFlipSeq_eq_of_not_directed p hx j
          (fun h ↦ hq (mem_directedFlipSet_iff.mpr h))
      have htv := T.one_sub_errorProb_le_sum_expectedQueryCount
        (S := directedFlipSet x j) hν hμ h_other (by simpa using hj_ne.symm)
      have herr_x := herr x hx
      have herr_j : T.errorProb (maxQueryEnv p (maxFlipSeq x j)) j ≤ δ := by
        simpa using herr (maxFlipSeq x j) (injective_maxFlipSeq hx j)
      linarith
  have hcard : (Finset.univ.erase (maxIndex x) : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hL : ∑ _j ∈ Finset.univ.erase (maxIndex x), (1 - 2 * δ) = ((n : ℝ) - 1) * (1 - 2 * δ) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hR := sum_erase_directedFlipSet_le (maxIndex x) x
    (fun q ↦ T.expectedQueryCount (maxQueryEnv p x) q) (T.expectedQueryCount_nonneg hν)
  rw [T.sum_expectedQueryCount_eq_expectedTotalQueries] at hR
  exact (hL ▸ Finset.sum_le_sum hcoord).trans hR

end Papers.arxiv_2309_03986
