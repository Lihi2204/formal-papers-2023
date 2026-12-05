module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binghui Peng, Aviad Rubinstein, "Fast swap
   regret minimization and applications to approximate correlated equilibria", arXiv:2310.19647,
   https://arxiv.org/abs/2310.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.EventBind
public import Papers.arxiv_2310_19647.MultiScaleMWU
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling Protocol, Query Complexity, and Computational Complexity of Approximate CE

This module formalizes Figure 1 (`fig:algo`), Lemma `lem:protocol`, Corollary 2 (`cor:query`),
and Corollary 4 (`cor:computational-CE`) of Binghui Peng and Aviad Rubinstein,
*Fast swap regret minimization and applications to approximate correlated equilibria*
(`arXiv:2310.19647`, Section 4.1 and Section 4.3).

## Main definitions

* `Papers.arxiv_2310_19647.pmfOfProb`, `Papers.arxiv_2310_19647.productPMF`,
  `Papers.arxiv_2310_19647.toOuterMeasure_mono_toReal`:
  conversion of finite probability vectors and product mixed strategies to `PMF`s and
  monotonicity of `PMF.toOuterMeasure` probabilities.
* `Papers.arxiv_2310_19647.estReward`:
  empirical payoff-estimate vector `r̂_{i, t}(j) = (1 / K) ∑_{k < K} u_i(j; a_{-i, t, k})`
  from `K` sampled joint action profiles (`fig:algo`).
* `Papers.arxiv_2310_19647.samplingProtocolHist`, `Papers.arxiv_2310_19647.samplingProtocol`:
  the `T`-round sampling protocol of Figure 1 (`fig:algo`).
* `Papers.arxiv_2310_19647.RandPayoffQueryAlg`,
  `Papers.arxiv_2310_19647.RandPayoffQueryAlg.eval`,
  `Papers.arxiv_2310_19647.RandPayoffQueryAlg.HasQueryDepth`:
  randomized payoff-query decision-tree model (`cor:query`) that accesses utilities exclusively
  through oracle queries.
* `Papers.arxiv_2310_19647.protocolTimed`:
  `Cslib.Algorithms.Lean.TimeM`-costed randomized implementation of Figure 1
  (`cor:computational-CE`).

## Main results

* `Papers.arxiv_2310_19647.samplingProtocol_isApproxCE_prob_ge`,
  `Papers.arxiv_2310_19647.exists_samplingProtocol_approxCE`:
  Lemma `lem:protocol` — Figure 1 outputs an `ε`-approximate correlated equilibrium in
  `T ≤ (log n)^{O(1/ε)}` rounds with probability at least `1 - (m * n)^{-log(m * n) / ε}`
  (hence `1 - 1 / (m * n)^{ω(1)}`).
* `Papers.arxiv_2310_19647.exists_queryAlg_approxCE`:
  Corollary 2 (`cor:query`) — randomized payoff-query algorithm finding an `ε`-CE using at most
  `m * n * (log (m * n))^{O(1/ε)}` queries with probability at least
  `1 - (m * n)^{-log(m * n) / ε}`.
* `Papers.arxiv_2310_19647.exists_computationalAlg_approxCE`:
  Corollary 4 (`cor:computational-CE`) — randomized `TimeM ℕ` algorithm computing an `ε`-CE in
  worst-case time `m * n * (log (m * n))^{O(1/ε)}` with probability at least
  `1 - (m * n)^{-log(m * n) / ε}`.
-/

public section

namespace Papers.arxiv_2310_19647

open Finset Function Real
open Cslib.GameTheory
open Cslib.Algorithms.Lean
open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Finite Probability Vectors as `PMF`s and Union Bounds -/

section PMFHelpers

/-- Convert a finite nonnegative vector summing to `1` into a `PMF`. -/
noncomputable def pmfOfProb {α : Type*} [Fintype α] (p : α → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ h0 a), h1, ENNReal.ofReal_one])

theorem pmfOfProb_apply {α : Type*} [Fintype α] (p : α → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (a : α) :
    pmfOfProb p h0 h1 a = ENNReal.ofReal (p a) := by
  rw [pmfOfProb, PMF.ofFintype_apply]

theorem pmfOfProb_toReal {α : Type*} [Fintype α] (p : α → ℝ) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (a : α) :
    (pmfOfProb p h0 h1 a).toReal = p a := by
  rw [pmfOfProb_apply, ENNReal.toReal_ofReal (h0 a)]

/-- Independent product `PMF` over action profiles induced by per-player probability vectors. -/
noncomputable def productPMF {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    {p : ∀ i, A i → ℝ} (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) :
    PMF (∀ i, A i) :=
  Cslib.Probability.PMF.pi fun i ↦ pmfOfProb (p i) (hp0 i) (hp1 i)

theorem productPMF_toReal {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    {p : ∀ i, A i → ℝ} (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (s : ∀ i, A i) :
    (productPMF hp0 hp1 s).toReal = productWeight p s := by
  rw [productPMF, Cslib.Probability.PMF.pi_apply, productWeight_def, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ ↦ pmfOfProb_toReal (p i) (hp0 i) (hp1 i) (s i)

theorem sum_productPMF_utility_update_eq_expectedUtility
    {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    (G : NormalFormGame ι A) {p : ∀ i, A i → ℝ}
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (i : ι) (a : A i) :
    ∑ s, (productPMF hp0 hp1 s).toReal * G.utility i (update s i a) =
      G.expectedUtility p i a := by
  rw [G.expectedUtility_eq_sum]
  exact sum_congr rfl fun s _ ↦ by rw [productPMF_toReal]

/-- Real-valued finite union bound for a `PMF` outer measure. -/
theorem toOuterMeasure_biUnion_toReal_le {α β : Type*} (q : PMF α) (S : Finset β)
    (E : β → Set α) :
    (q.toOuterMeasure (⋃ b ∈ S, E b)).toReal ≤
      ∑ b ∈ S, (q.toOuterMeasure (E b)).toReal := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hEq : (⋃ x ∈ insert b S, E x) = E b ∪ ⋃ x ∈ S, E x := by
      ext y; simp
    rw [hEq, sum_insert hb]
    have hle : q.toOuterMeasure (E b ∪ ⋃ x ∈ S, E x) ≤
        q.toOuterMeasure (E b) + q.toOuterMeasure (⋃ x ∈ S, E x) :=
      MeasureTheory.measure_union_le _ _
    have hto := ENNReal.toReal_le_add hle (toOuterMeasure_ne_top q _) (toOuterMeasure_ne_top q _)
    linarith

/-- Real-valued monotonicity of `q.toOuterMeasure`. -/
theorem toOuterMeasure_mono_toReal {α : Type*} (q : PMF α) {s t : Set α} (h : s ⊆ t) :
    (q.toOuterMeasure s).toReal ≤ (q.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top q t) (MeasureTheory.measure_mono h)

/-- Lower bound on event probability from an upper bound on its complement. -/
theorem one_sub_le_toOuterMeasure_of_compl_le {α : Type*} (q : PMF α) (s : Set α) {δ : ℝ}
    (h : (q.toOuterMeasure sᶜ).toReal ≤ δ) :
    1 - δ ≤ (q.toOuterMeasure s).toReal := by
  have hsum := toOuterMeasure_toReal_add_compl q s
  linarith

end PMFHelpers

/-! ### Empirical Payoff Estimation and Figure 1 (`fig:algo`) -/

section SamplingProtocol

variable {ι : Type*} {A : ι → Type*}

/-- Empirical reward estimate `r̂_{i}(a) = (1 / K) ∑_{k < K} u_i(a; s_{k, -i})` constructed from
`K` sampled action profiles (`fig:algo`). -/
noncomputable def estReward [DecidableEq ι] (G : NormalFormGame ι A) {K : ℕ}
    (samples : Fin K → ∀ i, A i) (i : ι) (a : A i) : ℝ :=
  (∑ k : Fin K, G.utility i (update (samples k) i a)) / K

theorem estReward_eq [DecidableEq ι] (G : NormalFormGame ι A) {K : ℕ}
    (samples : Fin K → ∀ i, A i) (i : ι) (a : A i) :
    estReward G samples i a = (∑ k : Fin K, G.utility i (update (samples k) i a)) / K := by
  rfl

theorem estReward_mem_Icc [DecidableEq ι] {G : NormalFormGame ι A} (hG : G.IsUnitBounded) {K : ℕ}
    (samples : Fin K → ∀ i, A i) (i : ι) (a : A i) :
    estReward G samples i a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold estReward
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    refine ⟨div_nonneg (sum_nonneg fun k _ ↦ (hG.mem_Icc i _).1) hKpos.le, ?_⟩
    rw [div_le_one hKpos]
    calc ∑ k : Fin K, G.utility i (update (samples k) i a)
        ≤ ∑ _k : Fin K, (1 : ℝ) := sum_le_sum fun k _ ↦ (hG.mem_Icc i _).2
      _ = K := by simp

/-- Clamped reward vector ensuring every historical entry lies in `[0, 1]`. -/
def clampUnit (r : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι) (a : A i) : ℝ :=
  min 1 (max 0 (r t i a))

theorem clampUnit_mem_Icc (r : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι) (a : A i) :
    clampUnit r t i a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clampUnit
  exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

theorem clampUnit_eq_of_mem_Icc {r : ℕ → ∀ i, A i → ℝ} {t : ℕ} {i : ι} {a : A i}
    (h : r t i a ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit r t i a = r t i a := by
  unfold clampUnit
  rw [max_eq_right h.1, min_eq_right h.2]

/-- Strategy profile chosen at round `t` given estimated-reward history `rHist`. -/
def protocolStrategy (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ)
    (rHist : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι) : A i → ℝ :=
  alg i (fun s ↦ clampUnit rHist s i) t

theorem protocolStrategy_eq (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ)
    (rHist : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι) :
    protocolStrategy alg rHist t i = alg i (fun s ↦ clampUnit rHist s i) t := by
  rfl

theorem protocolStrategy_nonneg [∀ i, Fintype (A i)]
    {alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ}
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (rHist : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι)
    (a : A i) :
    0 ≤ protocolStrategy alg rHist t i a :=
  (halg i).nonneg (fun s _ b ↦ clampUnit_mem_Icc rHist s i b) a

theorem sum_protocolStrategy [∀ i, Fintype (A i)]
    {alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ}
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (rHist : ℕ → ∀ i, A i → ℝ) (t : ℕ) (i : ι) :
    ∑ a, protocolStrategy alg rHist t i a = 1 :=
  (halg i).sum_eq_one (fun s _ b ↦ clampUnit_mem_Icc rHist s i b)

theorem protocolStrategy_congr [∀ i, Fintype (A i)]
    {alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ}
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) {rHist rHist' : ℕ → ∀ i, A i → ℝ} {t : ℕ}
    (heq : ∀ s < t, rHist s = rHist' s) :
    protocolStrategy alg rHist t = protocolStrategy alg rHist' t := by
  funext i
  exact (halg i).congr (fun s _ b ↦ clampUnit_mem_Icc rHist s i b) fun s hs ↦ by
    funext b
    simp only [clampUnit, heq s hs]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- Hoeffding concentration for a single player-action empirical reward estimate (`fig:algo`,
Eq. `eq:query1`). -/
theorem estReward_single_dev_prob_le {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    {p : ∀ i, A i → ℝ} (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) (i : ι) (a : A i) :
    ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ productPMF hp0 hp1).toOuterMeasure
      {samples | γ ≤ |estReward G samples i a - G.expectedUtility p i a|}).toReal ≤
        2 * exp (-2 * K * γ ^ 2) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hhoeff := pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin K ↦ productPMF hp0 hp1)
    (fun _ s ↦ G.utility i (update s i a)) (fun _ s _ ↦ hG.mem_Icc i _) hγ
  simp only [Fintype.card_fin] at hhoeff
  have hmean : ∑ _k : Fin K, ∑ s, (productPMF hp0 hp1 s).toReal * G.utility i (update s i a) =
      (K : ℝ) * G.expectedUtility p i a := by
    simp only [sum_productPMF_utility_update_eq_expectedUtility, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hmean] at hhoeff
  have hev : {samples : Fin K → ∀ j, A j |
      γ ≤ |estReward G samples i a - G.expectedUtility p i a|} =
      {samples | (K : ℝ) * γ ≤
        |(∑ k : Fin K, G.utility i (update (samples k) i a)) -
          (K : ℝ) * G.expectedUtility p i a|} := by
    ext samples
    simp only [Set.mem_ofPred_eq, estReward]
    have hdiff : (∑ k : Fin K, G.utility i (update (samples k) i a)) -
        (K : ℝ) * G.expectedUtility p i a =
        (K : ℝ) * ((∑ k : Fin K, G.utility i (update (samples k) i a)) / K -
          G.expectedUtility p i a) := by
      field_simp
    rw [hdiff, abs_mul, abs_of_pos hKpos]
    exact (mul_le_mul_iff_right₀ hKpos).symm
  rw [hev]
  exact hhoeff

/-- Union bound over all players `i` and actions `a : A i` for a single round of sampling. -/
theorem estReward_round_dev_prob_le {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    {p : ∀ i, A i → ℝ} (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ productPMF hp0 hp1).toOuterMeasure
      {samples | ¬ ∀ i a, |estReward G samples i a - G.expectedUtility p i a| ≤ γ}).toReal ≤
        (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) := by
  classical
  set q := Cslib.Probability.PMF.pi fun _ : Fin K ↦ productPMF hp0 hp1
  have hsub : {samples : Fin K → ∀ j, A j |
      ¬ ∀ i a, |estReward G samples i a - G.expectedUtility p i a| ≤ γ} ⊆
      ⋃ x ∈ (univ : Finset (Σ i, A i)),
        {samples | γ ≤ |estReward G samples x.1 x.2 - G.expectedUtility p x.1 x.2|} := by
    intro samples hnot
    push Not at hnot
    obtain ⟨i, a, hgt⟩ := hnot
    exact Set.mem_biUnion (mem_univ ⟨i, a⟩) hgt.le
  refine (toOuterMeasure_mono_toReal q hsub).trans ?_
  refine (toOuterMeasure_biUnion_toReal_le q univ _).trans ?_
  calc ∑ x : Σ i, A i, (q.toOuterMeasure
        {samples | γ ≤ |estReward G samples x.1 x.2 - G.expectedUtility p x.1 x.2|}).toReal
      ≤ ∑ _x : Σ i, A i, 2 * exp (-2 * K * γ ^ 2) :=
        sum_le_sum fun x _ ↦ estReward_single_dev_prob_le hG hp0 hp1 hK hγ x.1 x.2
    _ = ((Fintype.card (Σ i, A i) : ℕ) : ℝ) * (2 * exp (-2 * K * γ ^ 2)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ = (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) := by
        rw [Fintype.card_sigma, Nat.cast_sum]

/-- **Figure 1 (`fig:algo`) history distribution**: distribution over estimated-reward histories
`rHist : ℕ → ∀ i, A i → ℝ` after `t` rounds of the sampling protocol. -/
noncomputable def samplingProtocolHist (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (K : ℕ) : ℕ → PMF (ℕ → ∀ i, A i → ℝ)
  | 0 => PMF.pure (fun _ _ _ ↦ 0)
  | t + 1 =>
      (samplingProtocolHist G alg halg K t).bind fun rHist ↦
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦
          productPMF (protocolStrategy_nonneg halg rHist t)
            (sum_protocolStrategy halg rHist t)).map fun samples ↦
          update rHist t (estReward G samples)

/-- Empirical distribution output by Figure 1 (`fig:algo`) from a completed history `rHist`. -/
noncomputable def protocolOutput (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T)
    (rHist : ℕ → ∀ i, A i → ℝ) : Convexity.StdSimplex ℝ (∀ i, A i) :=
  timeAverage (fun t ↦ productDist (protocolStrategy_nonneg halg rHist t)
    (sum_protocolStrategy halg rHist t)) T hT

/-- **Figure 1 (`fig:algo`) randomized protocol**: runs `samplingProtocolHist` for `T` rounds and
outputs the empirical distribution `(1 / T) ∑_{t < T} p_{1, t} ⊗ ⋯ ⊗ p_{m, t}`. -/
noncomputable def samplingProtocol (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (T : ℕ) (hT : 0 < T) (K : ℕ) : PMF (Convexity.StdSimplex ℝ (∀ i, A i)) :=
  (samplingProtocolHist G alg halg K T).map (protocolOutput alg halg T hT)

theorem samplingProtocolHist_zero (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (K : ℕ) : samplingProtocolHist G alg halg K 0 = PMF.pure (fun _ _ _ ↦ 0) := by
  rfl

theorem samplingProtocolHist_succ (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (K t : ℕ) :
    samplingProtocolHist G alg halg K (t + 1) =
      (samplingProtocolHist G alg halg K t).bind fun rHist ↦
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦
          productPMF (protocolStrategy_nonneg halg rHist t)
            (sum_protocolStrategy halg rHist t)).map fun samples ↦
          update rHist t (estReward G samples) := by
  rfl

theorem samplingProtocol_eq_map (G : NormalFormGame ι A)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (T : ℕ) (hT : 0 < T) (K : ℕ) :
    samplingProtocol G alg halg T hT K =
      (samplingProtocolHist G alg halg K T).map (protocolOutput alg halg T hT) := by
  rfl

theorem samplingProtocolHist_congr_alg (G : NormalFormGame ι A)
    {alg₁ alg₂ : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ} (heq : ∀ i, alg₁ i = alg₂ i)
    (halg₁ : ∀ i, IsCausalOnlineAlg 1 (alg₁ i)) (halg₂ : ∀ i, IsCausalOnlineAlg 1 (alg₂ i))
    (K : ℕ) :
    ∀ t : ℕ, samplingProtocolHist G alg₁ halg₁ K t = samplingProtocolHist G alg₂ halg₂ K t := by
  have hfun : alg₁ = alg₂ := funext heq
  subst hfun
  intro t; rfl

/-- Every history in the support of `samplingProtocolHist` has all entries in `[0, 1]`. -/
theorem samplingProtocolHist_support_mem_Icc {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (K t : ℕ) {rHist : ℕ → ∀ i, A i → ℝ}
    (hr : rHist ∈ (samplingProtocolHist G alg halg K t).support) :
    ∀ s i a, rHist s i a ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing rHist with
  | zero =>
    simp only [samplingProtocolHist, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩
  | succ t ih =>
    simp only [samplingProtocolHist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨rPrev, hrPrev, samples, _, rfl⟩ := hr
    intro s i a
    by_cases hs : s = t
    · subst hs
      rw [update_self]
      exact estReward_mem_Icc hG samples i a
    · rw [update_of_ne hs]
      exact ih hrPrev s i a

/-- Good concentration event over rounds `0, …, t - 1`: every estimated payoff is within `γ` of
the true expected payoff under that round's strategy profile (`eq:query1`). -/
def GoodHist (G : NormalFormGame ι A) (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ)
    (γ : ℝ) (t : ℕ) (rHist : ℕ → ∀ i, A i → ℝ) : Prop :=
  ∀ s < t, ∀ i a, |rHist s i a - G.expectedUtility (protocolStrategy alg rHist s) i a| ≤ γ

/-- Sequential failure bound for Figure 1 (`fig:algo`): after `t` rounds, `GoodHist` fails with
probability at most `t * (∑ i, |A i|) * 2 exp(-2 K γ^2)`. -/
theorem samplingProtocolHist_failure_le {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    {K : ℕ} (hK : 0 < K) {γ : ℝ} (hγ : 0 ≤ γ) (t : ℕ) :
    ((samplingProtocolHist G alg halg K t).toOuterMeasure
      {rHist | ¬ GoodHist G alg γ t rHist}).toReal ≤
        (t : ℝ) * (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) := by
  induction t with
  | zero =>
    have hempty : {rHist | ¬ GoodHist G alg γ 0 rHist} = ∅ := by
      ext rHist
      simp [GoodHist]
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    simp
  | succ t ih =>
    unfold samplingProtocolHist
    have hstep := toOuterMeasure_bind_failure_toReal_le
      (samplingProtocolHist G alg halg K t)
      (fun rHist ↦ (Cslib.Probability.PMF.pi fun _ : Fin K ↦
        productPMF (protocolStrategy_nonneg halg rHist t)
          (sum_protocolStrategy halg rHist t)).map fun samples ↦
        update rHist t (estReward G samples))
      {rHist | GoodHist G alg γ t rHist}
      {rHist | ¬ GoodHist G alg γ (t + 1) rHist}
      (error := (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)))
      (by positivity)
      (fun rHist _ hgood ↦ ?_)
    · have hcompl : {rHist | GoodHist G alg γ t rHist}ᶜ =
          {rHist | ¬ GoodHist G alg γ t rHist} := rfl
      rw [hcompl] at hstep
      calc ((samplingProtocolHist G alg halg K t |>.bind _).toOuterMeasure _).toReal
          ≤ ((samplingProtocolHist G alg halg K t).toOuterMeasure
              {rHist | ¬ GoodHist G alg γ t rHist}).toReal +
              (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) := hstep
        _ ≤ (t : ℝ) * (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) +
              (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-2 * K * γ ^ 2)) :=
            add_le_add ih le_rfl
        _ = ((t + 1 : ℕ) : ℝ) * (∑ i, (Fintype.card (A i) : ℝ)) *
              (2 * exp (-2 * K * γ ^ 2)) := by
            push_cast
            ring
    · rw [PMF.toOuterMeasure_map_apply]
      have hsub : (fun samples : Fin K → ∀ j, A j ↦ update rHist t (estReward G samples)) ⁻¹'
            {r' | ¬ GoodHist G alg γ (t + 1) r'} ⊆
          {samples : Fin K → ∀ j, A j | ¬ ∀ i a,
            |estReward G samples i a -
              G.expectedUtility (protocolStrategy alg rHist t) i a| ≤ γ} := by
        intro samples hnot hgood_t
        apply hnot
        intro s hs i a
        have heq_lt : ∀ u < s, update rHist t (estReward G samples) u = rHist u :=
          fun u hu ↦ update_of_ne (by omega) _ _
        have hstrat : protocolStrategy alg (update rHist t (estReward G samples)) s =
            protocolStrategy alg rHist s :=
          protocolStrategy_congr halg heq_lt
        dsimp only
        rw [hstrat]
        by_cases hst : s = t
        · subst hst
          rw [update_self]
          exact hgood_t i a
        · rw [update_of_ne hst]
          exact hgood s (by omega) i a
      exact (toOuterMeasure_mono_toReal _ hsub).trans
        (estReward_round_dev_prob_le hG (protocolStrategy_nonneg halg rHist t)
          (sum_protocolStrategy halg rHist t) hK hγ)

/-- Deterministic core of Lemma `lem:protocol` (`main.tex:726–733`): on any history satisfying
`GoodHist` with accuracy `ε / 4` where every player has swap regret at most `(ε / 2) * T`, the
empirical distribution `protocolOutput` is an `ε`-approximate correlated equilibrium. -/
theorem protocolOutput_isApproxCE_of_good [∀ i, Nonempty (A i)]
    {G : NormalFormGame ι A} {alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ}
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    {rHist : ℕ → ∀ i, A i → ℝ}
    (hgood : GoodHist G alg (ε / 4) T rHist)
    (hreg : ∀ i,
      swapRegret (fun t ↦ protocolStrategy alg rHist t i) (fun t ↦ rHist t i) T ≤
        (ε / 2) * T) :
    G.IsApproxCE ε (protocolOutput alg halg T hT rHist) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrealReg : ∀ i,
      swapRegret (fun t ↦ protocolStrategy alg rHist t i)
        (fun t ↦ G.expectedUtility (protocolStrategy alg rHist t) i) T ≤
        ε * T := fun i ↦ by
    rw [swapRegret_le_iff]
    intro φ
    have hdiff : swapRegretAt (fun t ↦ protocolStrategy alg rHist t i)
          (fun t ↦ G.expectedUtility (protocolStrategy alg rHist t) i) T φ ≤
        swapRegretAt (fun t ↦ protocolStrategy alg rHist t i) (fun t ↦ rHist t i) T φ +
          (ε / 2) * T := by
      simp only [swapRegretAt_eq_sum_sub]
      calc ∑ t ∈ range T, ∑ a, protocolStrategy alg rHist t i a *
              (G.expectedUtility (protocolStrategy alg rHist t) i (φ a) -
                G.expectedUtility (protocolStrategy alg rHist t) i a)
          ≤ ∑ t ∈ range T, ∑ a, protocolStrategy alg rHist t i a *
              ((rHist t i (φ a) - rHist t i a) + ε / 2) := by
            refine sum_le_sum fun t ht ↦ sum_le_sum fun a _ ↦ ?_
            have hp := protocolStrategy_nonneg halg rHist t i a
            have h1 := abs_sub_le_iff.mp (hgood t (mem_range.mp ht) i (φ a))
            have h2 := abs_sub_le_iff.mp (hgood t (mem_range.mp ht) i a)
            exact mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.1]) hp
        _ = (∑ t ∈ range T, ∑ a, protocolStrategy alg rHist t i a *
              (rHist t i (φ a) - rHist t i a)) +
            ∑ t ∈ range T, ∑ a, protocolStrategy alg rHist t i a * (ε / 2) := by
            simp only [mul_add, sum_add_distrib]
        _ = (∑ t ∈ range T, ∑ a, protocolStrategy alg rHist t i a *
              (rHist t i (φ a) - rHist t i a)) + (ε / 2) * T := by
            congr 1
            have hinner : ∀ t ∈ range T,
                ∑ a, protocolStrategy alg rHist t i a * (ε / 2) = ε / 2 := fun t _ ↦ by
              rw [← sum_mul, sum_protocolStrategy halg rHist t i, one_mul]
            rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul, mul_comm]
    have hle := (swapRegretAt_le_swapRegret _ _ T φ).trans (hreg i)
    linarith
  have hce := timeAverage_productDist_isApproxCE_of_swapRegret_le G
    (fun t ↦ protocolStrategy_nonneg halg rHist t)
    (fun t ↦ sum_protocolStrategy halg rHist t) hT hrealReg
  have hdiv : ε * T / T = ε := mul_div_cancel_right₀ ε hTpos.ne'
  rw [hdiv] at hce
  exact hce

/-- **Lemma `lem:protocol` (general form)**: if every player's causal online algorithm guarantees
`(ε / 2) * T` swap regret on `[0, 1]`-bounded rewards, then Figure 1 with `K > 0` samples per
round outputs an `ε`-approximate correlated equilibrium with probability at least
`1 - T * (∑ i, |A i|) * 2 exp(-K ε^2 / 8)`. -/
theorem samplingProtocol_isApproxCE_prob_ge [∀ i, Nonempty (A i)]
    {G : NormalFormGame ι A} (hG : G.IsUnitBounded)
    (alg : ∀ i, (ℕ → A i → ℝ) → ℕ → A i → ℝ) (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    {T : ℕ} (hT : 0 < T) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 ≤ ε)
    (hswap : ∀ i (r : ℕ → A i → ℝ), (∀ t < T, ∀ a, r t a ∈ Set.Icc (0 : ℝ) 1) →
      swapRegret (alg i r) r T ≤ (ε / 2) * T) :
    1 - (T : ℝ) * (∑ i, (Fintype.card (A i) : ℝ)) * (2 * exp (-(K : ℝ) * ε ^ 2 / 8)) ≤
      ((samplingProtocol G alg halg T hT K).toOuterMeasure
        {σ | G.IsApproxCE ε σ}).toReal := by
  refine one_sub_le_toOuterMeasure_of_compl_le _ _ ?_
  unfold samplingProtocol
  rw [PMF.toOuterMeasure_map_apply]
  have hsub : (protocolOutput alg halg T hT ⁻¹' {σ | G.IsApproxCE ε σ}ᶜ) ∩
      (samplingProtocolHist G alg halg K T).support ⊆
      {rHist | ¬ GoodHist G alg (ε / 4) T rHist} := by
    rintro rHist ⟨hnot, hsupp⟩ hgood
    apply hnot
    refine protocolOutput_isApproxCE_of_good halg hT hgood fun i ↦ ?_
    have hmem : ∀ s < T, ∀ a, rHist s i a ∈ Set.Icc (0 : ℝ) 1 :=
      fun s _ a ↦ samplingProtocolHist_support_mem_Icc hG alg halg K T hsupp s i a
    have hclamp : ∀ t < T,
        protocolStrategy alg rHist t i = alg i (fun s ↦ rHist s i) t := fun t ht ↦ by
      exact (halg i).congr (fun s _ b ↦ clampUnit_mem_Icc rHist s i b) fun s hs ↦ by
        funext b
        exact clampUnit_eq_of_mem_Icc (hmem s (lt_trans hs ht) b)
    rw [swapRegret_congr hclamp (fun _ _ ↦ rfl)]
    exact hswap i (fun s ↦ rHist s i) hmem
  have hcompl_eq : (samplingProtocolHist G alg halg K T).toOuterMeasure
      (protocolOutput alg halg T hT ⁻¹' {σ | G.IsApproxCE ε σ}ᶜ) =
      (samplingProtocolHist G alg halg K T).toOuterMeasure
        ((protocolOutput alg halg T hT ⁻¹' {σ | G.IsApproxCE ε σ}ᶜ) ∩
          (samplingProtocolHist G alg halg K T).support) := by
    exact (samplingProtocolHist G alg halg K T).toOuterMeasure_apply_eq_of_inter_support_eq
      (by rw [Set.inter_assoc, Set.inter_self])
  rw [hcompl_eq]
  have hfail := samplingProtocolHist_failure_le hG alg halg hK (show 0 ≤ ε / 4 by linarith) T
  have hexp : -2 * (K : ℝ) * (ε / 4) ^ 2 = -(K : ℝ) * ε ^ 2 / 8 := by ring
  rw [hexp] at hfail
  exact (toOuterMeasure_mono_toReal _ hsub).trans hfail

end SamplingProtocol

/-! ### Explicit Parameter Bounds and Lemma `lem:protocol` -/

section ProtocolParams

/-- Sample count per round `K = max 1 ⌈8 * (2 C + 4) * (log (m * n))^2 / ε^3⌉` (`fig:algo`). -/
noncomputable def protocolSamples (C : ℝ) (m n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (8 * (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3))

theorem protocolSamples_pos (C : ℝ) (m n : ℕ) (ε : ℝ) : 0 < protocolSamples C m n ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

/-- Helper: `exp (a / ε) ≤ (log x) ^ (16 * a / ε)` whenever `3 ≤ x`, `0 ≤ a`, `0 < ε`. -/
theorem exp_div_le_log_rpow {x a ε : ℝ} (hx : 3 ≤ x) (ha : 0 ≤ a) (hε : 0 < ε) :
    exp (a / ε) ≤ (log x) ^ (16 * a / ε) := by
  have hlog_pos : 0 < log x := log_pos (by linarith)
  have hloglog : (1 / 16 : ℝ) ≤ log (log x) := one_div_sixteen_le_log_log hx
  rw [rpow_def_of_pos hlog_pos]
  refine exp_le_exp.mpr ?_
  have h1 : a / ε = (16 * a / ε) * (1 / 16) := by ring
  rw [h1]
  have hnonneg : 0 ≤ 16 * a / ε := by positivity
  nlinarith

/-- Helper: for any `C > 0`, `m ≥ 1`, `n ≥ 3`, `ε ∈ (0, 1]`, if `T ≤ (log n)^(2 C / ε)`, then
`T * (m * n) * 2 * exp (-K * ε^2 / 8) ≤ (m * n) ^ (-log (m * n) / ε)`. -/
theorem protocol_failure_le_superpoly {C : ℝ} (hC : 0 < C) {m n T : ℕ}
    (hm : 1 ≤ m) (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hT : (T : ℝ) ≤ (log (n : ℝ)) ^ (2 * C / ε)) :
    (T : ℝ) * ((m : ℝ) * (n : ℝ)) *
        (2 * exp (-(protocolSamples C m n ε : ℝ) * ε ^ 2 / 8)) ≤
      ((m * n : ℕ) : ℝ) ^ (-log ((m * n : ℕ) : ℝ) / ε) := by
  have hmn3 : 3 ≤ m * n := by nlinarith
  have hmn_pos : (0 : ℝ) < (m * n : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlog_mn_pos : 0 < log ((m * n : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < m * n by omega))
  have hlog_mn_gt1 : (1 : ℝ) < log ((m * n : ℕ) : ℝ) := by
    have h1 := one_div_sixteen_le_log_log (x := ((m * n : ℕ) : ℝ)) (by exact_mod_cast hmn3)
    exact (Real.log_pos_iff hlog_mn_pos.le).mp (by linarith)
  have hlog_n_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_n_le : log (n : ℝ) ≤ log ((m * n : ℕ) : ℝ) :=
    log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_mul_of_pos_left n hm)
  have hKge : 8 * (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 ≤
      (protocolSamples C m n ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hKexp : (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ≤
      (protocolSamples C m n ε : ℝ) * ε ^ 2 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hKge (show (0 : ℝ) ≤ ε ^ 2 / 8 by positivity)
    have hsimp : 8 * (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 * (ε ^ 2 / 8) =
        (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by
      field_simp
    linarith
  have hT_le_exp : (T : ℝ) ≤ exp ((2 * C / ε) * (log ((m * n : ℕ) : ℝ)) ^ 2) := by
    have h1 : (T : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (2 * C / ε) :=
      hT.trans (rpow_le_rpow hlog_n_pos.le hlog_n_le (by positivity))
    rw [rpow_def_of_pos hlog_mn_pos] at h1
    refine h1.trans (exp_le_exp.mpr ?_)
    have hloglog : log (log ((m * n : ℕ) : ℝ)) ≤ log ((m * n : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos hlog_mn_pos).trans (by linarith)
    have hsq : log ((m * n : ℕ) : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hCpos : 0 ≤ 2 * C / ε := by positivity
    nlinarith
  have h2mn_le : 2 * ((m : ℝ) * (n : ℝ)) ≤ exp (2 * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε) := by
    have h2le : (2 : ℝ) * ((m : ℝ) * (n : ℝ)) ≤ ((m * n : ℕ) : ℝ) ^ 2 := by
      have hcast : ((m * n : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) := by push_cast; rfl
      rw [hcast]
      have h3 : (3 : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hmn3
      nlinarith
    have hpow_eq : ((m * n : ℕ) : ℝ) ^ 2 = exp (2 * log ((m * n : ℕ) : ℝ)) := by
      rw [← exp_log hmn_pos, ← exp_nat_mul]
      simp
    rw [hpow_eq] at h2le
    refine h2le.trans (exp_le_exp.mpr ?_)
    have hsq : log ((m * n : ℕ) : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hdiv : (log ((m * n : ℕ) : ℝ)) ^ 2 ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    have h2div : 2 * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε =
        2 * ((log ((m * n : ℕ) : ℝ)) ^ 2 / ε) := by ring
    linarith
  have hprod : (T : ℝ) * ((m : ℝ) * (n : ℝ)) *
        (2 * exp (-(protocolSamples C m n ε : ℝ) * ε ^ 2 / 8)) =
      (T : ℝ) * (2 * ((m : ℝ) * (n : ℝ))) *
        exp (-(protocolSamples C m n ε : ℝ) * ε ^ 2 / 8) := by ring
  rw [hprod, rpow_def_of_pos hmn_pos]
  have h1 := mul_le_mul hT_le_exp h2mn_le (by positivity) (exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right h1
    (exp_pos (-(protocolSamples C m n ε : ℝ) * ε ^ 2 / 8)).le
  refine h2.trans ?_
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.mpr ?_
  have hrew1 : (2 * C / ε) * (log ((m * n : ℕ) : ℝ)) ^ 2 +
      2 * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε =
      (2 * C + 2) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by ring
  have hrew2 : log ((m * n : ℕ) : ℝ) * (-log ((m * n : ℕ) : ℝ) / ε) =
      -((log ((m * n : ℕ) : ℝ)) ^ 2 / ε) := by ring
  rw [hrew1, hrew2]
  have hpos_sq : 0 ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by positivity
  have hneg : -(protocolSamples C m n ε : ℝ) * ε ^ 2 / 8 =
      -((protocolSamples C m n ε : ℝ) * ε ^ 2 / 8) := by ring
  rw [hneg]
  have hgap : (2 * C + 2) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε +
      (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ≤
      (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by
    have : (2 * C + 4) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε -
        ((2 * C + 2) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε +
          (log ((m * n : ℕ) : ℝ)) ^ 2 / ε) = (log ((m * n : ℕ) : ℝ)) ^ 2 / ε := by ring
    linarith
  linarith

/-- Upper bound `protocolSamples C m n ε ≤ (log (m * n)) ^ (16 * (8 * (2 C + 4) + 5) / ε)` for
`m ≥ 1, n ≥ 3, ε ∈ (0, 1]`. -/
theorem protocolSamples_le_log_pow {C : ℝ} (hC : 0 < C) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (protocolSamples C m n ε : ℝ) ≤
      (log ((m * n : ℕ) : ℝ)) ^ ((16 * (8 * (2 * C + 4) + 5) + 2) / ε) := by
  have hmn3 : 3 ≤ m * n := by nlinarith
  have hmn3R : (3 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn3
  have hlog_pos : 0 < log ((m * n : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < m * n by omega))
  have hlog_gt1 : (1 : ℝ) < log ((m * n : ℕ) : ℝ) := by
    have h1 := one_div_sixteen_le_log_log hmn3R
    exact (Real.log_pos_iff hlog_pos.le).mp (by linarith)
  set A : ℝ := 8 * (2 * C + 4)
  have hApos : 0 < A := by positivity
  have hK_le : (protocolSamples C m n ε : ℝ) ≤
      (A + 1) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 := by
    have hmax : (protocolSamples C m n ε : ℝ) =
        max (1 : ℝ) (Nat.ceil (A * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3) : ℝ) := by
      simp only [protocolSamples, A, Nat.cast_max, Nat.cast_one]
    rw [hmax]
    have h1le : (1 : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 := by
      rw [le_div_iff₀ (pow_pos hε0 3)]
      have hsq : (1 : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ 2 := by nlinarith
      have hcube : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
      linarith
    have hsplit : (A + 1) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 =
        A * ((log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3) + (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 := by ring
    refine max_le (by nlinarith) ?_
    have hceil := (Nat.ceil_lt_add_one (a := A * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3)
      (by positivity)).le
    have hsplit2 : A * ((log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3) =
        A * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 := by ring
    linarith
  have hA_exp : A + 1 ≤ exp ((A + 1) / ε) := by
    have h1 : A + 1 ≤ exp (A + 1) := (Real.add_one_le_exp (A + 1)).trans' (by linarith)
    have h2 : A + 1 ≤ (A + 1) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    exact h1.trans (exp_le_exp.mpr h2)
  have hinv_exp : (1 / ε) ^ 3 ≤ exp (3 / ε) := by
    have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
    calc (1 / ε) ^ 3 ≤ (exp (1 / ε)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = exp (3 / ε) := by rw [← exp_nat_mul]; congr 1; ring
  have hprod_exp : (A + 1) * (1 / ε) ^ 3 ≤ exp ((A + 5) / ε) := by
    calc (A + 1) * (1 / ε) ^ 3
        ≤ exp ((A + 1) / ε) * exp (3 / ε) :=
          mul_le_mul hA_exp hinv_exp (by positivity) (exp_pos _).le
      _ = exp ((A + 4) / ε) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp ((A + 5) / ε) := exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hε0]; linarith)
  have hlog2 : (log ((m * n : ℕ) : ℝ)) ^ 2 ≤ (log ((m * n : ℕ) : ℝ)) ^ (2 / ε) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hlog_gt1.le (by rw [le_div_iff₀ hε0]; norm_num; linarith)
  calc (protocolSamples C m n ε : ℝ)
      ≤ (A + 1) * (log ((m * n : ℕ) : ℝ)) ^ 2 / ε ^ 3 := hK_le
    _ = ((A + 1) * (1 / ε) ^ 3) * (log ((m * n : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ exp ((A + 5) / ε) * (log ((m * n : ℕ) : ℝ)) ^ (2 / ε) :=
        mul_le_mul hprod_exp hlog2 (by positivity) (exp_pos _).le
    _ ≤ (log ((m * n : ℕ) : ℝ)) ^ (16 * (A + 5) / ε) * (log ((m * n : ℕ) : ℝ)) ^ (2 / ε) :=
        mul_le_mul_of_nonneg_right (exp_div_le_log_rpow hmn3R (by positivity) hε0) (by positivity)
    _ = (log ((m * n : ℕ) : ℝ)) ^ ((16 * (A + 5) + 2) / ε) := by
        rw [← rpow_add hlog_pos]
        congr 1
        ring

/-- **Lemma `lem:protocol` (`arXiv:2310.19647`, Section 4)**: for any `m ≥ 1` players, `n ≥ 3`
actions per player, and `ε ∈ (0, 1]`, running Figure 1 (`samplingProtocol`) with
`fastSwapRegretAlg (ε / 2)` for `T = fastSwapRegretT n (ε / 2) ≤ (log n)^{O(1/ε)}` rounds and
`K = O((log (m * n))^2 / ε^3)` samples per round outputs an `ε`-approximate correlated
equilibrium with probability at least `1 - (m * n)^{-log (m * n) / ε}` (hence
`1 - 1 / (m * n)^{ω(1)}`). -/
theorem exists_samplingProtocol_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 1 ≤ m → 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (T K : ℕ) (hT : 0 < T)
          (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
          (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)),
          (T : ℝ) ≤ (log (n : ℝ)) ^ (C / ε) ∧
          (K : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (C / ε) ∧
          ∀ (G : NormalFormGame (Fin m) (fun _ ↦ Fin n)), G.IsUnitBounded →
            1 - ((m * n : ℕ) : ℝ) ^ (-log ((m * n : ℕ) : ℝ) / ε) ≤
              ((samplingProtocol G alg halg T hT K).toOuterMeasure
                {σ | G.IsApproxCE ε σ}).toReal := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := fastSwapRegretT_le_log_pow
  set C : ℝ := max (2 * C₀) (16 * (8 * (2 * C₀ + 4) + 5) + 2)
  refine ⟨C, by positivity, fun m n hm hn ε hε0 hε1 ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set T := fastSwapRegretT n (ε / 2)
  set K := protocolSamples C₀ m n ε
  have hTpos : 0 < T := fastSwapRegretT_pos n (ε / 2)
  have hKpos : 0 < K := protocolSamples_pos C₀ m n ε
  have hT_C₀ : (T : ℝ) ≤ (log (n : ℝ)) ^ (2 * C₀ / ε) := by
    have h := hC₀ hn (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
    simpa only [div_div_eq_mul_div, mul_comm (2 : ℝ) C₀] using h
  have hlog_n_gt1 : (1 : ℝ) < log (n : ℝ) := by
    have h1 := one_div_sixteen_le_log_log (x := (n : ℝ)) (by exact_mod_cast hn)
    have hpos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (Real.log_pos_iff hpos.le).mp (by linarith)
  have hlog_mn_gt1 : (1 : ℝ) < log ((m * n : ℕ) : ℝ) := by
    have hmn3 : 3 ≤ m * n := by nlinarith
    have h1 := one_div_sixteen_le_log_log (x := ((m * n : ℕ) : ℝ)) (by exact_mod_cast hmn3)
    have hpos : 0 < log ((m * n : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < m * n by omega))
    exact (Real.log_pos_iff hpos.le).mp (by linarith)
  refine ⟨T, K, hTpos, fun _ ↦ fastSwapRegretAlg (ε / 2),
    fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2), ?_, ?_, fun G hG ↦ ?_⟩
  · exact hT_C₀.trans (rpow_le_rpow_of_exponent_le hlog_n_gt1.le
      (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le))
  · exact (protocolSamples_le_log_pow hC₀pos hm hn hε0 hε1).trans
      (rpow_le_rpow_of_exponent_le hlog_mn_gt1.le
        (div_le_div_of_nonneg_right (le_max_right _ _) hε0.le))
  · have hswap : ∀ i : Fin m, ∀ (r : ℕ → Fin n → ℝ),
        (∀ t < T, ∀ a, r t a ∈ Set.Icc (0 : ℝ) 1) →
        swapRegret (fastSwapRegretAlg (ε / 2) r) r T ≤ (ε / 2) * T := fun _ r hr ↦ by
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hmain := fastSwapRegretAlg_swapRegret_le (ι := Fin n) (by omega)
        (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
        (by simpa only [hcard] using hr)
      simpa only [hcard] using hmain
    have hprob := samplingProtocol_isApproxCE_prob_ge hG
      (fun _ ↦ fastSwapRegretAlg (ε / 2))
      (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
      hTpos hKpos hε0.le hswap
    have hsumcard : ∑ _i : Fin m, (Fintype.card (Fin n) : ℝ) = (m : ℝ) * (n : ℝ) := by
      simp
    rw [hsumcard] at hprob
    have hfail := protocol_failure_le_superpoly hC₀pos hm hn hε0 hε1 hT_C₀
    linarith

end ProtocolParams

/-! ### Corollary 2 (`cor:query`): Query Complexity of Approximate Correlated Equilibria -/

section QueryComplexity

/-- A randomized payoff-query algorithm for an `m`-player game with action sets `A i` and output
type `Z` (`cor:query`). The algorithm cannot inspect `G.utility` directly; it may only submit
oracle queries `query i a cont` receiving `G.utility i a`, draw from explicit finite distributions
`sample k d cont`, and terminate with `output z`. -/
inductive RandPayoffQueryAlg (ι : Type*) (A : ι → Type*) (Z : Type*) : Type _
  | output (z : Z)
  | query (i : ι) (a : ∀ j, A j) (cont : ℝ → RandPayoffQueryAlg ι A Z)
  | sample (k : ℕ) (d : PMF (Fin k)) (cont : Fin k → RandPayoffQueryAlg ι A Z)

namespace RandPayoffQueryAlg

/-- Semantics of executing a `RandPayoffQueryAlg` against oracle `G.utility`, returning the
resulting output distribution `PMF Z`. -/
noncomputable def eval {ι : Type*} {A : ι → Type*} {Z : Type*}
    (G : NormalFormGame ι A) : RandPayoffQueryAlg ι A Z → PMF Z
  | output z => PMF.pure z
  | query i a cont => (cont (G.utility i a)).eval G
  | sample _ d cont => d.bind fun x ↦ (cont x).eval G

/-- Worst-case query-depth bound: `HasQueryDepth q Q` asserts that along every branch of oracle
answers and random outcomes, `Q` makes at most `q` payoff queries. -/
def HasQueryDepth {ι : Type*} {A : ι → Type*} {Z : Type*} :
    ℕ → RandPayoffQueryAlg ι A Z → Prop
  | _, output _ => True
  | 0, query _ _ _ => False
  | q + 1, query _ _ cont => ∀ v : ℝ, HasQueryDepth q (cont v)
  | q, sample _ _ cont => ∀ x, HasQueryDepth q (cont x)

theorem HasQueryDepth.mono {ι : Type*} {A : ι → Type*} {Z : Type*}
    {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {Q : RandPayoffQueryAlg ι A Z}
    (h : HasQueryDepth q₁ Q) : HasQueryDepth q₂ Q := by
  induction Q generalizing q₁ q₂ with
  | output z => trivial
  | query i a cont ih =>
    cases q₁ with
    | zero => exact False.elim h
    | succ q₁ =>
      cases q₂ with
      | zero => omega
      | succ q₂ => exact fun v ↦ ih v (by omega) (h v)
  | sample k d cont ih =>
    exact fun x ↦ ih x hq (h x)

/-- Sample from a finite `PMF α` via `Fintype.equivFin α`, making zero payoff queries. -/
noncomputable def sampleFinFintype {ι : Type*} {A : ι → Type*} {α Z : Type*} [Fintype α]
    (d : PMF α) (cont : α → RandPayoffQueryAlg ι A Z) : RandPayoffQueryAlg ι A Z :=
  let e := Fintype.equivFin α
  sample (Fintype.card α) (d.map e) fun k ↦ cont (e.symm k)

theorem eval_sampleFinFintype {ι : Type*} {A : ι → Type*} {α Z : Type*} [Fintype α]
    (G : NormalFormGame ι A) (d : PMF α) (cont : α → RandPayoffQueryAlg ι A Z) :
    (sampleFinFintype d cont).eval G = d.bind fun x ↦ (cont x).eval G := by
  unfold sampleFinFintype
  rw [eval, PMF.bind_map]
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem hasQueryDepth_sampleFinFintype {ι : Type*} {A : ι → Type*} {α Z : Type*} [Fintype α]
    {q : ℕ} {d : PMF α} {cont : α → RandPayoffQueryAlg ι A Z}
    (h : ∀ x, HasQueryDepth q (cont x)) :
    HasQueryDepth q (sampleFinFintype d cont) := by
  unfold sampleFinFintype HasQueryDepth
  exact fun _ ↦ h _

/-- Query a list of `(player, profile)` pairs sequentially, accumulating the answers as a list
in reverse order (or passing an array/function accumulator). -/
noncomputable def queryBatch {ι : Type*} {A : ι → Type*} {Z : Type*} :
    (l : List (ι × (∀ j, A j))) →
      ((List ℝ) → RandPayoffQueryAlg ι A Z) → RandPayoffQueryAlg ι A Z
  | [], cont => cont []
  | (i, a) :: rest, cont =>
      query i a fun v ↦ queryBatch rest fun vs ↦ cont (v :: vs)

theorem eval_queryBatch {ι : Type*} {A : ι → Type*} {Z : Type*}
    (G : NormalFormGame ι A) (l : List (ι × (∀ j, A j)))
    (cont : List ℝ → RandPayoffQueryAlg ι A Z) :
    (queryBatch l cont).eval G =
      (cont (l.map fun p ↦ G.utility p.1 p.2)).eval G := by
  induction l generalizing cont with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    exact ih (fun vs ↦ cont (G.utility i a :: vs))

theorem hasQueryDepth_queryBatch {ι : Type*} {A : ι → Type*} {Z : Type*}
    (l : List (ι × (∀ j, A j))) {q : ℕ} {cont : List ℝ → RandPayoffQueryAlg ι A Z}
    (h : ∀ vs, HasQueryDepth q (cont vs)) :
    HasQueryDepth (l.length + q) (queryBatch l cont) := by
  induction l generalizing cont with
  | nil => simpa [queryBatch] using h []
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    simp only [queryBatch, List.length_cons, Nat.succ_add, HasQueryDepth]
    intro v
    exact ih fun vs ↦ h (v :: vs)

/-- Query `K` payoffs `G.utility i (update (samples k) i a)` for a fixed `(i, a)` and pass their
average to `cont`, making exactly `K` payoff queries. -/
noncomputable def queryAvg {ι : Type*} {A : ι → Type*} [DecidableEq ι] {Z : Type*}
    {K : ℕ} (samples : Fin K → ∀ j, A j) (i : ι) (a : A i)
    (cont : ℝ → RandPayoffQueryAlg ι A Z) : RandPayoffQueryAlg ι A Z :=
  queryBatch ((List.finRange K).map fun k ↦ (i, update (samples k) i a)) fun vs ↦
    cont (vs.sum / K)

theorem eval_queryAvg {ι : Type*} {A : ι → Type*} [DecidableEq ι] {Z : Type*}
    (G : NormalFormGame ι A) {K : ℕ} (samples : Fin K → ∀ j, A j) (i : ι) (a : A i)
    (cont : ℝ → RandPayoffQueryAlg ι A Z) :
    (queryAvg samples i a cont).eval G = (cont (estReward G samples i a)).eval G := by
  unfold queryAvg
  rw [eval_queryBatch, List.map_map]
  simp only [Function.comp_def]
  have hsum : ((List.finRange K).map (fun k ↦ G.utility i (update (samples k) i a))).sum =
      ∑ k : Fin K, G.utility i (update (samples k) i a) := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  rfl

theorem hasQueryDepth_queryAvg {ι : Type*} {A : ι → Type*} [DecidableEq ι] {Z : Type*}
    {K q : ℕ} (samples : Fin K → ∀ j, A j) (i : ι) (a : A i)
    {cont : ℝ → RandPayoffQueryAlg ι A Z} (h : ∀ v, HasQueryDepth q (cont v)) :
    HasQueryDepth (K + q) (queryAvg samples i a cont) := by
  unfold queryAvg
  have hlen : ((List.finRange K).map fun k ↦ (i, update (samples k) i a)).length = K := by
    simp
  have hb := hasQueryDepth_queryBatch
    ((List.finRange K).map fun k ↦ (i, update (samples k) i a))
    (cont := fun vs ↦ cont (vs.sum / K)) (fun _ ↦ h _)
  rwa [hlen] at hb

/-- Auxiliary recursive helper for `queryRoundEst`. -/
noncomputable def queryRoundEstGo {m n K : ℕ} {Z : Type*}
    (samples : Fin K → Fin m → Fin n)
    (cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z) :
    List (Fin m × Fin n) → (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z
  | [], acc => cont acc
  | (i, a) :: rest, acc =>
      queryAvg samples i a fun v ↦
        queryRoundEstGo samples cont rest (fun i' a' ↦ if i' = i ∧ a' = a then v else acc i' a')

/-- Query empirical rewards for every `(i, a) ∈ Fin m × Fin n` from `samples`, making `m * n * K`
payoff queries. -/
noncomputable def queryRoundEst {m n K : ℕ} {Z : Type*}
    (samples : Fin K → Fin m → Fin n)
    (cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z) :
    RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z :=
  queryRoundEstGo samples cont
    ((List.finRange m).flatMap fun i ↦ (List.finRange n).map fun a ↦ (i, a)) (fun _ _ ↦ 0)

theorem eval_queryRoundEstGo {m n K : ℕ} {Z : Type*}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n)) (samples : Fin K → Fin m → Fin n)
    (cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z)
    (pairs : List (Fin m × Fin n)) (acc : Fin m → Fin n → ℝ)
    (hacc : ∀ i a, (i, a) ∉ pairs → acc i a = estReward G samples i a) :
    (queryRoundEstGo samples cont pairs acc).eval G =
      (cont (estReward G samples)).eval G := by
  induction pairs generalizing acc with
  | nil =>
    have heq : acc = estReward G samples := by
      funext i a
      exact hacc i a (by simp)
    simp only [queryRoundEstGo, heq]
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    simp only [queryRoundEstGo]
    rw [eval_queryAvg]
    refine ih _ fun i' a' hnot ↦ ?_
    by_cases hia : i' = i ∧ a' = a
    · rcases hia with ⟨rfl, rfl⟩
      simp
    · simp only [hia, ↓reduceIte]
      exact hacc i' a' fun hmem ↦ by
        rcases List.mem_cons.mp hmem with h1 | h2
        · exact hia ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
        · exact hnot h2

theorem eval_queryRoundEst {m n K : ℕ} {Z : Type*}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n)) (samples : Fin K → Fin m → Fin n)
    (cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z) :
    (queryRoundEst samples cont).eval G = (cont (estReward G samples)).eval G := by
  unfold queryRoundEst
  refine eval_queryRoundEstGo G samples cont _ _ fun i a hnot ↦ ?_
  exfalso
  apply hnot
  simp [List.mem_flatMap, List.mem_map, List.mem_finRange]

theorem hasQueryDepth_queryRoundEstGo {m n K q : ℕ} {Z : Type*}
    (samples : Fin K → Fin m → Fin n)
    {cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z}
    (h : ∀ r, HasQueryDepth q (cont r))
    (pairs : List (Fin m × Fin n)) (acc : Fin m → Fin n → ℝ) :
    HasQueryDepth (pairs.length * K + q) (queryRoundEstGo samples cont pairs acc) := by
  induction pairs generalizing acc with
  | nil => simpa [queryRoundEstGo] using h acc
  | cons p rest ih =>
    rcases p with ⟨i, a⟩
    simp only [queryRoundEstGo, List.length_cons]
    have hrew : (rest.length + 1) * K + q = K + (rest.length * K + q) := by ring
    rw [hrew]
    exact hasQueryDepth_queryAvg samples i a fun _ ↦ ih _

theorem hasQueryDepth_queryRoundEst {m n K q : ℕ} {Z : Type*}
    (samples : Fin K → Fin m → Fin n)
    {cont : (Fin m → Fin n → ℝ) → RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) Z}
    (h : ∀ r, HasQueryDepth q (cont r)) :
    HasQueryDepth (m * n * K + q) (queryRoundEst samples cont) := by
  unfold queryRoundEst
  have hlen : ((List.finRange m).flatMap fun i ↦
      (List.finRange n).map fun a ↦ (i, a)).length = m * n := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
  have hb := hasQueryDepth_queryRoundEstGo samples h
    ((List.finRange m).flatMap fun i ↦ (List.finRange n).map fun a ↦ (i, a)) (fun _ _ ↦ 0)
  rwa [hlen] at hb

/-- Auxiliary recursive loop for `protocolQueryAlg`. -/
noncomputable def protocolQueryAlgGo (m n : ℕ)
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    ℕ → (ℕ → Fin m → Fin n → ℝ) →
      RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) (Convexity.StdSimplex ℝ (Fin m → Fin n))
  | 0, rHist => output (protocolOutput alg halg T hT rHist)
  | rem + 1, rHist =>
      let t := T - (rem + 1)
      sampleFinFintype
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦
          productPMF (protocolStrategy_nonneg halg rHist t)
            (sum_protocolStrategy halg rHist t))
        fun samples ↦
          queryRoundEst samples fun rEst ↦
            protocolQueryAlgGo m n alg halg T hT K rem (update rHist t rEst)

/-- Complete `T`-round randomized payoff-query decision tree executing Figure 1 (`fig:algo`).
Constructed purely from `(m, n, alg, T, K)` without access to `G`. -/
noncomputable def protocolQueryAlg (m n : ℕ)
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n) (Convexity.StdSimplex ℝ (Fin m → Fin n)) :=
  protocolQueryAlgGo m n alg halg T hT K T (fun _ _ _ ↦ 0)

theorem eval_protocolQueryAlgGo {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    ∀ (rem : ℕ), rem ≤ T →
      (samplingProtocolHist G alg halg K (T - rem)).bind
          (fun rHist ↦ (protocolQueryAlgGo m n alg halg T hT K rem rHist).eval G) =
        samplingProtocol G alg halg T hT K
  | 0, _ => by
    simp only [Nat.sub_zero, protocolQueryAlgGo, eval, samplingProtocol, PMF.map]
    rfl
  | rem + 1, _hrem => by
    have hstep_eq : T - rem = (T - (rem + 1)) + 1 := by omega
    have ih := eval_protocolQueryAlgGo G alg halg T hT K rem (by omega)
    rw [← ih, hstep_eq]
    conv_rhs => rw [samplingProtocolHist]
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun rHist ↦ ?_)
    simp only [protocolQueryAlgGo]
    rw [eval_sampleFinFintype, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun samples ↦ ?_)
    rw [eval_queryRoundEst]
    rfl

theorem eval_protocolQueryAlg {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    (protocolQueryAlg m n alg halg T hT K).eval G =
      samplingProtocol G alg halg T hT K := by
  have h := eval_protocolQueryAlgGo G alg halg T hT K T le_rfl
  simpa only [Nat.sub_self, samplingProtocolHist, PMF.pure_bind, protocolQueryAlg] using h

theorem hasQueryDepth_protocolQueryAlgGo {m n : ℕ}
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    ∀ (rem : ℕ) (rHist : ℕ → Fin m → Fin n → ℝ),
      HasQueryDepth (rem * (m * n * K)) (protocolQueryAlgGo m n alg halg T hT K rem rHist)
  | 0, _ => trivial
  | rem + 1, rHist => by
    simp only [protocolQueryAlgGo]
    refine hasQueryDepth_sampleFinFintype fun samples ↦ ?_
    have hrew : (rem + 1) * (m * n * K) = m * n * K + rem * (m * n * K) := by ring
    rw [hrew]
    exact hasQueryDepth_queryRoundEst samples fun rEst ↦
      hasQueryDepth_protocolQueryAlgGo alg halg T hT K rem _

theorem hasQueryDepth_protocolQueryAlg {m n : ℕ}
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K : ℕ) :
    HasQueryDepth (T * (m * n * K)) (protocolQueryAlg m n alg halg T hT K) :=
  hasQueryDepth_protocolQueryAlgGo alg halg T hT K T _

end RandPayoffQueryAlg

/-- **Corollary 2 (`cor:query`, Query complexity of approximate CE)** (`arXiv:2310.19647`,
Section 4.1): for any `m ≥ 1` players, `n ≥ 3` actions, and `ε ∈ (0, 1]`, there exists a
randomized payoff-query algorithm (independent of the game utilities) making at most
`m * n * (log (m * n))^{O(1/ε)}` queries that outputs an `ε`-approximate correlated equilibrium
with probability at least `1 - (m * n)^{-log (m * n) / ε}` (`1 - 1 / (m * n)^{ω(1)}`). -/
theorem exists_queryAlg_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 1 ≤ m → 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∃ (Q : RandPayoffQueryAlg (Fin m) (fun _ ↦ Fin n)
            (Convexity.StdSimplex ℝ (Fin m → Fin n))) (q : ℕ),
          (q : ℝ) ≤ (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (C / ε) ∧
          Q.HasQueryDepth q ∧
          ∀ (G : NormalFormGame (Fin m) (fun _ ↦ Fin n)), G.IsUnitBounded →
            1 - ((m * n : ℕ) : ℝ) ^ (-log ((m * n : ℕ) : ℝ) / ε) ≤
              ((Q.eval G).toOuterMeasure {σ | G.IsApproxCE ε σ}).toReal := by
  obtain ⟨C₁, hC₁pos, hprot⟩ := exists_samplingProtocol_approxCE
  refine ⟨2 * C₁, by positivity, fun m n hm hn ε hε0 hε1 ↦ ?_⟩
  obtain ⟨T, K, hT, alg, halg, hTle, hKle, hprob⟩ := hprot m n hm hn ε hε0 hε1
  refine ⟨RandPayoffQueryAlg.protocolQueryAlg m n alg halg T hT K, T * (m * n * K), ?_,
    RandPayoffQueryAlg.hasQueryDepth_protocolQueryAlg alg halg T hT K, fun G hG ↦ ?_⟩
  · have hlog_n_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_mn_pos : 0 < log ((m * n : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < m * n by nlinarith))
    have hlog_le : log (n : ℝ) ≤ log ((m * n : ℕ) : ℝ) :=
      log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_mul_of_pos_left n hm)
    have hT_mn : (T : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (C₁ / ε) :=
      hTle.trans (rpow_le_rpow hlog_n_pos.le hlog_le (by positivity))
    have hTK : (T : ℝ) * (K : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (2 * C₁ / ε) := by
      calc (T : ℝ) * (K : ℝ)
          ≤ (log ((m * n : ℕ) : ℝ)) ^ (C₁ / ε) * (log ((m * n : ℕ) : ℝ)) ^ (C₁ / ε) :=
            mul_le_mul hT_mn hKle (Nat.cast_nonneg K) (by positivity)
        _ = (log ((m * n : ℕ) : ℝ)) ^ (2 * C₁ / ε) := by
            rw [← rpow_add hlog_mn_pos]
            congr 1
            ring
    have hcast : ((T * (m * n * K) : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) * ((T : ℝ) * (K : ℝ)) := by
      push_cast
      ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hTK (by positivity)
  · rw [RandPayoffQueryAlg.eval_protocolQueryAlg]
    exact hprob G hG

end QueryComplexity

/-! ### Corollary 4 (`cor:computational-CE`): Computational Complexity in `TimeM ℕ` -/

section ComputationalComplexity

/-- Per-round strategy-update computational cost across all `m` players:
- In the Multi-scale MWU regime (`1 / log n ≤ ε / 2`), each of the `m` players updates
  `2 ^ multiScaleS (ε / 2) = O(1 / ε)` threads across `n` actions: cost `m * n * 2^S`.
- In the tiny-`ε` Blum–Mansour regime (`ε / 2 < 1 / log n`), each of the `m` players updates
  `n` Hedge copies (`n^2` operations) and solves an `n × n` linear stationary system (`n^3`
  operations): cost `m * (n^2 + n^3)`. -/
noncomputable def protocolUpdateCost (m n : ℕ) (ε : ℝ) : ℕ :=
  if 1 / log (n : ℝ) ≤ ε / 2 then
    m * n * 2 ^ multiScaleS (ε / 2)
  else
    m * (n ^ 2 + n ^ 3)

/-- `TimeM ℕ`-instrumented history execution of Figure 1 (`fig:algo`): in each round, charges
`m * n * K` for shared action-profile sampling, `m * n * K` for empirical reward estimation, and
`stepCost` for updating all `m` players' online algorithms (`cor:computational-CE`,
`main.tex:811–813`). -/
noncomputable def samplingProtocolTimedHist {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (K stepCost : ℕ) : ℕ → PMF (TimeM ℕ (ℕ → Fin m → Fin n → ℝ))
  | 0 => PMF.pure (pure (fun _ _ _ ↦ 0))
  | t + 1 =>
      (samplingProtocolTimedHist G alg halg K stepCost t).bind fun tm ↦
        (Cslib.Probability.PMF.pi fun _ : Fin K ↦
          productPMF (protocolStrategy_nonneg halg tm.ret t)
            (sum_protocolStrategy halg tm.ret t)).map fun samples ↦ do
          let rHist ← tm
          TimeM.tick (m * n * K)
          TimeM.tick (m * n * K)
          TimeM.tick stepCost
          pure (update rHist t (estReward G samples))

/-- `TimeM ℕ`-instrumented Figure 1 protocol returning both the empirical distribution and the
exact accumulated step count. -/
noncomputable def protocolTimed {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i))
    (T : ℕ) (hT : 0 < T) (K stepCost : ℕ) :
    PMF (TimeM ℕ (Convexity.StdSimplex ℝ (Fin m → Fin n))) :=
  (samplingProtocolTimedHist G alg halg K stepCost T).map fun tm ↦
    protocolOutput alg halg T hT <$> tm

theorem samplingProtocolTimedHist_map_ret {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (K stepCost : ℕ) :
    ∀ t : ℕ, (samplingProtocolTimedHist G alg halg K stepCost t).map TimeM.ret =
      samplingProtocolHist G alg halg K t
  | 0 => by simp [samplingProtocolTimedHist, samplingProtocolHist]
  | t + 1 => by
    have ih := samplingProtocolTimedHist_map_ret G alg halg K stepCost t
    simp only [samplingProtocolTimedHist, samplingProtocolHist, PMF.map_bind, PMF.map_comp, ← ih,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tm ↦ ?_)
    congr 1

theorem protocolTimed_map_ret {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K stepCost : ℕ) :
    (protocolTimed G alg halg T hT K stepCost).map TimeM.ret =
      samplingProtocol G alg halg T hT K := by
  unfold protocolTimed samplingProtocol
  rw [PMF.map_comp, ← samplingProtocolTimedHist_map_ret G alg halg K stepCost T, PMF.map_comp]
  rfl

theorem samplingProtocolTimedHist_support_time {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (K stepCost : ℕ) :
    ∀ t tm, tm ∈ (samplingProtocolTimedHist G alg halg K stepCost t).support →
      tm.time = t * (m * n * K + m * n * K + stepCost)
  | 0, tm, htm => by
    simp only [samplingProtocolTimedHist, PMF.support_pure, Set.mem_singleton_iff] at htm
    subst htm
    simp
  | t + 1, tm, htm => by
    simp only [samplingProtocolTimedHist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at htm
    obtain ⟨tmPrev, hprev, samples, _, rfl⟩ := htm
    have ih := samplingProtocolTimedHist_support_time G alg halg K stepCost t tmPrev hprev
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    rw [ih]
    ring

theorem protocolTimed_support_time {m n : ℕ}
    (G : NormalFormGame (Fin m) (fun _ ↦ Fin n))
    (alg : ∀ _i : Fin m, (ℕ → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (halg : ∀ i, IsCausalOnlineAlg 1 (alg i)) (T : ℕ) (hT : 0 < T) (K stepCost : ℕ)
    {tm : TimeM ℕ (Convexity.StdSimplex ℝ (Fin m → Fin n))}
    (htm : tm ∈ (protocolTimed G alg halg T hT K stepCost).support) :
    tm.time = T * (m * n * K + m * n * K + stepCost) := by
  simp only [protocolTimed, PMF.mem_support_map_iff] at htm
  obtain ⟨tmHist, hhist, rfl⟩ := htm
  simpa only [TimeM.time_map] using
    samplingProtocolTimedHist_support_time G alg halg K stepCost T tmHist hhist

/-- Bound on `protocolUpdateCost m n ε`: at most `m * n * (log (m * n)) ^ (80 / ε)` for all
`m ≥ 1, n ≥ 3, ε ∈ (0, 1]`. -/
theorem protocolUpdateCost_le {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (protocolUpdateCost m n ε : ℝ) ≤
      (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (80 / ε) := by
  have hmn3R : (3 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m * n by nlinarith)
  unfold protocolUpdateCost
  split_ifs with hreg
  · conv_lhs => rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpow := two_pow_multiScaleS_le (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
    have h12 : (6 : ℝ) / (ε / 2) = 12 / ε := by ring
    rw [h12] at hpow
    have h12_exp : 12 / ε ≤ exp (5 / ε) := by
      have h1 : 1 / ε ≤ exp (1 / ε) := (Real.add_one_le_exp (1 / ε)).trans' (by linarith)
      have h12_e4 : (12 : ℝ) ≤ exp (4 / ε) := by
        have h4 : (12 : ℝ) ≤ exp 4 := by
          have := Real.exp_one_gt_d9
          have hp : (2.7182818283 : ℝ) ^ 4 ≤ exp 4 := by
            rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 4
          have h12' : (12 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
          exact h12'.trans hp
        exact h4.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      calc 12 / ε = 12 * (1 / ε) := by ring
        _ ≤ exp (4 / ε) * exp (1 / ε) := mul_le_mul h12_e4 h1 (by positivity) (exp_pos _).le
        _ = exp (5 / ε) := by rw [← exp_add]; congr 1; ring
    have hexp_le := exp_div_le_log_rpow hmn3R (a := 5) (by norm_num) hε0
    have h80 : 16 * (5 : ℝ) / ε = 80 / ε := by ring
    rw [h80] at hexp_le
    exact (hpow.trans h12_exp).trans hexp_le
  · push Not at hreg
    have hlog_n_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_lt : log (n : ℝ) < 2 / ε := by
      have h1 := (lt_div_iff₀ hlog_n_pos).mp hreg
      rw [lt_div_iff₀ hε0]
      linarith
    have hn_le : (n : ℝ) ≤ exp (2 / ε) := by
      rw [← exp_log (Nat.cast_pos.mpr (by omega : 0 < n))]
      exact exp_le_exp.mpr hlog_lt.le
    have hrew : ((m * (n ^ 2 + n ^ 3) : ℕ) : ℝ) = (m : ℝ) * (n : ℝ) * ((n : ℝ) + (n : ℝ) ^ 2) := by
      push_cast
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_le : (n : ℝ) + (n : ℝ) ^ 2 ≤ exp (5 / ε) := by
      have hsq : (n : ℝ) ^ 2 ≤ exp (4 / ε) := by
        calc (n : ℝ) ^ 2 ≤ (exp (2 / ε)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
          _ = exp (4 / ε) := by rw [← exp_nat_mul]; congr 1; ring
      have h2le : (2 : ℝ) ≤ exp (1 / ε) := by
        have h1 : (2 : ℝ) ≤ 1 + 1 / ε := by
          have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
          linarith
        exact h1.trans (by linarith [Real.add_one_le_exp (1 / ε)])
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      calc (n : ℝ) + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by linarith
        _ ≤ exp (1 / ε) * exp (4 / ε) := mul_le_mul h2le hsq (by positivity) (exp_pos _).le
        _ = exp (5 / ε) := by rw [← exp_add]; congr 1; ring
    have hexp_le := exp_div_le_log_rpow hmn3R (a := 5) (by norm_num) hε0
    have h80 : 16 * (5 : ℝ) / ε = 80 / ε := by ring
    rw [h80] at hexp_le
    exact hsum_le.trans hexp_le

/-- **Corollary 4 (`cor:computational-CE`, Computational complexity of approximate CE)**
(`arXiv:2310.19647`, Section 4.3): for any `m ≥ 1` players, `n ≥ 3` actions, and `ε ∈ (0, 1]`,
there exists a randomized `TimeM ℕ` algorithm whose worst-case runtime on every draw is at most
`m * n * (log (m * n))^{O(1/ε)}` and whose returned distribution is an `ε`-approximate correlated
equilibrium with probability at least `1 - (m * n)^{-log (m * n) / ε}`
(`1 - 1 / (m * n)^{ω(1)}`). -/
theorem exists_computationalAlg_approxCE :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m n : ℕ), 1 ≤ m → 3 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (G : NormalFormGame (Fin m) (fun _ ↦ Fin n)), G.IsUnitBounded →
          ∃ alg : PMF (TimeM ℕ (Convexity.StdSimplex ℝ (Fin m → Fin n))),
            (∀ tm ∈ alg.support,
              (tm.time : ℝ) ≤ (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (C / ε)) ∧
            1 - ((m * n : ℕ) : ℝ) ^ (-log ((m * n : ℕ) : ℝ) / ε) ≤
              (alg.toOuterMeasure {tm | G.IsApproxCE ε tm.ret}).toReal := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := fastSwapRegretT_le_log_pow
  set CK : ℝ := 16 * (8 * (2 * C₀ + 4) + 5) + 2
  set Cstep : ℝ := max CK 80
  set C : ℝ := 2 * C₀ + Cstep + 32
  refine ⟨C, by positivity, fun m n hm hn ε hε0 hε1 G hG ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set T := fastSwapRegretT n (ε / 2)
  set K := protocolSamples C₀ m n ε
  set stepCost := protocolUpdateCost m n ε
  have hTpos : 0 < T := fastSwapRegretT_pos n (ε / 2)
  have hKpos : 0 < K := protocolSamples_pos C₀ m n ε
  set alg := protocolTimed G (fun _ ↦ fastSwapRegretAlg (ε / 2))
    (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2)) T hTpos K stepCost
  refine ⟨alg, fun tm htm ↦ ?_, ?_⟩
  · rw [protocolTimed_support_time G _ _ T hTpos K stepCost htm]
    have hmn3 : 3 ≤ m * n := by nlinarith
    have hmn3R : (3 : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn3
    have hlog_n_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog_mn_pos : 0 < log ((m * n : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < m * n by omega))
    have hlog_mn_gt1 : (1 : ℝ) < log ((m * n : ℕ) : ℝ) := by
      have h1 := one_div_sixteen_le_log_log hmn3R
      exact (Real.log_pos_iff hlog_mn_pos.le).mp (by linarith)
    have hlog_le : log (n : ℝ) ≤ log ((m * n : ℕ) : ℝ) :=
      log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_mul_of_pos_left n hm)
    have hT_le : (T : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (2 * C₀ / ε) := by
      have h := hC₀ hn (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
      have h' : (T : ℝ) ≤ (log (n : ℝ)) ^ (2 * C₀ / ε) := by
        simpa only [div_div_eq_mul_div, mul_comm (2 : ℝ) C₀] using h
      exact h'.trans (rpow_le_rpow hlog_n_pos.le hlog_le (by positivity))
    have hK_le : (K : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε) :=
      (protocolSamples_le_log_pow hC₀pos hm hn hε0 hε1).trans
        (rpow_le_rpow_of_exponent_le hlog_mn_gt1.le
          (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le))
    have hstep_le : (stepCost : ℝ) ≤
        (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε) :=
      (protocolUpdateCost_le hm hn hε0 hε1).trans
        (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le hlog_mn_gt1.le
            (div_le_div_of_nonneg_right (le_max_right _ _) hε0.le)) (by positivity))
    have h3_le : (3 : ℝ) ≤ (log ((m * n : ℕ) : ℝ)) ^ (32 / ε) := by
      have h3e : (3 : ℝ) ≤ exp (2 / ε) := by
        have h32 : (3 : ℝ) ≤ exp 2 := by
          have := Real.exp_one_gt_d9
          have hp : (2.7182818283 : ℝ) ^ 2 ≤ exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) this.le 2
          have h3' : (3 : ℝ) ≤ (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact h3'.trans hp
        exact h32.trans (exp_le_exp.mpr (by rw [le_div_iff₀ hε0]; linarith))
      have hexp := exp_div_le_log_rpow hmn3R (a := 2) (by norm_num) hε0
      have h32 : 16 * (2 : ℝ) / ε = 32 / ε := by ring
      rw [h32] at hexp
      exact h3e.trans hexp
    have hinner : ((m * n * K + m * n * K + stepCost : ℕ) : ℝ) ≤
        3 * ((m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε)) := by
      have hcast : ((m * n * K + m * n * K + stepCost : ℕ) : ℝ) =
          (m : ℝ) * (n : ℝ) * (K : ℝ) + (m : ℝ) * (n : ℝ) * (K : ℝ) + (stepCost : ℝ) := by
        push_cast
        ring
      rw [hcast]
      have hmnK : (m : ℝ) * (n : ℝ) * (K : ℝ) ≤
          (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε) :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
      linarith
    calc ((T * (m * n * K + m * n * K + stepCost) : ℕ) : ℝ)
        = (T : ℝ) * ((m * n * K + m * n * K + stepCost : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (log ((m * n : ℕ) : ℝ)) ^ (2 * C₀ / ε) *
            (3 * ((m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε))) :=
          mul_le_mul hT_le hinner (by positivity) (by positivity)
      _ = (m : ℝ) * (n : ℝ) *
            ((log ((m * n : ℕ) : ℝ)) ^ (2 * C₀ / ε) *
              (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε) * 3) := by ring
      _ ≤ (m : ℝ) * (n : ℝ) *
            ((log ((m * n : ℕ) : ℝ)) ^ (2 * C₀ / ε) *
              (log ((m * n : ℕ) : ℝ)) ^ (Cstep / ε) *
              (log ((m * n : ℕ) : ℝ)) ^ (32 / ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3_le (by positivity)) (by positivity)
      _ = (m : ℝ) * (n : ℝ) * (log ((m * n : ℕ) : ℝ)) ^ (C / ε) := by
          congr 1
          rw [← rpow_add hlog_mn_pos, ← rpow_add hlog_mn_pos]
          congr 1
          simp only [C]
          ring
  · have hmap : alg.toOuterMeasure {tm | G.IsApproxCE ε tm.ret} =
        (samplingProtocol G (fun _ ↦ fastSwapRegretAlg (ε / 2))
          (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2)) T hTpos K).toOuterMeasure
          {σ | G.IsApproxCE ε σ} := by
      rw [← protocolTimed_map_ret G _ _ T hTpos K stepCost, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap]
    have hswap : ∀ i : Fin m, ∀ (r : ℕ → Fin n → ℝ),
        (∀ t < T, ∀ a, r t a ∈ Set.Icc (0 : ℝ) 1) →
        swapRegret (fastSwapRegretAlg (ε / 2) r) r T ≤ (ε / 2) * T := fun _ r hr ↦ by
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hmain := fastSwapRegretAlg_swapRegret_le (ι := Fin n) (by omega)
        (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
        (by simpa only [hcard] using hr)
      simpa only [hcard] using hmain
    have hprob := samplingProtocol_isApproxCE_prob_ge hG
      (fun _ ↦ fastSwapRegretAlg (ε / 2))
      (fun _ ↦ fastSwapRegretAlg_isCausalOnlineAlg (ε / 2))
      hTpos hKpos hε0.le hswap
    have hsumcard : ∑ _i : Fin m, (Fintype.card (Fin n) : ℝ) = (m : ℝ) * (n : ℝ) := by
      simp
    rw [hsumcard] at hprob
    have hT_C₀ : (T : ℝ) ≤ (log (n : ℝ)) ^ (2 * C₀ / ε) := by
      have h := hC₀ hn (show 0 < ε / 2 by linarith) (show ε / 2 ≤ 1 by linarith)
      simpa only [div_div_eq_mul_div, mul_comm (2 : ℝ) C₀] using h
    have hfail := protocol_failure_le_superpoly hC₀pos hm hn hε0 hε1 hT_C₀
    linarith

end ComputationalComplexity

end Papers.arxiv_2310_19647
