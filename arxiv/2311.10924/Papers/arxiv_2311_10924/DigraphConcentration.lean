module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digraph Degree Concentration under Negative Correlation and Lemma 4.1 (`gtoh`)

Provides reusable digraph degree- and edge-count concentration bounds for any two-sided negatively
correlated edge-subset distribution (`negCorr_digraph_degree_bounds`,
`negCorr_digraph_degree_bounds_full`, `negCorr_card_upper_tail`), together with **Lemma 4.1**
(`gtoh`, `main.tex:351-379`) of `arXiv:2311.10924`.

## Main results

* `Papers.arxiv_2311_10924.toOuterMeasure_toReal_le_of_support_subset`,
  `one_sub_le_toOuterMeasure_toReal`: support-restricted outer-measure helpers.
* `Papers.arxiv_2311_10924.negCorr_digraph_degree_bounds`,
  `negCorr_digraph_degree_bounds_full`, `negCorr_card_upper_tail`:
  reusable degree and edge-count concentration under negative correlation.
* `Papers.arxiv_2311_10924.lemma_gtoh`: Lemma 4.1 (`gtoh`, `main.tex:351-379`).
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section SupportHelper

/-- Monotonicity of real outer measure restricted to the support of a `PMF`. -/
theorem toOuterMeasure_toReal_le_of_support_subset {Ω : Type*} (μ : PMF Ω) {A B : Set Ω}
    (h : ∀ ω ∈ μ.support, ω ∈ A → ω ∈ B) :
    (μ.toOuterMeasure A).toReal ≤ (μ.toOuterMeasure B).toReal := by
  classical
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top μ B) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun ω ↦ ?_
  by_cases hω : ω ∈ μ.support
  · by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (h ω hω hA)]
    · rw [Set.indicator_of_notMem hA]
      exact zero_le
  · have h0 : μ ω = 0 := (PMF.apply_eq_zero_iff _ _).2 hω
    rw [Set.indicator_apply, Set.indicator_apply, h0, ite_self, ite_self]

/-- Complementary probability lower bound `1 - b ≤ Pr[good]` from `Pr[bad] ≤ b` whenever every
supported element outside `good` belongs to `bad`. -/
theorem one_sub_le_toOuterMeasure_toReal {Ω : Type*} (μ : PMF Ω) {good bad : Set Ω} {b : ℝ}
    (hcov : ∀ ω ∈ μ.support, ω ∉ good → ω ∈ bad)
    (hbad : (μ.toOuterMeasure bad).toReal ≤ b) :
    1 - b ≤ (μ.toOuterMeasure good).toReal := by
  have hcompl : (μ.toOuterMeasure goodᶜ).toReal ≤ (μ.toOuterMeasure bad).toReal :=
    toOuterMeasure_toReal_le_of_support_subset μ fun ω hω hg ↦ hcov ω hω hg
  have hsum := toOuterMeasure_toReal_add_compl μ good
  linarith

/-- Union bound for two events in real units. -/
theorem toOuterMeasure_union_toReal_le {Ω : Type*} (μ : PMF Ω) (A B : Set Ω) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  have hle := MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) A B
  have hfin := ENNReal.add_ne_top.2 ⟨toOuterMeasure_ne_top μ A, toOuterMeasure_ne_top μ B⟩
  simpa only [ENNReal.toReal_add (toOuterMeasure_ne_top μ A) (toOuterMeasure_ne_top μ B)] using
    ENNReal.toReal_mono hfin hle

/-- Helper: `1 / n^20 ≤ 1 / n^7` for `1 ≤ n`. -/
theorem inv_pow20_le_inv_pow7 {n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ^ 20 ≤ 1 / (n : ℝ) ^ 7 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 20 := pow_le_pow_right₀ hn1 (by omega)
  exact one_div_le_one_div_of_le (pow_pos (by linarith) 7) hpow

/-- Elementary bound `1 / 2 ≤ log 2` (from `1 - x⁻¹ ≤ log x` at `x = 2`). -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

/-- For `2 ≤ n ≤ 30` and `0 < ε < 1`, `n^2 ≤ n · ξ / (1 - ε)`. -/
theorem sq_le_mul_threshold_div_of_le_thirty {n : ℕ} {ε : ℝ} (hn2 : 2 ≤ n) (hn30 : n ≤ 30)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((n : ℝ) ^ 2) ≤ (n : ℝ) * threshold n ε / (1 - ε) := by
  have hlog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h1ε : (0 : ℝ) < 1 - ε := by linarith
  have hxi : (30 : ℝ) ≤ threshold n ε := by
    rw [threshold_eq, le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith
  have hn_le : (n : ℝ) ≤ 30 := by exact_mod_cast hn30
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [le_div_iff₀ h1ε]
  nlinarith

/-- When `p = 1`, `bernoulliSubsetPMF E 1` puts probability `1` on `E` itself. -/
theorem bernoulliSubsetPMF_one_eq_pure {α : Type*} (E : Finset α) :
    bernoulliSubsetPMF E 1 = PMF.pure E := by
  classical
  ext K
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [bernoulliSubsetPMF_apply_toReal, PMF.pure_apply]
  by_cases hKE : K = E
  · subst hKE
    simp
  · rw [ite_eq_right hKE, ENNReal.toReal_zero]
    split_ifs with hsub
    · have hlt : K.card < E.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hKE⟩)
      have hpos : 0 < E.card - K.card := by omega
      simp [zero_pow hpos.ne']
    · rfl

end SupportHelper

section NegCorrDigraphDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For `H ⊆ E`, `inDeg (digraphOfEdges H) v` equals `boolSum` of edge-membership indicators over
incoming edges `{e ∈ E | e.2 = v}`. -/
private theorem inDeg_digraphOfEdges_eq_boolSum {E H : Finset (V × V)} (hHE : H ⊆ E) (v : V) :
    (inDeg (digraphOfEdges H) v : ℝ) =
      boolSum (fun e : (E.filter fun e ↦ e.2 = v) ↦ fun A : Finset (V × V) ↦
        decide (e.1 ∈ A)) H := by
  have hcard : inDeg (digraphOfEdges H) v =
      ((E.filter fun e ↦ e.2 = v).filter fun e ↦ e ∈ H).card := by
    rw [inDeg_eq_inDegIn, inDegIn_eq_card_filter]
    refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj] at hu ⊢
      exact ⟨⟨hHE hu, trivial⟩, hu⟩
    · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
    · intro ⟨u, w⟩ h
      simp only [Finset.mem_filter] at h
      rcases h with ⟨⟨_, rfl⟩, huH⟩
      exact ⟨u, by simp [huH], rfl⟩
  rw [hcard, boolSum_eq_sum]
  have hsum : (∑ e : (E.filter fun e ↦ e.2 = v), if decide (e.1 ∈ H) = true then (1 : ℝ) else 0) =
      ∑ e ∈ E.filter (fun e ↦ e.2 = v), if e ∈ H then (1 : ℝ) else 0 := by
    rw [← Finset.sum_attach (E.filter fun e ↦ e.2 = v)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [decide_eq_true_eq]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `H ⊆ E`, `outDeg (digraphOfEdges H) v` equals `boolSum` of edge-membership indicators over
outgoing edges `{e ∈ E | e.1 = v}`. -/
private theorem outDeg_digraphOfEdges_eq_boolSum {E H : Finset (V × V)} (hHE : H ⊆ E) (v : V) :
    (outDeg (digraphOfEdges H) v : ℝ) =
      boolSum (fun e : (E.filter fun e ↦ e.1 = v) ↦ fun A : Finset (V × V) ↦
        decide (e.1 ∈ A)) H := by
  have hcard : outDeg (digraphOfEdges H) v =
      ((E.filter fun e ↦ e.1 = v).filter fun e ↦ e ∈ H).card := by
    rw [outDeg_eq_outDegIn, outDegIn_eq_card_filter]
    refine Finset.card_bij (fun w _ ↦ (v, w)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, digraphOfEdges_adj] at hw ⊢
      exact ⟨⟨hHE hw, trivial⟩, hw⟩
    · intro w₁ _ w₂ _ h; exact congrArg Prod.snd h
    · intro ⟨u, w⟩ h
      simp only [Finset.mem_filter] at h
      rcases h with ⟨⟨_, rfl⟩, hwH⟩
      exact ⟨w, by simp [hwH], rfl⟩
  rw [hcard, boolSum_eq_sum]
  have hsum : (∑ e : (E.filter fun e ↦ e.1 = v), if decide (e.1 ∈ H) = true then (1 : ℝ) else 0) =
      ∑ e ∈ E.filter (fun e ↦ e.1 = v), if e ∈ H then (1 : ℝ) else 0 := by
    rw [← Finset.sum_attach (E.filter fun e ↦ e.1 = v)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [decide_eq_true_eq]
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `inDeg (digraphOfEdges E) v` equals `(E.filter fun e ↦ e.2 = v).card`. -/
private theorem inDeg_digraphOfEdges_eq_card (E : Finset (V × V)) (v : V) :
    inDeg (digraphOfEdges E) v = (E.filter fun e ↦ e.2 = v).card := by
  have h := inDeg_digraphOfEdges_eq_boolSum (Finset.Subset.refl E) v
  rw [boolSum_eq_sum] at h
  have h1 : (∑ e : (E.filter fun e ↦ e.2 = v), if decide (e.1 ∈ E) = true then (1 : ℝ) else 0) =
      ((E.filter fun e ↦ e.2 = v).card : ℝ) := by
    have htr : ∀ e : (E.filter fun e ↦ e.2 = v),
        (if decide (e.1 ∈ E) = true then (1 : ℝ) else 0) = 1 := fun e ↦ by
      rw [ite_eq_left (decide_eq_true (Finset.mem_filter.1 e.2).1)]
    simp_rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  exact_mod_cast h.trans h1

/-- `outDeg (digraphOfEdges E) v` equals `(E.filter fun e ↦ e.1 = v).card`. -/
private theorem outDeg_digraphOfEdges_eq_card (E : Finset (V × V)) (v : V) :
    outDeg (digraphOfEdges E) v = (E.filter fun e ↦ e.1 = v).card := by
  have h := outDeg_digraphOfEdges_eq_boolSum (Finset.Subset.refl E) v
  rw [boolSum_eq_sum] at h
  have h1 : (∑ e : (E.filter fun e ↦ e.1 = v), if decide (e.1 ∈ E) = true then (1 : ℝ) else 0) =
      ((E.filter fun e ↦ e.1 = v).card : ℝ) := by
    have htr : ∀ e : (E.filter fun e ↦ e.1 = v),
        (if decide (e.1 ∈ E) = true then (1 : ℝ) else 0) = 1 := fun e ↦ by
      rw [ite_eq_left (decide_eq_true (Finset.mem_filter.1 e.2).1)]
    simp_rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
  exact_mod_cast h.trans h1

/-- Per-vertex degree concentration under two-sided negative correlation on any subset `E_v ⊆ E`. -/
private theorem negCorr_subset_degree_bad_le {E E_v : Finset (V × V)} (hsub : E_v ⊆ E)
    {μ : PMF (Finset (V × V))} (hnc : NegativelyCorrelated μ (fun e : E ↦ fun H ↦ decide (e.1 ∈ H)))
    {q p ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hprob : ∀ e ∈ E, q ≤ (μ.toOuterMeasure {H | e ∈ H}).toReal ∧
      (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ p) :
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    let ξ := threshold (Fintype.card V) ε
    (μ.toOuterMeasure {H |
      (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
      ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)}).toReal ≤
        1 / (Fintype.card V : ℝ) ^ 7 := by
  intro X ξ
  have hp : 0 < p := hq.trans_le hqp
  have hnc_v : NegativelyCorrelated μ X :=
    hnc.comp (f := fun e : E_v ↦ ⟨e.1, hsub e.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : E → V × V) h))
  have hmean_lo : q * (E_v.card : ℝ) ≤ boolMean μ X := by
    rw [boolMean_eq_sum_prob]
    calc q * (E_v.card : ℝ) = ∑ _e : E_v, q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e : E_v, (μ.toOuterMeasure {H | X e H = true}).toReal := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hset : {H : Finset (V × V) | X e H = true} = {H | e.1 ∈ H} := by
            ext H; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
          rw [hset]
          exact (hprob e.1 (hsub e.2)).1
  have hmean_hi : boolMean μ X ≤ p * (E_v.card : ℝ) := by
    rw [boolMean_eq_sum_prob]
    calc ∑ e : E_v, (μ.toOuterMeasure {H | X e H = true}).toReal
        ≤ ∑ _e : E_v, p := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hset : {H : Finset (V × V) | X e H = true} = {H | e.1 ∈ H} := by
            ext H; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
          rw [hset]
          exact (hprob e.1 (hsub e.2)).2
      _ = p * (E_v.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  by_cases h1 : ξ / q ≤ (E_v.card : ℝ)
  · have hnot2 : ¬ (E_v.card : ℝ) < ξ / p := by
      have hdiv : ξ / p ≤ ξ / q :=
        div_le_div_of_nonneg_left (threshold_nonneg (by omega)) hq hqp
      linarith
    have hset : {H : Finset (V × V) |
        (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
        ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)} =
        {H | (1 + ε) * boolSum X H < q * (E_v.card : ℝ)} := by
      ext H; simp [h1, hnot2]
    rw [hset]
    have hxi_le : ξ ≤ q * (E_v.card : ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ hq).1 h1
    exact negCorr_threshold_lower hnc_v.2 hn2 hε0 hε1 hxi_le hmean_lo
  · by_cases h2 : (E_v.card : ℝ) < ξ / p
    · have hset : {H : Finset (V × V) |
          (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
          ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)} =
          {H | 2 * ξ ≤ boolSum X H} := by
        ext H; simp [h1, h2]
      rw [hset]
      have hmean_xi : boolMean μ X ≤ ξ := by
        refine hmean_hi.trans ?_
        have := (lt_div_iff₀ hp).1 h2
        linarith
      exact (negCorr_threshold_upper_small hnc_v.1 hn2 hε0 hε1 hmean_xi).trans
        (inv_pow20_le_inv_pow7 (by omega))
    · have hemp : {H : Finset (V × V) |
          (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
          ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)} = ∅ := by
        ext H; simp [h1, h2]
      rw [hemp]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity

/-- Upper-tail version for large-degree vertices (`d_v ≥ ξ / q`):
`Pr[(1 + ε) p d_v ≤ X_v] ≤ 1 / n^20`. -/
private theorem negCorr_subset_degree_upper_bad_le {E E_v : Finset (V × V)} (hsub : E_v ⊆ E)
    {μ : PMF (Finset (V × V))}
    (hnc : NegativelyCorrelatedUpper μ (fun e : E ↦ fun H ↦ decide (e.1 ∈ H)))
    {q p ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hprob : ∀ e ∈ E, (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ p) :
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    let ξ := threshold (Fintype.card V) ε
    (μ.toOuterMeasure {H |
      ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H}).toReal ≤
        1 / (Fintype.card V : ℝ) ^ 20 := by
  intro X ξ
  have hnc_v : NegativelyCorrelatedUpper μ X :=
    hnc.comp (f := fun e : E_v ↦ ⟨e.1, hsub e.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg (Subtype.val : E → V × V) h))
  have hmean_hi : boolMean μ X ≤ p * (E_v.card : ℝ) := by
    rw [boolMean_eq_sum_prob]
    calc ∑ e : E_v, (μ.toOuterMeasure {H | X e H = true}).toReal
        ≤ ∑ _e : E_v, p := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hset : {H : Finset (V × V) | X e H = true} = {H | e.1 ∈ H} := by
            ext H; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
          rw [hset]
          exact hprob e.1 (hsub e.2)
      _ = p * (E_v.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  by_cases h1 : ξ / q ≤ (E_v.card : ℝ)
  · have hset : {H : Finset (V × V) |
        ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H} =
        {H | (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H} := by
      ext H; simp [h1]
    rw [hset]
    have hxi_le : ξ ≤ p * (E_v.card : ℝ) := by
      have hqE : ξ ≤ q * (E_v.card : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hq).1 h1
      exact hqE.trans (mul_le_mul_of_nonneg_right hqp (Nat.cast_nonneg _))
    exact negCorr_threshold_upper_large hnc_v hn2 hε0 hε1 hxi_le hmean_hi
  · have hemp : {H : Finset (V × V) |
        ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H} = ∅ := by
      ext H; simp [h1]
    rw [hemp]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- **Reusable Digraph Degree Concentration under Two-Sided Negative Correlation**:
For any distribution `μ` over subgraphs `H ⊆ E` whose edge indicators are two-sided negatively
correlated with per-edge inclusion probability in `[q, p]` (`0 < q ≤ p`), on `n = |V| ≥ 2` vertices
the failure probability that any vertex `v` violates the `(q, p)` degree-preservation bounds of
Lemmas 4.1 and 4.5 is at most `2 / n^6` (in particular, `≤ 1 / n^3`). -/
theorem negCorr_digraph_degree_bounds (E : Finset (V × V)) {μ : PMF (Finset (V × V))}
    (hsupp : ∀ H ∈ μ.support, H ⊆ E)
    (hnc : NegativelyCorrelated μ (fun e : E ↦ fun H ↦ decide (e.1 ∈ H)))
    {q p ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hprob : ∀ e ∈ E, q ≤ (μ.toOuterMeasure {H | e ∈ H}).toReal ∧
      (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ p) :
    let ξ := threshold (Fintype.card V) ε
    (μ.toOuterMeasure {H | ¬ ∀ v : V,
      (ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
        q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
      ((inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
        (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
      (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
        q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
      ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
        (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal ≤
      2 / (Fintype.card V : ℝ) ^ 6 := by
  intro ξ
  let B_in (v : V) : Set (Finset (V × V)) :=
    let E_v := E.filter fun e ↦ e.2 = v
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    {H | (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
         ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)}
  let B_out (v : V) : Set (Finset (V × V)) :=
    let E_v := E.filter fun e ↦ e.1 = v
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    {H | (ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * boolSum X H < q * (E_v.card : ℝ)) ∨
         ((E_v.card : ℝ) < ξ / p ∧ 2 * ξ ≤ boolSum X H)}
  have hcov : ∀ H ∈ μ.support,
      H ∈ {H | ¬ ∀ v : V,
        (ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
          q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
          (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
          q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
          (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)} →
      H ∈ (⋃ v ∈ (Finset.univ : Finset V), B_in v) ∪
          (⋃ v ∈ (Finset.univ : Finset V), B_out v) := by
    intro H hH hbad
    have hHE : H ⊆ E := hsupp H hH
    simp only [Set.mem_ofPred_eq, not_forall] at hbad
    rcases hbad with ⟨v, hv⟩
    by_cases h1 : ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
        q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)
    · by_cases h2 : (inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
          (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ
      · by_cases h3 : ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
            q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)
        · have h4 : ¬ ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
              (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) := fun h4 ↦ hv ⟨h1, h2, h3, h4⟩
          push Not at h4
          refine Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
          dsimp only [B_out]
          right
          rw [← outDeg_digraphOfEdges_eq_card E v, ← outDeg_digraphOfEdges_eq_boolSum hHE v]
          exact h4
        · push Not at h3
          refine Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
          dsimp only [B_out]
          left
          rw [← outDeg_digraphOfEdges_eq_card E v, ← outDeg_digraphOfEdges_eq_boolSum hHE v]
          exact h3
      · push Not at h2
        refine Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
        dsimp only [B_in]
        right
        rw [← inDeg_digraphOfEdges_eq_card E v, ← inDeg_digraphOfEdges_eq_boolSum hHE v]
        exact h2
    · push Not at h1
      refine Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
      dsimp only [B_in]
      left
      rw [← inDeg_digraphOfEdges_eq_card E v, ← inDeg_digraphOfEdges_eq_boolSum hHE v]
      exact h1
  have hmono := toOuterMeasure_toReal_le_of_support_subset μ hcov
  have hunion := toOuterMeasure_union_toReal_le μ
    (⋃ v ∈ (Finset.univ : Finset V), B_in v) (⋃ v ∈ (Finset.univ : Finset V), B_out v)
  have hin : (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), B_in v)).toReal ≤
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
    refine (toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ B_in).trans ?_
    calc ∑ v : V, (μ.toOuterMeasure (B_in v)).toReal
        ≤ ∑ _v : V, (1 / (Fintype.card V : ℝ) ^ 7) :=
          Finset.sum_le_sum fun v _ ↦
            negCorr_subset_degree_bad_le (Finset.filter_subset _ E) hnc hq hqp hε0 hε1 hn2 hprob
      _ = (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hout : (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), B_out v)).toReal ≤
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
    refine (toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ B_out).trans ?_
    calc ∑ v : V, (μ.toOuterMeasure (B_out v)).toReal
        ≤ ∑ _v : V, (1 / (Fintype.card V : ℝ) ^ 7) :=
          Finset.sum_le_sum fun v _ ↦
            negCorr_subset_degree_bad_le (Finset.filter_subset _ E) hnc hq hqp hε0 hε1 hn2 hprob
      _ = (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsimp : (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) +
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) =
      2 / (Fintype.card V : ℝ) ^ 6 := by
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Two-sided degree concentration under two-sided negative correlation, also bounding the upper
tail `(1 + ε) · p · d_E(v)` for high-degree vertices (`d_E(v) ≥ ξ / q`). Failure probability is at
most `4 / n^6 ≤ 1 / n^3` for `n ≥ 2`. -/
theorem negCorr_digraph_degree_bounds_full (E : Finset (V × V)) {μ : PMF (Finset (V × V))}
    (hsupp : ∀ H ∈ μ.support, H ⊆ E)
    (hnc : NegativelyCorrelated μ (fun e : E ↦ fun H ↦ decide (e.1 ∈ H)))
    {q p ε : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hn2 : 2 ≤ Fintype.card V)
    (hprob : ∀ e ∈ E, q ≤ (μ.toOuterMeasure {H | e ∈ H}).toReal ∧
      (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ p) :
    let ξ := threshold (Fintype.card V) ε
    (μ.toOuterMeasure {H | ¬ ∀ v : V,
      (ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
        q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ) ∧
        (inDeg (digraphOfEdges H) v : ℝ) ≤ (1 + ε) * (p * (inDeg (digraphOfEdges E) v : ℝ))) ∧
      ((inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
        (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
      (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
        q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ) ∧
        (outDeg (digraphOfEdges H) v : ℝ) ≤ (1 + ε) * (p * (outDeg (digraphOfEdges E) v : ℝ))) ∧
      ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
        (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal ≤
      4 / (Fintype.card V : ℝ) ^ 6 := by
  intro ξ
  let B0 : Set (Finset (V × V)) := {H | ¬ ∀ v : V,
    (ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
      q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
    ((inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
      (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
    (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
      q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
    ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
      (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}
  let U_in (v : V) : Set (Finset (V × V)) :=
    let E_v := E.filter fun e ↦ e.2 = v
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    {H | ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H}
  let U_out (v : V) : Set (Finset (V × V)) :=
    let E_v := E.filter fun e ↦ e.1 = v
    let X : E_v → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
    {H | ξ / q ≤ (E_v.card : ℝ) ∧ (1 + ε) * (p * (E_v.card : ℝ)) ≤ boolSum X H}
  have hcov : ∀ H ∈ μ.support,
      H ∈ {H | ¬ ∀ v : V,
        (ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
          q * (inDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ) ∧
          (inDeg (digraphOfEdges H) v : ℝ) ≤ (1 + ε) * (p * (inDeg (digraphOfEdges E) v : ℝ))) ∧
        ((inDeg (digraphOfEdges E) v : ℝ) < ξ / p →
          (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
          q * (outDeg (digraphOfEdges E) v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ) ∧
          (outDeg (digraphOfEdges H) v : ℝ) ≤ (1 + ε) * (p * (outDeg (digraphOfEdges E) v : ℝ))) ∧
        ((outDeg (digraphOfEdges E) v : ℝ) < ξ / p →
          (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)} →
      H ∈ B0 ∪ ((⋃ v ∈ (Finset.univ : Finset V), U_in v) ∪
                (⋃ v ∈ (Finset.univ : Finset V), U_out v)) := by
    intro H hH hbad
    have hHE : H ⊆ E := hsupp H hH
    by_cases hB0 : H ∈ B0
    · exact Set.mem_union_left _ hB0
    · refine Set.mem_union_right _ ?_
      simp only [B0, Set.mem_ofPred_eq, not_not] at hB0
      simp only [Set.mem_ofPred_eq, not_forall] at hbad
      rcases hbad with ⟨v, hv⟩
      have hv0 := hB0 v
      by_cases hu1 : ξ / q ≤ (inDeg (digraphOfEdges E) v : ℝ) →
          (inDeg (digraphOfEdges H) v : ℝ) ≤ (1 + ε) * (p * (inDeg (digraphOfEdges E) v : ℝ))
      · have hu2 : ¬ (ξ / q ≤ (outDeg (digraphOfEdges E) v : ℝ) →
            (outDeg (digraphOfEdges H) v : ℝ) ≤
              (1 + ε) * (p * (outDeg (digraphOfEdges E) v : ℝ))) :=
          fun hu2 ↦ hv ⟨fun h ↦ ⟨hv0.1 h, hu1 h⟩, hv0.2.1,
            fun h ↦ ⟨hv0.2.2.1 h, hu2 h⟩, hv0.2.2.2⟩
        push Not at hu2
        refine Set.mem_union_right _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
        change ξ / q ≤ ((E.filter fun e ↦ e.1 = v).card : ℝ) ∧
          (1 + ε) * (p * ((E.filter fun e ↦ e.1 = v).card : ℝ)) ≤
            boolSum (fun e : (E.filter fun e ↦ e.1 = v) ↦ fun A ↦ decide (e.1 ∈ A)) H
        rw [← outDeg_digraphOfEdges_eq_card E v, ← outDeg_digraphOfEdges_eq_boolSum hHE v]
        exact ⟨hu2.1, hu2.2.le⟩
      · push Not at hu1
        refine Set.mem_union_left _ (Set.mem_biUnion (Finset.mem_univ v) ?_)
        change ξ / q ≤ ((E.filter fun e ↦ e.2 = v).card : ℝ) ∧
          (1 + ε) * (p * ((E.filter fun e ↦ e.2 = v).card : ℝ)) ≤
            boolSum (fun e : (E.filter fun e ↦ e.2 = v) ↦ fun A ↦ decide (e.1 ∈ A)) H
        rw [← inDeg_digraphOfEdges_eq_card E v, ← inDeg_digraphOfEdges_eq_boolSum hHE v]
        exact ⟨hu1.1, hu1.2.le⟩
  have hmono := toOuterMeasure_toReal_le_of_support_subset μ hcov
  have hB0_le : (μ.toOuterMeasure B0).toReal ≤ 2 / (Fintype.card V : ℝ) ^ 6 :=
    negCorr_digraph_degree_bounds E hsupp hnc hq hqp hε0 hε1 hn2 hprob
  have huin : (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), U_in v)).toReal ≤
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
    refine (toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ U_in).trans ?_
    calc ∑ v : V, (μ.toOuterMeasure (U_in v)).toReal
        ≤ ∑ _v : V, (1 / (Fintype.card V : ℝ) ^ 7) :=
          Finset.sum_le_sum fun v _ ↦
            (negCorr_subset_degree_upper_bad_le (Finset.filter_subset _ E) hnc.1 hq hqp hε0 hε1 hn2
              (fun e he ↦ (hprob e he).2)).trans (inv_pow20_le_inv_pow7 (by omega))
      _ = (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have huout : (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), U_out v)).toReal ≤
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
    refine (toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ U_out).trans ?_
    calc ∑ v : V, (μ.toOuterMeasure (U_out v)).toReal
        ≤ ∑ _v : V, (1 / (Fintype.card V : ℝ) ^ 7) :=
          Finset.sum_le_sum fun v _ ↦
            (negCorr_subset_degree_upper_bad_le (Finset.filter_subset _ E) hnc.1 hq hqp hε0 hε1 hn2
              (fun e he ↦ (hprob e he).2)).trans (inv_pow20_le_inv_pow7 (by omega))
      _ = (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsimp : (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) +
      (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ) ^ 7) =
      2 / (Fintype.card V : ℝ) ^ 6 := by
    field_simp [hn_pos.ne']
    ring
  have h1 := toOuterMeasure_union_toReal_le μ B0
    ((⋃ v ∈ (Finset.univ : Finset V), U_in v) ∪ (⋃ v ∈ (Finset.univ : Finset V), U_out v))
  have h2 := toOuterMeasure_union_toReal_le μ
    (⋃ v ∈ (Finset.univ : Finset V), U_in v) (⋃ v ∈ (Finset.univ : Finset V), U_out v)
  have h24 : (2 : ℝ) / (Fintype.card V : ℝ) ^ 6 + 2 / (Fintype.card V : ℝ) ^ 6 =
      4 / (Fintype.card V : ℝ) ^ 6 := by ring
  linarith

/-- Edge-count upper tail for any upper negatively correlated edge-subset distribution `μ` on
`E`. -/
theorem negCorr_card_upper_tail (E : Finset (V × V)) {μ : PMF (Finset (V × V))}
    (hsupp : ∀ H ∈ μ.support, H ⊆ E)
    (hnc : NegativelyCorrelatedUpper μ (fun e : E ↦ fun H ↦ decide (e.1 ∈ H)))
    {p ε m : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hprob : ∀ e ∈ E, (μ.toOuterMeasure {H | e ∈ H}).toReal ≤ p)
    (hm_xi : threshold (Fintype.card V) ε ≤ m) (hpm : p * (E.card : ℝ) ≤ m) :
    (μ.toOuterMeasure {H | (1 + ε) * m ≤ (H.card : ℝ)}).toReal ≤
      1 / (Fintype.card V : ℝ) ^ 20 := by
  let X : E → Finset (V × V) → Bool := fun e H ↦ decide (e.1 ∈ H)
  have hmean : boolMean μ X ≤ m := by
    refine le_trans ?_ hpm
    rw [boolMean_eq_sum_prob]
    calc ∑ e : E, (μ.toOuterMeasure {H | X e H = true}).toReal
        ≤ ∑ _e : E, p := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hset : {H : Finset (V × V) | X e H = true} = {H | e.1 ∈ H} := by
            ext H; simp only [Set.mem_ofPred_eq, X, decide_eq_true_eq]
          rw [hset]
          exact hprob e.1 e.2
      _ = p * (E.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  have hcard_eq : ∀ H ∈ μ.support, (H.card : ℝ) = boolSum X H := by
    intro H hH
    have hHE : H ⊆ E := hsupp H hH
    rw [boolSum_eq_sum]
    have hsum : (∑ e : E, if decide (e.1 ∈ H) = true then (1 : ℝ) else 0) =
        ∑ e ∈ E, if e ∈ H then (1 : ℝ) else 0 := by
      rw [← Finset.sum_attach E]
      refine Finset.sum_congr rfl fun e _ ↦ by simp only [decide_eq_true_eq]
    rw [hsum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hHE,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  refine (toOuterMeasure_toReal_le_of_support_subset μ fun H hH hbad ↦ ?_).trans
    (negCorr_threshold_upper_large hnc hn2 hε0 hε1 hm_xi hmean)
  change (1 + ε) * m ≤ boolSum X H
  rw [← hcard_eq H hH]
  exact hbad

end NegCorrDigraphDegrees

section LemmaGtoH

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 4.1 (`gtoh`, `main.tex:351-379`)**:
Let `G` be a directed graph on `n = |V| ≥ 1` vertices, `ε ∈ (0, 1)`, and `p ∈ (0, 1]`. Let `H` be
a subgraph of `G` obtained by including each edge of `G` independently with probability `p`. Then
with probability at least `1 - 1 / n^3`, for every vertex `v ∈ V`:
(i) if `d⁻_G(v) ≥ ξ / p` then `p · d⁻_G(v) ≤ (1 + ε) · d⁻_H(v)`,
(ii) if `d⁻_G(v) < ξ / p` then `d⁻_H(v) < 2 ξ`,
and identically for out-degrees `d⁺_G(v)` and `d⁺_H(v)`. -/
theorem lemma_gtoh [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (p : I) (hp : 0 < (p : ℝ)) :
    let ξ := threshold (Fintype.card V) ε
    1 - 1 / (Fintype.card V : ℝ) ^ 3 ≤
      ((bernoulliSubsetPMF (edgeFinset G) p).toOuterMeasure {H | ∀ v : V,
        (ξ / (p : ℝ) ≤ (inDeg G v : ℝ) →
          (p : ℝ) * (inDeg G v : ℝ) ≤ (1 + ε) * (inDeg (digraphOfEdges H) v : ℝ)) ∧
        ((inDeg G v : ℝ) < ξ / (p : ℝ) → (inDeg (digraphOfEdges H) v : ℝ) < 2 * ξ) ∧
        (ξ / (p : ℝ) ≤ (outDeg G v : ℝ) →
          (p : ℝ) * (outDeg G v : ℝ) ≤ (1 + ε) * (outDeg (digraphOfEdges H) v : ℝ)) ∧
        ((outDeg G v : ℝ) < ξ / (p : ℝ) → (outDeg (digraphOfEdges H) v : ℝ) < 2 * ξ)}).toReal := by
  intro ξ
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hdeg_in : ∀ v : V, inDeg (digraphOfEdges (edgeFinset G)) v = inDeg G v := fun v ↦ by
      simp only [inDeg_eq_inDegIn, inDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hdeg_out : ∀ v : V, outDeg (digraphOfEdges (edgeFinset G)) v = outDeg G v := fun v ↦ by
      simp only [outDeg_eq_outDegIn, outDegIn_eq_card_filter, digraphOfEdges_adj, mem_edgeFinset]
    have hfail := negCorr_digraph_degree_bounds (edgeFinset G)
      (fun H hH ↦ subset_of_mem_support_bernoulliSubsetPMF hH)
      (bernoulliSubsetPMF_negativelyCorrelated (edgeFinset G) p)
      hp le_rfl hε0 hε1 hn2
      (fun e he ↦ by rw [bernoulliSubsetPMF_prob_mem (edgeFinset G) p he]; exact ⟨le_rfl, le_rfl⟩)
    simp_rw [hdeg_in, hdeg_out] at hfail
    have h2le : 2 / (Fintype.card V : ℝ) ^ 6 ≤ 1 / (Fintype.card V : ℝ) ^ 3 := by
      have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
      rw [div_le_div_iff₀ (pow_pos (by linarith) 6) (pow_pos (by linarith) 3)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 3]
    exact one_sub_le_toOuterMeasure_toReal _ (fun H _ h ↦ h) (hfail.trans h2le)
  · have hn1 : Fintype.card V = 1 := by
      have := Fintype.card_pos (α := V)
      omega
    rw [hn1, Nat.cast_one, one_pow, div_one, sub_self]
    exact ENNReal.toReal_nonneg

end LemmaGtoH

end Papers.arxiv_2311_10924

end
