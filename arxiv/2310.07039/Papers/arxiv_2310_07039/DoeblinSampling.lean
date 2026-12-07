module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2310_07039.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Regular Sampling and Doeblin–Markov Strided Hit-Count Tail Bound

Regular sampling definition (Definition 4.2) relative to a causal filtration `ℱ`
and an elementary martingale-based exponential lower-tail bound for adapted hitting counts under
a Doeblin minorization condition.

## Main declarations

- `Papers.arxiv_2310_07039.IsRegularSampling`: filtration-based regular sampling condition
  (Definition 4.2), with positive stride `1 ≤ M` and non-strict inequality `≤`.
- `Papers.arxiv_2310_07039.prob_doeblin_badHit_le`: adapted lower-tail exponential bound
  `P(hitCount m < K) ≤ exp (-(p_hit * m) / 4)` for `K ≤ p_hit * m / 4`.

## Source correspondence

- Definition 4.2 (`autosam.tex:524-530`): `IsRegularSampling` (stated in product form
  with positive stride `1 ≤ M`, non-strict inequality `≤` on measurable `A ⊆ 𝓧bar`, and
  conditioning on all `ℱ k`-measurable events `F`).

## Formalization Notes

Definition 4.2 (`autosam.tex:524-530`) writes `P(x_{n+M} ∈ A | x_n) > C μ(A)`
with strict `>`, unguarded `M ∈ ℕ`, and conditioning only on `x_n`. In `IsRegularSampling`:
1. `1 ≤ M` and non-strict `≤` for measurable `A ⊆ 𝓧bar` prevent immediate failure at `M = 0` or on
   null sets `A = ∅`;
2. conditioning over all `ℱ k`-measurable events `F` strengthens the Markov-style condition on
   `σ(x_k)` alone, which is strictly weaker and insufficient for convergence rates of causal
   history-dependent online processes (`Errata.lean`,
   `markov_regularSampling_online_rate_counterexample`, and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Regular Sampling Definition (Definition 4.2) -/

section RegularSampling

/-- Relative to a filtration `ℱ`, an adapted process `(x_k)` is regularly sampled on `𝓧bar` if
`(x_k)` remains a.s. in `𝓧bar` from some `N` onward, and there exist a stride `1 ≤ M` and
constant `C > 0` such that for all `k > N`, all `ℱ k`-measurable events `F`, and all measurable
`A ⊆ 𝓧bar`, `C * μ(A) * P(F) ≤ P(F ∩ {x_{k + M} ∈ A})`. -/
@[expose] def IsRegularSampling {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞}
    (x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))) : Prop :=
  ∃ N M : ℕ, 1 ≤ M ∧ (∀ k, N ≤ k → ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar) ∧
    ∃ C > 0, ∀ k, N < k → ∀ F : Set Ω, MeasurableSet[ℱ k] F →
      ∀ A ⊆ 𝓧bar, MeasurableSet A →
        C * (haarPiLp p d A).toReal * P.real F ≤ P.real (F ∩ {ω | x (k + M) ω ∈ A})

/-- Definitional unfolding of `IsRegularSampling`. -/
theorem isRegularSampling_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞}
    (x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    IsRegularSampling ℱ x P 𝓧bar =
      (∃ N M : ℕ, 1 ≤ M ∧ (∀ k, N ≤ k → ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar) ∧
        ∃ C > 0, ∀ k, N < k → ∀ F : Set Ω, MeasurableSet[ℱ k] F →
          ∀ A ⊆ 𝓧bar, MeasurableSet A →
            C * (haarPiLp p d A).toReal * P.real F ≤ P.real (F ∩ {ω | x (k + M) ω ∈ A})) := by rfl

/-- Logical equivalence for `IsRegularSampling`. -/
@[grind =]
theorem isRegularSampling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d : ℕ} {p : ℝ≥0∞}
    (x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (P : Measure Ω)
    (𝓧bar : Set (PiLp p (fun _ : Fin d ↦ ℝ))) :
    IsRegularSampling ℱ x P 𝓧bar ↔
      (∃ N M : ℕ, 1 ≤ M ∧ (∀ k, N ≤ k → ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar) ∧
        ∃ C > 0, ∀ k, N < k → ∀ F : Set Ω, MeasurableSet[ℱ k] F →
          ∀ A ⊆ 𝓧bar, MeasurableSet A →
            C * (haarPiLp p d A).toReal * P.real F ≤ P.real (F ∩ {ω | x (k + M) ω ∈ A})) := by
  rfl

end RegularSampling

/-! ### Doeblin–Markov Strided Hit-Count Tail Bound -/

section DoeblinBound

private def hitCountFinset {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range j).filter fun i ↦ ω ∈ B i).card

private lemma hitCountFinset_zero {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (ω : Ω) : hitCountFinset B 0 ω = 0 := by
  simp [hitCountFinset]

private lemma hitCountFinset_succ {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) :
    hitCountFinset B (j + 1) ω =
      if ω ∈ B j then hitCountFinset B j ω + 1 else hitCountFinset B j ω := by
  dsimp [hitCountFinset]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_of_notMem fun hm ↦
      (lt_irrefl j) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
  · rfl

private lemma hitCountFinset_le {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) : hitCountFinset B j ω ≤ j :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

private lemma measurable_hitCountFinset {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {t s : ℕ → ℕ} (hts : ∀ i j, i < j → t i ≤ s j)
    {B : ℕ → Set Ω} (hB : ∀ i, MeasurableSet[ℱ (t i)] (B i))
    [∀ j, DecidablePred (· ∈ B j)] :
    ∀ k j : ℕ, k ≤ j → Measurable[ℱ (s j)] (hitCountFinset B k)
  | 0, _, _ => by
    have heq : hitCountFinset B 0 = fun _ ↦ 0 := funext (hitCountFinset_zero B)
    rw [heq]
    exact measurable_const
  | k + 1, j, hkj => by
    have heq : hitCountFinset B (k + 1) =
        fun ω ↦ if ω ∈ B k then hitCountFinset B k ω + 1 else hitCountFinset B k ω :=
      funext (hitCountFinset_succ B k)
    rw [heq]
    have ih := measurable_hitCountFinset ℱ hts hB k j (by omega)
    have hBk : MeasurableSet[ℱ (s j)] (B k) := ℱ.mono (hts k j (by omega)) _ (hB k)
    exact Measurable.ite hBk (measurable_from_top.comp ih) ih

private noncomputable def doeblinWeight {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) ^ hitCountFinset B j ω

private lemma measurable_doeblinWeight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {t s : ℕ → ℕ} (hts : ∀ i j, i < j → t i ≤ s j)
    {B : ℕ → Set Ω} (hB : ∀ i, MeasurableSet[ℱ (t i)] (B i))
    [∀ j, DecidablePred (· ∈ B j)] (j : ℕ) :
    Measurable[ℱ (s j)] (doeblinWeight B j) :=
  (measurable_from_top.comp (measurable_hitCountFinset ℱ hts hB j j le_rfl))

private lemma doeblinWeight_pos {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) : 0 < doeblinWeight B j ω :=
  pow_pos (by norm_num) _

private lemma doeblinWeight_le_one {Ω : Type*} (B : ℕ → Set Ω) [∀ j, DecidablePred (· ∈ B j)]
    (j : ℕ) (ω : Ω) : doeblinWeight B j ω ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma integrable_sum_range_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ c, Integrable (f c) P) :
    ∀ N : ℕ, Integrable (fun ω ↦ ∑ c ∈ Finset.range N, f c ω) P
  | 0 => by simp
  | N + 1 => by
    have hadd : (fun ω ↦ ∑ c ∈ Finset.range (N + 1), f c ω) =
        (fun ω ↦ (∑ c ∈ Finset.range N, f c ω) + f N ω) :=
      funext fun ω ↦ Finset.sum_range_succ (fun c ↦ f c ω) N
    rw [hadd]
    exact (integrable_sum_range_rate hf N).add (hf N)

private lemma integral_sum_range_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ c, Integrable (f c) P) :
    ∀ N : ℕ, ∫ ω, (∑ c ∈ Finset.range N, f c ω) ∂P = ∑ c ∈ Finset.range N, ∫ ω, f c ω ∂P
  | 0 => by simp
  | N + 1 => by
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_rate hf N) (hf N), integral_sum_range_rate hf N]

/-- **Doeblin–Markov adapted lower-tail bound**: if `B j` is `ℱ (t j)`-measurable (`t i ≤ s j`
for `i < j`) and `p_hit * P(F) ≤ P(F ∩ B j)` for all `ℱ (s j)`-measurable `F`, then for
`K ≤ p_hit * m / 4`, `P(hitCount m < K) ≤ exp (-(p_hit * m) / 4)`. -/
lemma prob_doeblin_badHit_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {t s : ℕ → ℕ}
    (hts : ∀ i j, i < j → t i ≤ s j) {B : ℕ → Set Ω}
    (hB_meas : ∀ j, MeasurableSet[ℱ (t j)] (B j)) [∀ j, DecidablePred (· ∈ B j)]
    {p_hit : ℝ} (hp₁ : p_hit ≤ 1)
    (hdoeblin : ∀ j : ℕ, ∀ F : Set Ω, MeasurableSet[ℱ (s j)] F →
      p_hit * P.real F ≤ P.real (F ∩ B j))
    (m K : ℕ) (hK : (K : ℝ) ≤ p_hit * (m : ℝ) / 4) :
    P.real {ω | ((Finset.range m).filter fun i ↦ ω ∈ B i).card < K} ≤
      Real.exp (-(p_hit * (m : ℝ)) / 4) := by
  have hint_W : ∀ j, Integrable (doeblinWeight B j) P := fun j ↦
    Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_doeblinWeight ℱ hts hB_meas j).mono (ℱ.le (s j)) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (doeblinWeight_pos B j ω).le]
        exact doeblinWeight_le_one B j ω)
  have hstep : ∀ j, ∫ ω, doeblinWeight B (j + 1) ω ∂P ≤
      (1 - p_hit / 2) * ∫ ω, doeblinWeight B j ω ∂P := fun j ↦ by
    let F : ℕ → Set Ω := fun c ↦ {ω | hitCountFinset B j ω = c}
    have hF_Fs : ∀ c, MeasurableSet[ℱ (s j)] (F c) := fun c ↦
      (measurable_hitCountFinset ℱ hts hB_meas j j le_rfl) (measurableSet_singleton c)
    have hF_meas : ∀ c, MeasurableSet (F c) := fun c ↦ ℱ.le (s j) _ (hF_Fs c)
    have hB_m : MeasurableSet (B j) := ℱ.le (t j) _ (hB_meas j)
    have hW_split : ∀ ω, doeblinWeight B (j + 1) ω =
        doeblinWeight B j ω - (1 / 2 : ℝ) * (B j).indicator (doeblinWeight B j) ω := fun ω ↦ by
      dsimp [doeblinWeight]
      rw [hitCountFinset_succ B j ω]
      by_cases hBj : ω ∈ B j
      · rw [Set.indicator_of_mem hBj]
        dsimp [doeblinWeight]
        simp only [hBj, ↓reduceIte, pow_succ']
        ring
      · rw [Set.indicator_of_notMem hBj]
        simp only [hBj, ↓reduceIte]
        ring
    have hW_expand : ∀ ω, doeblinWeight B j ω =
        ∑ c ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ c * (F c).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      have hlt : hitCountFinset B j ω ∈ Finset.range (j + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hitCountFinset_le B j ω))
      rw [Finset.sum_eq_single (hitCountFinset B j ω)]
      · simp [doeblinWeight, F]
      · intro c _ hne
        have hnot : ω ∉ F c := fun hc ↦ hne hc.symm
        simp [Set.indicator_of_notMem hnot]
      · intro hn; exact False.elim (hn hlt)
    have hW_ind : ∀ ω, (B j).indicator (doeblinWeight B j) ω =
        ∑ c ∈ Finset.range (j + 1),
          (1 / 2 : ℝ) ^ c * (F c ∩ B j).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      by_cases hBj : ω ∈ B j
      · rw [Set.indicator_of_mem hBj, hW_expand ω]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hFc : ω ∈ F c
        · simp [Set.indicator_of_mem hFc, Set.indicator_of_mem (Set.mem_inter hFc hBj)]
        · have hnot : ω ∉ F c ∩ B j := fun h ↦ hFc h.1
          simp [Set.indicator_of_notMem hFc, Set.indicator_of_notMem hnot]
      · rw [Set.indicator_of_notMem hBj]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hnot : ω ∉ F c ∩ B j := fun h ↦ hBj h.2
        simp [Set.indicator_of_notMem hnot]
    have hterm_W : ∀ c, Integrable
        (fun ω ↦ (1 / 2 : ℝ) ^ c * (F c).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun c ↦
      ((integrable_const (1 : ℝ)).indicator (hF_meas c)).const_mul _
    have hterm_WB : ∀ c, Integrable
        (fun ω ↦ (1 / 2 : ℝ) ^ c * (F c ∩ B j).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun c ↦
      ((integrable_const (1 : ℝ)).indicator ((hF_meas c).inter hB_m)).const_mul _
    have hint_W_eq : ∫ ω, doeblinWeight B j ω ∂P =
        ∑ c ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ c * P.real (F c) := by
      simp_rw [hW_expand]
      rw [integral_sum_range_rate hterm_W (j + 1)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul, integral_indicator (hF_meas c), setIntegral_const, smul_eq_mul,
        mul_one]
    have hint_WB_eq : ∫ ω, (B j).indicator (doeblinWeight B j) ω ∂P =
        ∑ c ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ c * P.real (F c ∩ B j) := by
      simp_rw [hW_ind]
      rw [integral_sum_range_rate hterm_WB (j + 1)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul, integral_indicator ((hF_meas c).inter hB_m), setIntegral_const,
        smul_eq_mul, mul_one]
    have hdoeb_int : p_hit * ∫ ω, doeblinWeight B j ω ∂P ≤
        ∫ ω, (B j).indicator (doeblinWeight B j) ω ∂P := by
      rw [hint_W_eq, hint_WB_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      calc
        p_hit * ((1 / 2 : ℝ) ^ c * P.real (F c))
            = (1 / 2 : ℝ) ^ c * (p_hit * P.real (F c)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ c * P.real (F c ∩ B j) :=
          mul_le_mul_of_nonneg_left (hdoeblin j (F c) (hF_Fs c)) (pow_nonneg (by norm_num) c)
    have hW1_eq : ∫ ω, doeblinWeight B (j + 1) ω ∂P =
        ∫ ω, doeblinWeight B j ω ∂P -
          (1 / 2 : ℝ) * ∫ ω, (B j).indicator (doeblinWeight B j) ω ∂P := by
      have hsub : (fun ω ↦ doeblinWeight B j ω -
          (1 / 2 : ℝ) * (B j).indicator (doeblinWeight B j) ω) = doeblinWeight B (j + 1) :=
        funext fun ω ↦ (hW_split ω).symm
      rw [← hsub, integral_sub (hint_W j) (((hint_W j).indicator hB_m).const_mul _),
        integral_const_mul]
    linarith
  have hbound_int : ∀ j, ∫ ω, doeblinWeight B j ω ∂P ≤ (1 - p_hit / 2) ^ j := by
    intro j
    induction j with
    | zero =>
      have h0 : doeblinWeight B 0 = fun _ ↦ 1 := by
        ext ω; simp [doeblinWeight, hitCountFinset_zero]
      simp [h0]
    | succ j ih =>
      have h1 : 0 ≤ 1 - p_hit / 2 := by linarith
      calc
        ∫ ω, doeblinWeight B (j + 1) ω ∂P
            ≤ (1 - p_hit / 2) * ∫ ω, doeblinWeight B j ω ∂P := hstep j
        _ ≤ (1 - p_hit / 2) * (1 - p_hit / 2) ^ j := mul_le_mul_of_nonneg_left ih h1
        _ = (1 - p_hit / 2) ^ (j + 1) := (pow_succ' _ j).symm
  let S : Set Ω := {ω | ((Finset.range m).filter fun i ↦ ω ∈ B i).card < K}
  have hS_meas : MeasurableSet S := by
    have hhm : Measurable (hitCountFinset B m) :=
      ((measurable_hitCountFinset ℱ hts hB_meas m m le_rfl).mono (ℱ.le (s m)) le_rfl)
    exact hhm (measurableSet_lt measurable_id measurable_const)
  have hmarkov : (1 / 2 : ℝ) ^ K * P.real S ≤ ∫ ω, doeblinWeight B m ω ∂P := by
    have hset : (1 / 2 : ℝ) ^ K * P.real S = ∫ _ in S, (1 / 2 : ℝ) ^ K ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc
      (1 / 2 : ℝ) ^ K * P.real S = ∫ _ in S, (1 / 2 : ℝ) ^ K ∂P := hset
      _ ≤ ∫ ω in S, doeblinWeight B m ω ∂P := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P S))
              (hint_W m).integrableOn hS_meas fun ω hω ↦ ?_
            change hitCountFinset B m ω < K at hω
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hω.le
      _ ≤ ∫ ω, doeblinWeight B m ω ∂P :=
            setIntegral_le_integral (hint_W m) (ae_of_all _ fun ω ↦ (doeblinWeight_pos B m ω).le)
  have hS_le : P.real S ≤ (2 : ℝ) ^ K * (1 - p_hit / 2) ^ m := by
    have hpow : (1 / 2 : ℝ) ^ K * P.real S ≤ (1 - p_hit / 2) ^ m := hmarkov.trans (hbound_int m)
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow h2
    rwa [← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow,
      one_mul] at hmul
  have hexp1 : (2 : ℝ) ^ K ≤ Real.exp (p_hit * (m : ℝ) / 4) := by
    have h2eq : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
      rwa [Real.log_exp] at h
    rw [h2eq]
    exact Real.exp_le_exp.mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2).trans hK)
  have hexp2 : (1 - p_hit / 2) ^ m ≤ Real.exp (-(p_hit * (m : ℝ)) / 2) := by
    have h1 : 1 - p_hit / 2 ≤ Real.exp (-(p_hit / 2)) := by
      linarith [Real.add_one_le_exp (-(p_hit / 2))]
    calc
      (1 - p_hit / 2) ^ m ≤ (Real.exp (-(p_hit / 2))) ^ m :=
        pow_le_pow_left₀ (by linarith) h1 m
      _ = Real.exp ((m : ℝ) * (-(p_hit / 2))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(p_hit * (m : ℝ)) / 2) := by ring_nf
  calc
    P.real S ≤ (2 : ℝ) ^ K * (1 - p_hit / 2) ^ m := hS_le
    _ ≤ Real.exp (p_hit * (m : ℝ) / 4) * Real.exp (-(p_hit * (m : ℝ)) / 2) :=
      mul_le_mul hexp1 hexp2 (pow_nonneg (by linarith) m) (Real.exp_pos _).le
    _ = Real.exp (-(p_hit * (m : ℝ)) / 4) := by
      rw [← Real.exp_add]
      ring_nf

end DoeblinBound

end Papers.arxiv_2310_07039
