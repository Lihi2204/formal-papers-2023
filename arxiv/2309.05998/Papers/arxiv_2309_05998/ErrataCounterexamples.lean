module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lukas Igelbrink, Jasper Ischebeck,
   "Ancestral reproductive bias in continuous time branching trees under various sampling
   schemes", arXiv:2309.05998, https://arxiv.org/abs/2309.05998, DOI:
   https://doi.org/10.1007/s00285-024-02105-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Papers.arxiv_2309_05998.UniformRateBias
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.BranchingProcess.BellmanHarrisMarkov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Independence.InfinitePi

/-!
# Rate-Bias Stabilization and Errata Counterexamples

Formalization of the asymptotic stabilization of the ancestral reproductive rate bias
(`II.tex:187`, $B(T - u, T, \ell) \to 1$ as $T \to \infty$) for general supercritical
Bellman–Harris processes, non-degenerate critical Markov (`\mu = \mathrm{Exp}(r)`) and
discrete-time (`\mu = \delta_1`) processes, and general processes where $S \to 1$ in probability on
`{0 < N_T}`, together with compiling genuine-carrier counterexamples for the compiled TeX errata
in `II.tex` of Jan Lukas Igelbrink and Jasper Ischebeck, *Ancestral reproductive bias in
continuous-time branching trees under various sampling schemes* (`arXiv:2309.05998v2`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_05998.tendsto_bhPGF_nnrealExpMeasure_atTop`,
  `Papers.arxiv_2309_05998.tendsto_bhPGF_zero_atTop`,
  `Papers.arxiv_2309_05998.tendsto_bhPGF_atTop_of_isSupercriticalOffspring`: convergence of
  `ProbabilityTheory.bhPGF ν μ T s` to `ProbabilityTheory.gwExtinctionProb ν` as `T → ∞`.
- `Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop`,
  `Papers.arxiv_2309_05998.tendsto_bhRateBias_atTop_of_tendsto_survival_ratio`,
  `Papers.arxiv_2309_05998.tendsto_bhRateBias_atTop_of_isSupercriticalOffspring`,
  `Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring`,
  `Papers.arxiv_2309_05998.tendsto_bhRateBias_dirac_one_atTop_of_isCriticalOffspring`:
  asymptotic stabilization `bhRateBias ν μ (T - u) T ℓ → 1` as `T → ∞` (`II.tex:187`).
- `Papers.arxiv_2309_05998.rateBias_density_denom_ne_counterexample`: genuine Bellman–Harris
  counterexample at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `t = 0`,
  `T = 1` to the denominator `1 - F_t(0)` in `II.tex:183` (which must be `1 - F_T(0)`).
- `Papers.arxiv_2309_05998.dirac_one_renewal_boundary_counterexample`: genuine Bellman–Harris
  counterexample at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `T = 1`
  to the non-strict renewal boundary `τ_{j+1} ≥ T` (`II.tex:257, 292, 304, 328, 348`) and the
  reversed inequality `τ_1 ≤ T` (`II.tex:312`).

## Source correspondence

- `II.tex`: Section 2 (`II.tex:183`, `II.tex:187`), Section 4
  (`II.tex:257`), Section 5 (`II.tex:292`, `II.tex:304`, `II.tex:312`, `II.tex:328`), and Section 6
  (`II.tex:348`).

## Formalization Notes

- `II.tex:183` writes `F_T'(s) / (1 - F_t(0))` instead of `F_T'(s) / (1 - F_T(0))`.
- `II.tex:257, 292, 304, 328, 348` write `τ_{j+1} ≥ T` instead of `τ_{j+1} > T`, and `II.tex:312`
  writes `τ_1 ≤ T` instead of `τ_1 > T`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2309_05998

open ProbabilityTheory TauCeti.Probability

/-! ### 1. Supercritical asymptotic stabilization of the ancestral rate bias -/

section SupercriticalStabilization

private lemma exists_two_le_measureReal_pos_of_isSupercriticalOffspring (ν : Measure ℕ)
    [hν : IsSupercriticalOffspring ν] :
    ∃ k : ℕ, 2 ≤ k ∧ 0 < ν.real {k} := by
  by_contra hall
  push Not at hall
  have hzero : ∀ k : ℕ, 2 ≤ k → ν.real {k} = 0 := fun k hk ↦
    le_antisymm (hall k hk) measureReal_nonneg
  have hmean : offspringMean ν = ν.real {1} := by
    rw [offspringMean_def, integral_countable hν.toHasFiniteOffspringMean.integrable_natCast,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [hzero k hk]
  have hle1 : ν.real {1} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  linarith [hν.one_lt_offspringMean]

private lemma pow_convex_Icc {a b lam : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (k : ℕ) :
    ((1 - lam) * a + lam * b) ^ k ≤ (1 - lam) * a ^ k + lam * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc_nn : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
    have h1l : 0 ≤ 1 - lam := sub_nonneg.mpr hl1
    have hprod : ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) ≤
        (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) := by
      rcases le_total a b with hab | hba
      · have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha hab k
        have hd : 0 ≤ (1 - lam) * lam * (b - a) * (b ^ k - a ^ k) :=
          mul_nonneg (mul_nonneg (mul_nonneg h1l hl0) (sub_nonneg.mpr hab)) (sub_nonneg.mpr hpow)
        linarith [show (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) -
            ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) =
            (1 - lam) * lam * (b - a) * (b ^ k - a ^ k) by ring]
      · have hpow : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hba k
        have hd : 0 ≤ (1 - lam) * lam * (a - b) * (a ^ k - b ^ k) :=
          mul_nonneg (mul_nonneg (mul_nonneg h1l hl0) (sub_nonneg.mpr hba)) (sub_nonneg.mpr hpow)
        linarith [show (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) -
            ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) =
            (1 - lam) * lam * (a - b) * (a ^ k - b ^ k) by ring]
    calc ((1 - lam) * a + lam * b) ^ (k + 1)
        = ((1 - lam) * a + lam * b) * ((1 - lam) * a + lam * b) ^ k := by ring
      _ ≤ ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ k + lam * b ^ k) :=
          mul_le_mul_of_nonneg_left ih hc_nn
      _ ≤ (1 - lam) * a ^ (k + 1) + lam * b ^ (k + 1) := hprod

private lemma pow_strictConvex_Icc {a b lam : ℝ} (ha : 0 ≤ a) (hab : a < b) (hl0 : 0 < lam)
    (hl1 : lam < 1) {k : ℕ} (hk : 2 ≤ k) :
    ((1 - lam) * a + lam * b) ^ k < (1 - lam) * a ^ k + lam * b ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hb : 0 ≤ b := ha.trans hab.le
  have hc_nn : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
  have h1l : 0 < 1 - lam := sub_pos.mpr hl1
  have hpow_lt : a ^ (1 + m) < b ^ (1 + m) := pow_lt_pow_left₀ hab ha (by omega)
  have hdiff_pos : 0 < (1 - lam) * lam * (b - a) * (b ^ (1 + m) - a ^ (1 + m)) :=
    mul_pos (mul_pos (mul_pos h1l hl0) (sub_pos.mpr hab)) (sub_pos.mpr hpow_lt)
  have hprod : ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) <
      (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) := by
    linarith [show (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) -
        ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) =
        (1 - lam) * lam * (b - a) * (b ^ (1 + m) - a ^ (1 + m)) by ring]
  calc ((1 - lam) * a + lam * b) ^ (2 + m)
      = ((1 - lam) * a + lam * b) * ((1 - lam) * a + lam * b) ^ (1 + m) := by ring
    _ ≤ ((1 - lam) * a + lam * b) * ((1 - lam) * a ^ (1 + m) + lam * b ^ (1 + m)) :=
        mul_le_mul_of_nonneg_left (pow_convex_Icc ha hb hl0.le hl1.le (1 + m)) hc_nn
    _ < (1 - lam) * a ^ (2 + m) + lam * b ^ (2 + m) := hprod

private lemma pgf_strictConvex_Icc (ν : Measure ℕ) [IsSupercriticalOffspring ν] {a b lam : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hl0 : 0 < lam) (hl1 : lam < 1) :
    TauCeti.Probability.pgf id ν ((1 - lam) * a + lam * b) <
      (1 - lam) * TauCeti.Probability.pgf id ν a + lam * TauCeti.Probability.pgf id ν b := by
  have hb0 : 0 ≤ b := ha0.trans hab.le
  have ha1 : a ≤ 1 := hab.le.trans hb1
  have hc0 : 0 ≤ (1 - lam) * a + lam * b := by nlinarith
  have hc1 : (1 - lam) * a + lam * b ≤ 1 := by nlinarith
  have habs_a : |a| ≤ 1 := abs_le.mpr ⟨by linarith, ha1⟩
  have habs_b : |b| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
  have habs_c : |(1 - lam) * a + lam * b| ≤ 1 := abs_le.mpr ⟨by linarith, hc1⟩
  rw [TauCeti.Probability.pgf_eq_tsum ν (t := (1 - lam) * a + lam * b) habs_c,
    TauCeti.Probability.pgf_eq_tsum ν (t := a) habs_a,
    TauCeti.Probability.pgf_eq_tsum ν (t := b) habs_b]
  have hsum_a : Summable (fun k : ℕ ↦ ν.real {k} * a ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_a).summable
  have hsum_b : Summable (fun k : ℕ ↦ ν.real {k} * b ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_b).summable
  have hsum_c : Summable (fun k : ℕ ↦ ν.real {k} * ((1 - lam) * a + lam * b) ^ k) :=
    (TauCeti.Probability.hasSum_pgf ν habs_c).summable
  have hsum_rhs : Summable (fun k : ℕ ↦
      (1 - lam) * (ν.real {k} * a ^ k) + lam * (ν.real {k} * b ^ k)) :=
    (hsum_a.mul_left (1 - lam)).add (hsum_b.mul_left lam)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hsum_a.mul_left (1 - lam)).tsum_add (hsum_b.mul_left lam)]
  obtain ⟨k₀, hk₀, hpos_k₀⟩ := exists_two_le_measureReal_pos_of_isSupercriticalOffspring ν
  refine Summable.tsum_lt_tsum (i := k₀) (fun k ↦ ?_) ?_ hsum_c hsum_rhs
  · have hle := pow_convex_Icc ha0 hb0 hl0.le hl1.le k
    calc ν.real {k} * ((1 - lam) * a + lam * b) ^ k
        ≤ ν.real {k} * ((1 - lam) * a ^ k + lam * b ^ k) :=
          mul_le_mul_of_nonneg_left hle measureReal_nonneg
      _ = (1 - lam) * (ν.real {k} * a ^ k) + lam * (ν.real {k} * b ^ k) := by ring
  · have hlt := pow_strictConvex_Icc ha0 hab hl0 hl1 hk₀
    calc ν.real {k₀} * ((1 - lam) * a + lam * b) ^ k₀
        < ν.real {k₀} * ((1 - lam) * a ^ k₀ + lam * b ^ k₀) :=
          mul_lt_mul_of_pos_left hlt hpos_k₀
      _ = (1 - lam) * (ν.real {k₀} * a ^ k₀) + lam * (ν.real {k₀} * b ^ k₀) := by ring

private lemma pgf_lt_self_of_gt_gwExtinctionProb (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {z : ℝ} (hqz : gwExtinctionProb ν < z) (hz1 : z < 1) :
    TauCeti.Probability.pgf id ν z < z := by
  have hq0 : 0 ≤ gwExtinctionProb ν := (gwExtinctionProb_mem_Icc ν).1
  let lam : ℝ := (z - gwExtinctionProb ν) / (1 - gwExtinctionProb ν)
  have h1q : 0 < 1 - gwExtinctionProb ν := by linarith
  have hl0 : 0 < lam := div_pos (sub_pos.mpr hqz) h1q
  have hl1 : lam < 1 := (div_lt_one h1q).mpr (by linarith)
  have hcomb : (1 - lam) * gwExtinctionProb ν + lam * 1 = z := by
    dsimp [lam]; field_simp [h1q.ne']; ring
  have hsc := pgf_strictConvex_Icc ν hq0 (hqz.trans hz1) le_rfl hl0 hl1
  rw [hcomb, pgf_gwExtinctionProb, TauCeti.Probability.pgf_one, probReal_univ, mul_one] at hsc
  linarith

end SupercriticalStabilization

/-! ### 1b. General-lifetime supercritical and critical rate-bias stabilization (`II.tex:187`) -/

section GeneralAndCriticalStabilization

/-- Constant `gwExtinctionProb ν` solves the Bellman–Harris PGF renewal equation, so
`bhPGF ν μ t (gwExtinctionProb ν) = gwExtinctionProb ν` for every `t : ℝ≥0` and non-explosive
`(ν, μ)`. -/
private lemma bhPGF_gwExtinctionProb_eq (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (t : ℝ≥0) :
    bhPGF ν μ t (gwExtinctionProb ν) = gwExtinctionProb ν := by
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith [hq_mem.1], hq_mem.2⟩
  refine (eq_bhPGF_of_renewalEq ν μ h0 hq_abs (measurable_const (a := q))
    (fun _ ↦ hq_abs) (fun u ↦ ?_) t).symm
  rw [pgf_gwExtinctionProb, setIntegral_const, smul_eq_mul, mul_comm (μ.real (Iic u)), ← mul_add]
  have hpart : μ.real (Ioi u) + μ.real (Iic u) = 1 := by
    have hcompl : (Ioi u)ᶜ = Iic u := by ext x; simp
    rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Ioi]
    ring
  rw [hpart, mul_one]

private lemma bhPopSize_pos_of_le_of_lt_top {ω : List ℕ → ℕ × ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t)
    (hfin : bhBornCount ω s < ⊤) (hpos : 0 < bhPopSize ω t) : 0 < bhPopSize ω s := by
  have hne : (bhAliveAtSet ω t).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : bhPopCount ω t = 0 := by simp [bhPopCount_def, hemp]
    rw [bhPopSize_def, h0] at hpos
    simp at hpos
  obtain ⟨v, hv⟩ := hne
  let A : Finset ℕ := (Finset.range (v.length + 1)).filter fun k ↦ bhBirthTime ω (v.take k) ≤ s
  have h0_mem : 0 ∈ A := by simp [A]
  let k := A.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ A := Finset.max'_mem A ⟨0, h0_mem⟩
  have hk_le : k ≤ v.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_birth : bhBirthTime ω (v.take k) ≤ s := (Finset.mem_filter.mp hk_mem).2
  have hk_alive : ulamHarrisAlive (bhOffspring ω) (v.take k) = true :=
    ulamHarrisAlive_of_prefix (List.take_prefix k v) hv.1
  have hk_death : s < bhDeathTime ω (v.take k) := by
    rcases eq_or_lt_of_le hk_le with hkeq | hklt
    · rw [hkeq, List.take_length]
      exact hst.trans_lt hv.2.2
    · have hk1_not : k + 1 ∉ A := fun h ↦ by linarith [Finset.le_max' A (k + 1) h]
      have hk1_mem_range : k + 1 ∈ Finset.range (v.length + 1) :=
        Finset.mem_range.mpr (Nat.succ_lt_succ hklt)
      have hgt : s < bhBirthTime ω (v.take (k + 1)) := by
        by_contra hle
        exact hk1_not (Finset.mem_filter.mpr ⟨hk1_mem_range, not_lt.mp hle⟩)
      have htake : v.take (k + 1) = v.take k ++ [v[k]] := List.take_succ_eq_append_getElem hklt
      rwa [htake, bhBirthTime_snoc, ← bhDeathTime_def] at hgt
  have hmem_s : v.take k ∈ bhAliveAtSet ω s := ⟨hk_alive, hk_birth, hk_death⟩
  have hcnt_ge : ((1 : ℕ) : ℝ≥0∞) ≤ bhPopCount ω s := by
    rw [bhPopCount_def, Nat.cast_one]
    calc (1 : ℝ≥0∞) = (bhAliveAtSet ω s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (v.take k) := by
          simp [hmem_s]
      _ ≤ ∑' u : List ℕ, (bhAliveAtSet ω s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u :=
          le_tsum (fun u ↦ (bhAliveAtSet ω s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) (v.take k)
  have hcnt_top : bhPopCount ω s < ⊤ := (bhPopCount_le_bhBornCount ω s).trans_lt hfin
  rw [← natCast_bhPopSize_of_lt_top hcnt_top] at hcnt_ge
  exact Nat.cast_le.mp hcnt_ge

private lemma monotone_bhPGF_zero (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    Monotone (fun t : ℝ≥0 ↦ bhPGF ν μ t 0) := by
  intro s t hst
  simp only [bhPGF_zero_arg]
  have hsub : {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω s = 0} ∩
      {ω : List ℕ → ℕ × ℝ≥0 | ∀ u : ℝ≥0, bhBornCount ω u < ⊤} ⊆
      {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω t = 0} := by
    rintro ω ⟨hs0, hfin⟩
    have hs0' : bhPopSize ω s = 0 := hs0
    by_contra hne
    have hpos : 0 < bhPopSize ω t := Nat.pos_of_ne_zero hne
    have hpos_s := bhPopSize_pos_of_le_of_lt_top hst (hfin s) hpos
    omega
  have hae := ae_forall_bhBornCount_lt_top ν μ h0
  have hmeas_eq : (bhTreeMeasure ν μ).real {ω | bhPopSize ω s = 0} =
      (bhTreeMeasure ν μ).real
        ({ω | bhPopSize ω s = 0} ∩ {ω | ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    have hcov : {ω : List ℕ → ℕ × ℝ≥0 | bhPopSize ω s = 0} ⊆
        ({ω | bhPopSize ω s = 0} ∩ {ω | ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) ∪
          {ω | ¬ ∀ u : ℝ≥0, bhBornCount ω u < ⊤} := by
      intro ω hω
      by_cases hfin : ∀ u : ℝ≥0, bhBornCount ω u < ⊤
      · exact Or.inl ⟨hω, hfin⟩
      · exact Or.inr hfin
    calc (bhTreeMeasure ν μ) {ω | bhPopSize ω s = 0}
        ≤ (bhTreeMeasure ν μ)
            (({ω | bhPopSize ω s = 0} ∩ {ω | ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) ∪
              {ω | ¬ ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) := measure_mono hcov
      _ ≤ (bhTreeMeasure ν μ)
            ({ω | bhPopSize ω s = 0} ∩ {ω | ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) +
            (bhTreeMeasure ν μ) {ω | ¬ ∀ u : ℝ≥0, bhBornCount ω u < ⊤} :=
          measure_union_le _ _
      _ = (bhTreeMeasure ν μ)
            ({ω | bhPopSize ω s = 0} ∩ {ω | ∀ u : ℝ≥0, bhBornCount ω u < ⊤}) := by
          rw [ae_iff.mp hae, add_zero]
  rw [hmeas_eq]
  exact measureReal_mono hsub

/-- Convergence of the Bellman–Harris extinction probability `bhPGF ν μ T 0` to
`gwExtinctionProb ν` as `T → ∞` for every non-explosive finite-mean `(ν, μ)`. -/
theorem tendsto_bhPGF_zero_atTop (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    Tendsto (fun T : ℝ≥0 ↦ bhPGF ν μ T 0) atTop (𝓝 (gwExtinctionProb ν)) := by
  let p : ℝ≥0 → ℝ := fun T ↦ bhPGF ν μ T 0
  have hp_mono : Monotone p := monotone_bhPGF_zero ν μ h0
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hp_le_q : ∀ T : ℝ≥0, p T ≤ gwExtinctionProb ν := fun T ↦ by
    calc bhPGF ν μ T 0
        ≤ bhPGF ν μ T (gwExtinctionProb ν) :=
          monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ hq_mem hq_mem.1
      _ = gwExtinctionProb ν := bhPGF_gwExtinctionProb_eq ν μ h0 T
  have hbdd : BddAbove (range p) := ⟨gwExtinctionProb ν, by rintro _ ⟨T, rfl⟩; exact hp_le_q T⟩
  let q₀ := ⨆ T : ℝ≥0, p T
  have ht_q₀ : Tendsto p atTop (𝓝 q₀) := tendsto_atTop_ciSup hp_mono hbdd
  have hq0_mem : q₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨(bhPGF_mem_Icc ν μ 0 ⟨le_rfl, zero_le_one⟩).1.trans (le_ciSup hbdd 0),
      (ciSup_le hp_le_q).trans hq_mem.2⟩
  have hcont_pgf : ContinuousOn (TauCeti.Probability.pgf id ν) (Icc (-1 : ℝ) 1) := by
    have hdirac := continuousOn_bhPGF_Icc ν (Measure.dirac 1) 1
    refine hdirac.congr fun s hs ↦ ?_
    simpa using (bhPGF_dirac_one_natCast ν 1 (abs_le.mpr hs)).symm
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun T x ↦
    if x ≤ T then TauCeti.Probability.pgf id ν (p (T - x)) else 0
  have hF_meas : ∀ T : ℝ≥0, AEStronglyMeasurable (F T) μ := fun T ↦ by
    have hm_pgf : Measurable fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (p (T - x)) := by
      have hcon : (fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (p (T - x))) =
          fun x ↦ bhPGF ν (Measure.dirac 1) 1 (p (T - x)) := funext fun x ↦ by
        dsimp only [p]
        have hmem := bhPGF_mem_Icc ν μ (T - x) ⟨le_rfl, zero_le_one⟩
        simpa using (bhPGF_dirac_one_natCast ν 1
          (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)).symm
      rw [hcon]
      exact ((measurable_uncurry_bhPGF ν (Measure.dirac 1)).comp
        (measurable_const.prodMk measurable_id)).comp
        ((measurable_bhPGF ν μ 0).comp (measurable_const.sub measurable_id))
    exact (Measurable.ite measurableSet_Iic hm_pgf measurable_const).aestronglyMeasurable
  have hF_bdd : ∀ T : ℝ≥0, ∀ᵐ x ∂μ, ‖F T x‖ ≤ (1 : ℝ) := fun T ↦
    Eventually.of_forall fun x ↦ by
      dsimp only [F]
      split_ifs
      · rw [Real.norm_eq_abs]
        have hmem := bhPGF_mem_Icc ν μ (T - x) ⟨le_rfl, zero_le_one⟩
        have heq1 : TauCeti.Probability.pgf id ν (p (T - x)) =
            bhPGF ν (Measure.dirac 1) 1 (p (T - x)) := by
          dsimp only [p]
          simpa using (bhPGF_dirac_one_natCast ν 1
            (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)).symm
        rw [heq1]
        have hmem2 := bhPGF_mem_Icc ν (Measure.dirac 1) 1 hmem
        exact abs_le.mpr ⟨by linarith [hmem2.1], hmem2.2⟩
      · simp
  have hF_lim : ∀ᵐ x ∂μ,
      Tendsto (fun T : ℝ≥0 ↦ F T x) atTop (𝓝 (TauCeti.Probability.pgf id ν q₀)) :=
    Eventually.of_forall fun x ↦ by
      have hsub : Tendsto (fun T : ℝ≥0 ↦ T - x) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b + x, fun T hT ↦ le_tsub_of_add_le_right hT⟩
      have hlim_p : Tendsto (fun T : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (p (T - x))) atTop
          (𝓝 (TauCeti.Probability.pgf id ν q₀)) := by
        refine (hcont_pgf q₀ ⟨by linarith [hq0_mem.1], hq0_mem.2⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_q₀.comp hsub)
            (Eventually.of_forall fun T ↦ ?_))
        have hmem := bhPGF_mem_Icc ν μ (T - x) ⟨le_rfl, zero_le_one⟩
        exact ⟨by linarith [hmem.1], hmem.2⟩
      refine hlim_p.congr' ?_
      filter_upwards [eventually_ge_atTop x] with T hTx
      simp [F, hTx]
  have hF_eq : ∀ T : ℝ≥0, p T = ∫ x : ℝ≥0, F T x ∂μ := fun T ↦ by
    dsimp only [p]
    rw [bhPGF_eq_renewal ν μ h0 T (by norm_num), zero_mul, zero_add,
      ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ≤ T <;> simp [F, p, hx]
  have ht_int : Tendsto p atTop (𝓝 (TauCeti.Probability.pgf id ν q₀)) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bdd) (integrable_const (1 : ℝ)) hF_lim
    simpa [← hF_eq] using hdom
  have hfix : TauCeti.Probability.pgf id ν q₀ = q₀ := tendsto_nhds_unique ht_int ht_q₀
  have hq_le : gwExtinctionProb ν ≤ q₀ :=
    (isLeast_gwExtinctionProb ν).2 ⟨hq0_mem, hfix⟩
  have hq0_eq : q₀ = gwExtinctionProb ν := le_antisymm (ciSup_le hp_le_q) hq_le
  rwa [hq0_eq] at ht_q₀

/-- Convergence of `bhPGF ν μ T s` to `gwExtinctionProb ν` as `T → ∞` for any general
supercritical finite-mean offspring law `ν`, general lifetime law `μ` satisfying nonexplosion
`offspringMean ν * μ.real {0} < 1`, and `s ∈ [0, 1)`. -/
theorem tendsto_bhPGF_atTop_of_isSupercriticalOffspring (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsSupercriticalOffspring ν] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν * μ.real {0} < 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun T : ℝ≥0 ↦ bhPGF ν μ T s) atTop (𝓝 (gwExtinctionProb ν)) := by
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hq1 : q < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
  let f : ℝ≥0 → ℝ := fun T ↦ bhPGF ν μ T s
  have hf_mem : ∀ T : ℝ≥0, f T ∈ Icc (0 : ℝ) 1 := fun T ↦
    bhPGF_mem_Icc ν μ T ⟨hs.1, hs.2.le⟩
  have hf_le_bound : ∀ T : ℝ≥0, f T ≤ q + s * (1 - q) := fun T ↦ by
    have hsum := hasSum_bhPGF ν μ T hs_abs
    let P := bhTreeMeasure ν μ
    have h0_le_q : P.real {ω | bhPopSize ω T = 0} ≤ q := by
      rw [← bhPGF_zero_arg]
      calc bhPGF ν μ T 0
          ≤ bhPGF ν μ T q := monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ hq_mem hq_mem.1
        _ = q := bhPGF_gwExtinctionProb_eq ν μ h0 T
    have hsum_succ : HasSum (fun n : ℕ ↦ P.real {ω | bhPopSize ω T = n + 1})
        (1 - P.real {ω | bhPopSize ω T = 0}) := by
      have h1 := (hasSum_bhPGF ν μ T (by norm_num : |(1 : ℝ)| ≤ 1))
      simp only [one_pow, mul_one, bhPGF_one_arg] at h1
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h1
    have hpow_le : ∀ n : ℕ, P.real {ω | bhPopSize ω T = n + 1} * s ^ (n + 1) ≤
        P.real {ω | bhPopSize ω T = n + 1} * s := fun n ↦
      mul_le_mul_of_nonneg_left
        (by rw [pow_succ]; exact mul_le_of_le_one_left hs.1 (pow_le_one₀ hs.1 hs.2.le))
        measureReal_nonneg
    have hsum_s : Summable (fun n : ℕ ↦ P.real {ω | bhPopSize ω T = n + 1} * s ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum.summable
    have hdecomp : f T = P.real {ω | bhPopSize ω T = 0} +
        ∑' n : ℕ, P.real {ω | bhPopSize ω T = n + 1} * s ^ (n + 1) := by
      dsimp only [f]
      rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add, pow_zero, mul_one]
    have hle1 : f T ≤ P.real {ω | bhPopSize ω T = 0} +
        s * (1 - P.real {ω | bhPopSize ω T = 0}) := by
      rw [hdecomp]
      gcongr
      calc ∑' n : ℕ, P.real {ω | bhPopSize ω T = n + 1} * s ^ (n + 1)
          ≤ ∑' n : ℕ, P.real {ω | bhPopSize ω T = n + 1} * s :=
            hsum_s.tsum_le_tsum hpow_le (hsum_succ.summable.mul_right s)
        _ = (∑' n : ℕ, P.real {ω | bhPopSize ω T = n + 1}) * s := tsum_mul_right
        _ = s * (1 - P.real {ω | bhPopSize ω T = 0}) := by rw [hsum_succ.tsum_eq, mul_comm]
    have hle2 : P.real {ω | bhPopSize ω T = 0} + s * (1 - P.real {ω | bhPopSize ω T = 0}) ≤
        q + s * (1 - q) := by
      nlinarith [hs.1, hs.2, h0_le_q]
    exact hle1.trans hle2
  have hbound_lt : q + s * (1 - q) < 1 := by nlinarith [hq1, hs.2]
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop f :=
    ⟨1, eventually_atTop.mpr ⟨0, fun T _ ↦ (hf_mem T).2⟩⟩
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_atTop.mpr ⟨0, fun T _ ↦ (hf_mem T).1⟩⟩
  let L := Filter.limsup f atTop
  have hL_ge0 : 0 ≤ L := Filter.le_limsup_of_frequently_le
    (Eventually.of_forall fun T ↦ (hf_mem T).1).frequently hbdd_above
  have hL_le : L ≤ q + s * (1 - q) := Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
    (Eventually.of_forall hf_le_bound)
  have hL_lt1 : L < 1 := hL_le.trans_lt hbound_lt
  have hmono_pgf : MonotoneOn (TauCeti.Probability.pgf id ν) (Icc (0 : ℝ) 1) := by
    have hdirac := monotoneOn_bhPGF_Icc ν (Measure.dirac 1) 1
    refine hdirac.congr fun x hx ↦ ?_
    simpa using bhPGF_dirac_one_natCast ν 1 (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hcont_pgf : ContinuousOn (TauCeti.Probability.pgf id ν) (Icc (-1 : ℝ) 1) := by
    have hdirac := continuousOn_bhPGF_Icc ν (Measure.dirac 1) 1
    refine hdirac.congr fun x hx ↦ ?_
    simpa using (bhPGF_dirac_one_natCast ν 1 (abs_le.mpr hx)).symm
  have hL_le_pgf : L ≤ TauCeti.Probability.pgf id ν L := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := (Metric.continuousWithinAt_iff.mp
      (hcont_pgf L ⟨by linarith [hL_ge0], hL_lt1.le⟩)) (ε / 2) (half_pos hε)
    let δ' := min δ (1 - L) / 2
    have hδ' : 0 < δ' := half_pos (lt_min hδ (sub_pos.mpr hL_lt1))
    have h_ev_lt : ∀ᶠ T in atTop, f T < L + δ' :=
      eventually_lt_of_limsup_lt (by linarith) hbdd_above
    rw [eventually_atTop] at h_ev_lt
    obtain ⟨T₀, hT₀⟩ := h_ev_lt
    have hL_add_le : L + δ' ≤ 1 := by
      have : δ' ≤ (1 - L) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
    have hpgf_near : TauCeti.Probability.pgf id ν (L + δ') <
        TauCeti.Probability.pgf id ν L + ε / 2 := by
      have hmem : L + δ' ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hL_ge0, hδ'], hL_add_le⟩
      have hdist : dist (L + δ') L < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ']
        exact (half_lt_self (lt_min hδ (sub_pos.mpr hL_lt1))).trans_le (min_le_left _ _)
      have hbd := hball hmem hdist
      rw [Real.dist_eq] at hbd
      linarith [(le_abs_self _).trans_lt hbd]
    have htail : Tendsto (fun M : ℝ≥0 ↦ μ.real (Ioi M)) atTop (𝓝 0) := by
      have hcompl : (fun M : ℝ≥0 ↦ μ.real (Ioi M)) = fun M ↦ 1 - μ.real (Iic M) := by
        funext M
        have h : (Iic M)ᶜ = Ioi M := by ext x; simp
        rw [← h, probReal_compl_eq_one_sub measurableSet_Iic]
      rw [hcompl]
      have hlim_iic : Tendsto (fun M : ℝ≥0 ↦ μ.real (Iic M)) atTop (𝓝 1) := by
        have h1 : (1 : ℝ) = μ.real Set.univ := by simp
        rw [h1]
        simp only [measureReal_def]
        refine (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp ?_
        have hUnion : (⋃ M : ℕ, Iic (M : ℝ≥0)) = Set.univ := by
          ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
          exact exists_nat_ge x
        have hnat := tendsto_measure_iUnion_atTop (μ := μ) fun a b hab ↦
          Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
        rw [hUnion] at hnat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le
          (hnat.comp (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)))
          tendsto_const_nhds
          (fun M ↦ measure_mono (Iic_subset_Iic.mpr (by exact_mod_cast Nat.floor_le M.coe_nonneg)))
          (fun M ↦ measure_mono (subset_univ _))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_iic
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail) (ε / 4) (by positivity)
    have hM_bound : μ.real (Ioi M) < ε / 4 := by
      have h0 := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h0
      exact h0
    have h_ev_bound : ∀ T ≥ T₀ + M, f T ≤ 2 * μ.real (Ioi M) +
        TauCeti.Probability.pgf id ν (L + δ') := fun T hT ↦ by
      dsimp only [f]
      rw [bhPGF_eq_renewal ν μ h0 T hs_abs]
      have hsplit : Iic T = Iic M ∪ Ioc M T :=
        (Iic_union_Ioc_eq_Iic (le_trans le_add_self hT)).symm
      have hdisj : Disjoint (Iic M) (Ioc M T) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
      have hm_pgf : Measurable fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (f (T - x)) := by
        have hcon : (fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (f (T - x))) =
            fun x ↦ bhPGF ν (Measure.dirac 1) 1 (f (T - x)) := funext fun x ↦ by
          dsimp only [f]
          have hmem := hf_mem (T - x)
          simpa using (bhPGF_dirac_one_natCast ν 1
            (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)).symm
        rw [hcon]
        exact ((measurable_uncurry_bhPGF ν (Measure.dirac 1)).comp
          (measurable_const.prodMk measurable_id)).comp
          ((measurable_bhPGF ν μ s).comp (measurable_const.sub measurable_id))
      have hbd_pgf : ∀ x : ℝ≥0, ‖TauCeti.Probability.pgf id ν (f (T - x))‖ ≤ (1 : ℝ) := fun x ↦ by
        rw [Real.norm_eq_abs]
        have hmem := hf_mem (T - x)
        have heq1 : TauCeti.Probability.pgf id ν (f (T - x)) =
            bhPGF ν (Measure.dirac 1) 1 (f (T - x)) := by
          dsimp only [f]
          simpa using (bhPGF_dirac_one_natCast ν 1
            (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩)).symm
        rw [heq1]
        have hmem2 := bhPGF_mem_Icc ν (Measure.dirac 1) 1 hmem
        exact abs_le.mpr ⟨by linarith [hmem2.1], hmem2.2⟩
      have hint_M : IntegrableOn (fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (f (T - x)))
          (Iic M) μ :=
        (integrable_const (1 : ℝ)).integrableOn.mono' hm_pgf.aestronglyMeasurable
          (Eventually.of_forall hbd_pgf)
      have hint_rest : IntegrableOn (fun x : ℝ≥0 ↦ TauCeti.Probability.pgf id ν (f (T - x)))
          (Ioc M T) μ :=
        (integrable_const (1 : ℝ)).integrableOn.mono' hm_pgf.aestronglyMeasurable
          (Eventually.of_forall hbd_pgf)
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint_M hint_rest]
      have hb1 : s * μ.real (Ioi T) ≤ μ.real (Ioi M) := by
        have h1 : s * μ.real (Ioi T) ≤ 1 * μ.real (Ioi T) :=
          mul_le_mul_of_nonneg_right hs.2.le measureReal_nonneg
        have h2 : μ.real (Ioi T) ≤ μ.real (Ioi M) :=
          measureReal_mono (Ioi_subset_Ioi (le_trans le_add_self hT))
        linarith
      have hb2 : ∫ x in Iic M, TauCeti.Probability.pgf id ν (f (T - x)) ∂μ ≤
          TauCeti.Probability.pgf id ν (L + δ') := by
        calc ∫ x in Iic M, TauCeti.Probability.pgf id ν (f (T - x)) ∂μ
            ≤ ∫ _ in Iic M, TauCeti.Probability.pgf id ν (L + δ') ∂μ := by
              refine setIntegral_mono_on hint_M (integrable_const _).integrableOn
                measurableSet_Iic fun x hx ↦ ?_
              have hTx : T₀ ≤ T - x := by
                have hxM : x ≤ M := hx
                exact le_tsub_of_add_le_right (le_trans (add_le_add_right hxM T₀) hT)
              exact hmono_pgf (hf_mem (T - x)) ⟨by linarith [hL_ge0, hδ'], hL_add_le⟩
                (hT₀ (T - x) hTx).le
          _ = μ.real (Iic M) * TauCeti.Probability.pgf id ν (L + δ') := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * TauCeti.Probability.pgf id ν (L + δ') := by
              refine mul_le_mul_of_nonneg_right measureReal_le_one ?_
              have h0_nn : 0 ≤ TauCeti.Probability.pgf id ν 0 := by
                simp
              exact h0_nn.trans (hmono_pgf ⟨le_rfl, zero_le_one⟩
                ⟨by linarith [hL_ge0, hδ'], hL_add_le⟩ (by linarith [hL_ge0, hδ']))
          _ = TauCeti.Probability.pgf id ν (L + δ') := one_mul _
      have hb3 : ∫ x in Ioc M T, TauCeti.Probability.pgf id ν (f (T - x)) ∂μ ≤
          μ.real (Ioi M) := by
        calc ∫ x in Ioc M T, TauCeti.Probability.pgf id ν (f (T - x)) ∂μ
            ≤ ∫ _ in Ioc M T, (1 : ℝ) ∂μ := by
              refine setIntegral_mono_on hint_rest (integrable_const _).integrableOn
                measurableSet_Ioc fun x _ ↦ ?_
              have h := hbd_pgf x
              rw [Real.norm_eq_abs] at h
              exact (le_abs_self _).trans h
          _ = μ.real (Ioc M T) := by simp
          _ ≤ μ.real (Ioi M) := measureReal_mono Ioc_subset_Ioi_self
      linarith
    have hL_bound : L ≤ 2 * μ.real (Ioi M) + TauCeti.Probability.pgf id ν (L + δ') :=
      Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le
        (eventually_atTop.mpr ⟨T₀ + M, h_ev_bound⟩)
    linarith
  have hL_le_q : L ≤ q := by
    by_contra hlt
    push Not at hlt
    exact absurd hL_le_pgf (not_le_of_gt (pgf_lt_self_of_gt_gwExtinctionProb ν hlt hL_lt1))
  have hlim_0 := tendsto_bhPGF_zero_atTop ν μ h0
  have hq_le_liminf : q ≤ Filter.liminf f atTop := by
    dsimp only [q]
    rw [← hlim_0.liminf_eq]
    exact Filter.liminf_le_liminf
      (Eventually.of_forall fun T ↦ monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩
        ⟨hs.1, hs.2.le⟩ hs.1)
      ⟨0, eventually_atTop.mpr ⟨0, fun T _ ↦ (bhPGF_mem_Icc ν μ T ⟨le_rfl, zero_le_one⟩).1⟩⟩
      hbdd_above.isCoboundedUnder_ge
  exact tendsto_of_le_liminf_of_limsup_le hq_le_liminf hL_le_q hbdd_above hbdd_below

/-- General rate-bias stabilization (`II.tex:187`): whenever `{0 < N_T}` eventually has positive
probability (`bhPGF ν μ T 0 < 1`) and the conditional maximal uniform marker `S` converges in
probability to `1` on `{0 < N_T}` (equivalently
`P(S ≤ s | 0 < N_T) = (bhPGF ν μ T s - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0) → 0` for all
`s ∈ [0, 1)`), one has `bhRateBias ν μ (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_atTop_of_tendsto_survival_ratio (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hsurv : ∀ᶠ T : ℝ≥0 in atTop, bhPGF ν μ T 0 < 1)
    (hprob : ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun T : ℝ≥0 ↦ (bhPGF ν μ T s - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0))
        atTop (𝓝 0))
    (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν μ (T - u) T ℓ) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_g : ContinuousOn (fun s : ℝ ↦ (bhPGF ν μ u s) ^ (ℓ - 1)) (Icc 0 1) :=
    ((continuousOn_bhPGF_Icc ν μ u).mono (Icc_subset_Icc (by norm_num) le_rfl)).pow (ℓ - 1)
  have hg1 : (bhPGF ν μ u 1) ^ (ℓ - 1) = 1 := by simp [bhPGF_one_arg ν μ u]
  have hnear1 := (Metric.continuousWithinAt_iff.mp (hcont_g 1 ⟨zero_le_one, le_rfl⟩))
    (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := hnear1
  let s₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hs₀1 : s₀ < 1 := max_lt (by norm_num) (by linarith)
  have htail_le : ∀ s ∈ Ico s₀ 1, 1 - (bhPGF ν μ u s) ^ (ℓ - 1) ≤ ε / 2 := fun s hs ↦ by
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs₀0.le.trans hs.1, hs.2.le⟩
    have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs.2])]
      have hge : 1 - δ / 2 ≤ s₀ := le_max_right _ _
      linarith [hs.1]
    have hgd := hball hs_mem hdist
    rw [hg1, Real.dist_eq, abs_sub_comm] at hgd
    exact (le_abs_self _).trans hgd.le
  have hlim_ratio := Metric.tendsto_atTop.mp (hprob s₀ ⟨hs₀0.le, hs₀1⟩) (ε / 2) (half_pos hε)
  rw [eventually_atTop] at hsurv
  obtain ⟨T₀, hT₀⟩ := hsurv
  obtain ⟨T₁, hT₁⟩ := hlim_ratio
  refine ⟨max u (max T₀ T₁), fun T hT ↦ ?_⟩
  have huT : u ≤ T := (le_max_left u _).trans hT
  have hT0_le : T₀ ≤ T := (le_max_left T₀ T₁).trans ((le_max_right u _).trans hT)
  have hT1_le : T₁ ≤ T := (le_max_right T₀ T₁).trans ((le_max_right u _).trans hT)
  have hFT0_lt : bhPGF ν μ T 0 < 1 := hT₀ T hT0_le
  have hden_pos : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr hFT0_lt
  have hbias_le : bhRateBias ν μ (T - u) T ℓ ≤ 1 :=
    bhRateBias_le_one ν μ (T - u) T ℓ hFT0_lt
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbias_le), neg_sub]
  have hsub_u : T - (T - u) = u := tsub_tsub_cancel_of_le huT
  have hi_tot : IntegrableOn (deriv (bhPGF ν μ T)) (Ioo 0 1) := integrableOn_deriv_bhPGF_Ioo ν μ T
  have hi_prod : IntegrableOn (fun s ↦ (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s)
      (Ioo 0 1) := by
    refine integrableOn_mul_deriv_bhPGF_Ioo ν μ T (C := 1)
      (((measurable_uncurry_bhPGF ν μ).comp (measurable_const.prodMk measurable_id)).pow_const
        (ℓ - 1)) fun s hs ↦ ?_
    have hmem := bhPGF_mem_Icc ν μ u (Ioo_subset_Icc_self hs)
    rw [abs_of_nonneg (pow_nonneg hmem.1 _)]
    exact pow_le_one₀ hmem.1 hmem.2
  have hdiff_int : 1 - bhRateBias ν μ (T - u) T ℓ =
      (1 - bhPGF ν μ T 0)⁻¹ *
        ∫ s in Ioo (0 : ℝ) 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s := by
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := hden_pos.ne'
    have h1_factor : 1 - (1 - bhPGF ν μ T 0)⁻¹ *
          ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s =
        (1 - bhPGF ν μ T 0)⁻¹ * ((1 - bhPGF ν μ T 0) -
          ∫ s in Ioo (0 : ℝ) 1, (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s) := by
      field_simp [hne]
    rw [bhRateBias_def, hsub_u, h1_factor, ← integral_deriv_bhPGF_Ioo ν μ T,
      ← integral_sub hi_tot hi_prod]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hpart : Ioo (0 : ℝ) 1 = Ioo 0 s₀ ∪ Ico s₀ 1 :=
    (Ioo_union_Ico_eq_Ioo hs₀0 hs₀1.le).symm
  have hi_sub : IntegrableOn
      (fun s ↦ (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) (Ioo 0 1) := by
    have hcon : (fun s ↦ (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) =
        fun s ↦ deriv (bhPGF ν μ T) s - (bhPGF ν μ u s) ^ (ℓ - 1) * deriv (bhPGF ν μ T) s :=
      funext fun s ↦ by ring
    rw [hcon]; exact hi_tot.sub hi_prod
  have hdisj : Disjoint (Ioo (0 : ℝ) s₀) (Ico s₀ 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hsplit : ∫ s in Ioo (0 : ℝ) 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s =
      (∫ s in Ioo (0 : ℝ) s₀, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) +
        (∫ s in Ico s₀ 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) := by
    rw [hpart]
    exact setIntegral_union hdisj measurableSet_Ico
      (hi_sub.mono_set (hpart ▸ subset_union_left))
      (hi_sub.mono_set (hpart ▸ subset_union_right))
  have hleft_le : (∫ s in Ioo (0 : ℝ) s₀,
      (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
      bhPGF ν μ T s₀ - bhPGF ν μ T 0 := by
    have hmono_l : (∫ s in Ioo (0 : ℝ) s₀,
        (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ioo (0 : ℝ) s₀, deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_on (hi_sub.mono_set (hpart ▸ subset_union_left))
        (hi_tot.mono_set (hpart ▸ subset_union_left)) measurableSet_Ioo fun s hs ↦ ?_
      have hmem := bhPGF_mem_Icc ν μ u ⟨hs.1.le, (hs.2.trans hs₀1).le⟩
      exact mul_le_of_le_one_left (deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2.trans hs₀1⟩)
        (sub_le_self 1 (pow_nonneg hmem.1 _))
    refine hmono_l.trans_eq ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs₀0.le]
    have hdiff_s₀ : ∀ x ∈ uIcc (0 : ℝ) s₀,
        HasDerivAt (bhPGF ν μ T) (deriv (bhPGF ν μ T) x) x := fun x hx ↦ by
      rw [uIcc_of_le hs₀0.le] at hx
      have hx_nhds : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2.trans_lt hs₀1⟩
      exact ((analyticOnNhd_bhPGF ν μ T x hx_nhds).differentiableAt).hasDerivAt
    have hi_ioc : IntegrableOn (deriv (bhPGF ν μ T)) (Ioc 0 s₀) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hi_tot.mono_set (hpart ▸ subset_union_left)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_s₀
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs₀0.le).mpr hi_ioc)
  have hright_le : (∫ s in Ico s₀ 1,
      (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
      (ε / 2) * (1 - bhPGF ν μ T 0) := by
    have hmono_r : (∫ s in Ico s₀ 1,
        (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ico s₀ 1, (ε / 2) * deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_on (hi_sub.mono_set (hpart ▸ subset_union_right))
        ((hi_tot.mono_set (hpart ▸ subset_union_right)).const_mul (ε / 2))
        measurableSet_Ico fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right (htail_le s hs)
        (deriv_bhPGF_nonneg ν μ T ⟨hs₀0.le.trans hs.1, hs.2⟩)
    have hsub_tot : (∫ s in Ico s₀ 1, deriv (bhPGF ν μ T) s) ≤
        ∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ T) s := by
      refine setIntegral_mono_set hi_tot ?_ (Eventually.of_forall (hpart ▸ subset_union_right))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact deriv_bhPGF_nonneg ν μ T ⟨hs.1.le, hs.2⟩
    rw [integral_const_mul] at hmono_r
    refine hmono_r.trans ((mul_le_mul_of_nonneg_left hsub_tot (half_pos hε).le).trans_eq ?_)
    rw [integral_deriv_bhPGF_Ioo]
  have hterm1 : (1 - bhPGF ν μ T 0)⁻¹ * (bhPGF ν μ T s₀ - bhPGF ν μ T 0) < ε / 2 := by
    have hdiff_nn : 0 ≤ bhPGF ν μ T s₀ - bhPGF ν μ T 0 :=
      sub_nonneg.mpr (monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ ⟨hs₀0.le, hs₀1.le⟩ hs₀0.le)
    have hT1_d := hT₁ T hT1_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hdiff_nn hden_pos.le), div_eq_inv_mul]
      at hT1_d
    exact hT1_d
  have hterm2 : (1 - bhPGF ν μ T 0)⁻¹ * ((ε / 2) * (1 - bhPGF ν μ T 0)) = ε / 2 := by
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := hden_pos.ne'
    field_simp [hne]
  rw [hdiff_int, hsplit]
  calc (1 - bhPGF ν μ T 0)⁻¹ *
        ((∫ s in Ioo (0 : ℝ) s₀, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s) +
          (∫ s in Ico s₀ 1, (1 - (bhPGF ν μ u s) ^ (ℓ - 1)) * deriv (bhPGF ν μ T) s))
      ≤ (1 - bhPGF ν μ T 0)⁻¹ *
          ((bhPGF ν μ T s₀ - bhPGF ν μ T 0) + (ε / 2) * (1 - bhPGF ν μ T 0)) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft_le hright_le) (inv_nonneg.mpr hden_pos.le)
    _ = (1 - bhPGF ν μ T 0)⁻¹ * (bhPGF ν μ T s₀ - bhPGF ν μ T 0) +
          (1 - bhPGF ν μ T 0)⁻¹ * ((ε / 2) * (1 - bhPGF ν μ T 0)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hterm1 hterm2.le
    _ = ε := add_halves ε

/-- Supercritical asymptotic stabilization of the ancestral reproductive rate bias for general
Bellman–Harris lifetime distributions (`II.tex:187`): for any supercritical finite-mean offspring
law `ν`, any probability measure `μ` on `ℝ≥0` satisfying nonexplosion
`offspringMean ν * μ.real {0} < 1`, fixed lag `u : ℝ≥0`, and family size `ℓ : ℕ`,
`bhRateBias ν μ (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_atTop_of_isSupercriticalOffspring (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsSupercriticalOffspring ν] [IsProbabilityMeasure μ]
    (h0 : offspringMean ν * μ.real {0} < 1) (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν μ (T - u) T ℓ) atTop (𝓝 1) := by
  let q := gwExtinctionProb ν
  have hq_mem := gwExtinctionProb_mem_Icc ν
  have hq1 : q < 1 := gwExtinctionProb_lt_one_of_isSupercriticalOffspring ν
  have hsurv : ∀ᶠ T : ℝ≥0 in atTop, bhPGF ν μ T 0 < 1 := Eventually.of_forall fun T ↦ by
    calc bhPGF ν μ T 0
        ≤ bhPGF ν μ T q := monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ hq_mem hq_mem.1
      _ = q := bhPGF_gwExtinctionProb_eq ν μ h0 T
      _ < 1 := hq1
  refine tendsto_bhRateBias_atTop_of_tendsto_survival_ratio ν μ hsurv (fun s hs ↦ ?_) u ℓ
  have hlim_s := tendsto_bhPGF_atTop_of_isSupercriticalOffspring ν μ h0 hs
  have hlim_0 := tendsto_bhPGF_zero_atTop ν μ h0
  have hnum : Tendsto (fun T : ℝ≥0 ↦ bhPGF ν μ T s - bhPGF ν μ T 0) atTop (𝓝 0) := by
    simpa [sub_self] using hlim_s.sub hlim_0
  have hden : Tendsto (fun T : ℝ≥0 ↦ 1 - bhPGF ν μ T 0) atTop (𝓝 (1 - q)) :=
    tendsto_const_nhds.sub hlim_0
  simpa [Pi.div_def] using hnum.div hden (sub_ne_zero.mpr hq1.ne')

/-- Markov specialization (`μ = nnrealExpMeasure r`) of
`Papers.arxiv_2309_05998.tendsto_bhPGF_atTop_of_isSupercriticalOffspring`. -/
theorem tendsto_bhPGF_nnrealExpMeasure_atTop (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun T : ℝ≥0 ↦ bhPGF ν (nnrealExpMeasure r) T s) atTop
      (𝓝 (gwExtinctionProb ν)) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  exact tendsto_bhPGF_atTop_of_isSupercriticalOffspring ν (nnrealExpMeasure r) h0 hs

/-- Markov specialization (`μ = nnrealExpMeasure r`) of
`Papers.arxiv_2309_05998.tendsto_bhRateBias_atTop_of_isSupercriticalOffspring` (`II.tex:187`). -/
theorem tendsto_bhRateBias_nnrealExpMeasure_atTop (ν : Measure ℕ) [IsSupercriticalOffspring ν]
    {r : ℝ} (hr : 0 < r) (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ) atTop (𝓝 1) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  have h0 : offspringMean ν * (nnrealExpMeasure r).real {0} < 1 := by simp [Measure.real]
  exact tendsto_bhRateBias_atTop_of_isSupercriticalOffspring ν (nnrealExpMeasure r) h0 u ℓ

/-- Supercritical binary Markov specialization of
`Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop`: for
`ν = binaryOffspringMeasure p₀ p₁ p₂` with `0 ≤ p₀`, `0 ≤ p₁`, `p₀ < p₂`, `p₀ + p₁ + p₂ = 1`, and
`0 < r`, `bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_binaryOffspringMeasure_nnrealExpMeasure_atTop {p₀ p₁ p₂ r : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hlt : p₀ < p₂) (hsum : p₀ + p₁ + p₂ = 1) (hr : 0 < r)
    (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦
      bhRateBias (binaryOffspringMeasure p₀ p₁ p₂) (nnrealExpMeasure r) (T - u) T ℓ)
      atTop (𝓝 1) := by
  have : IsSupercriticalOffspring (binaryOffspringMeasure p₀ p₁ p₂) :=
    isSupercriticalOffspring_binaryOffspringMeasure hp₀ hp₁ (hp₀.trans_lt hlt).le hsum
      (by linarith)
  exact tendsto_bhRateBias_nnrealExpMeasure_atTop _ hr u ℓ

private lemma tendsto_one_sub_bhPGF_div_nhdsLT_one (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (k : ℝ≥0) :
    Tendsto (fun x : ℝ ↦ (1 - bhPGF ν μ k x) / (1 - x)) (𝓝[<] 1) (𝓝 (bhMean ν μ k)) := by
  have hderiv := tendsto_deriv_bhPGF_nhdsLT_one ν μ h0 k
  rw [Metric.tendsto_nhdsWithin_nhds] at hderiv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hderiv ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {x} hx hdist ↦ ?_⟩
  have hx1 : x < 1 := hx
  have hx0 : 0 < x := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1), neg_sub] at hdist
    linarith [min_le_right δ 1]
  have hcont : ContinuousOn (bhPGF ν μ k) (Icc x 1) :=
    (continuousOn_bhPGF_Icc ν μ k).mono (Icc_subset_Icc (by linarith) le_rfl)
  have hdiff : ∀ c ∈ Ioo x 1, HasDerivAt (bhPGF ν μ k) (deriv (bhPGF ν μ k) c) c := fun c hc ↦
    ((analyticOnNhd_bhPGF ν μ k c ⟨by linarith [hc.1], hc.2⟩).differentiableAt).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (bhPGF ν μ k) _ hx1 hcont hdiff
  rw [bhPGF_one_arg ν μ k] at hslope
  rw [← hslope]
  have hc_dist : dist c 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2), neg_sub]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1), neg_sub] at hdist
    linarith [hc.1, min_le_left δ 1]
  exact hball hc.2 hc_dist

/-- Non-degenerate critical rate-bias stabilization for exponential lifetimes
(`μ = nnrealExpMeasure r`, `r > 0`, `II.tex:187`): for any critical finite-mean offspring law `ν`
(`offspringMean ν = 1`) with `ν.real {1} < 1`, fixed lag `u : ℝ≥0`, and family size `ℓ : ℕ`,
`bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞` (requiring no second-moment
hypothesis). -/
theorem tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring (ν : Measure ℕ)
    [hν : IsCriticalOffspring ν] (h1 : ν.real {1} < 1) {r : ℝ} (hr : 0 < r) (u : ℝ≥0)
    (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ) atTop (𝓝 1) := by
  have hprob := isProbabilityMeasure_nnrealExpMeasure hr
  let μ := nnrealExpMeasure r
  have h0 : offspringMean ν * μ.real {0} < 1 := by simp [μ, Measure.real]
  have hsurv : ∀ᶠ T : ℝ≥0 in atTop, bhPGF ν μ T 0 < 1 :=
    Eventually.of_forall fun T ↦ bhPGF_nnrealExpMeasure_zero_lt_one ν hr T
  refine tendsto_bhRateBias_atTop_of_tendsto_survival_ratio ν μ hsurv (fun s hs ↦ ?_) u ℓ
  have hlim_0 := tendsto_bhPGF_zero_atTop ν μ h0
  rw [gwExtinctionProb_eq_one_of_isCriticalOffspring ν h1] at hlim_0
  obtain ⟨k, hk⟩ := (tendsto_order.mp hlim_0).1 s hs.2 |> eventually_atTop.mp
  let T_k := max k 0
  have hsk : s ≤ bhPGF ν μ T_k 0 := (hk T_k (le_max_left _ _)).le
  have hmean_k : bhMean ν μ T_k = 1 := by
    rw [bhMean_nnrealExpMeasure ν hr T_k, hν.offspringMean_eq_one, sub_self, zero_mul, zero_mul,
      Real.exp_zero]
  have hlim_slope := tendsto_one_sub_bhPGF_div_nhdsLT_one ν μ h0 T_k
  rw [hmean_k] at hlim_slope
  have hlim_lt : Tendsto (fun T : ℝ≥0 ↦ bhPGF ν μ T 0) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_0
      (Eventually.of_forall fun T ↦ bhPGF_nnrealExpMeasure_zero_lt_one ν hr T)
  have hlim_upper : Tendsto (fun T : ℝ≥0 ↦
      1 - (1 - bhPGF ν μ T_k (bhPGF ν μ T 0)) / (1 - bhPGF ν μ T 0)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_slope.comp hlim_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper (fun T ↦ ?_)
    (fun T ↦ ?_)
  · have hden : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr (bhPGF_nnrealExpMeasure_zero_lt_one ν hr T)
    have hnum : 0 ≤ bhPGF ν μ T s - bhPGF ν μ T 0 := sub_nonneg.mpr
      (monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.le⟩ hs.1)
    exact div_nonneg hnum hden.le
  · have hden : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr (bhPGF_nnrealExpMeasure_zero_lt_one ν hr T)
    have hk_mem := bhPGF_mem_Icc ν μ T_k ⟨le_rfl, zero_le_one⟩
    have hupper : bhPGF ν μ T s ≤ bhPGF ν μ T_k (bhPGF ν μ T 0) := by
      calc bhPGF ν μ T s
          ≤ bhPGF ν μ T (bhPGF ν μ T_k 0) :=
            monotoneOn_bhPGF_Icc ν μ T ⟨hs.1, hs.2.le⟩ hk_mem hsk
        _ = bhPGF ν μ (T + T_k) 0 := (bhPGF_nnrealExpMeasure_add ν hr T T_k (by norm_num)).symm
        _ = bhPGF ν μ (T_k + T) 0 := by rw [add_comm]
        _ = bhPGF ν μ T_k (bhPGF ν μ T 0) := bhPGF_nnrealExpMeasure_add ν hr T_k T (by norm_num)
    have h1' : (bhPGF ν μ T s - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0) ≤
        (bhPGF ν μ T_k (bhPGF ν μ T 0) - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hupper _) hden.le
    refine h1'.trans_eq ?_
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := hden.ne'
    field_simp [hne]
    ring

private lemma bhPGF_dirac_one_eq_floor (ν : Measure ℕ) [HasFiniteOffspringMean ν] (T : ℝ≥0)
    {s : ℝ} (hs : |s| ≤ 1) :
    bhPGF ν (Measure.dirac 1) T s = (TauCeti.Probability.pgf id ν)^[⌊(T : ℝ)⌋₊] s := by
  let n : ℕ := ⌊(T : ℝ)⌋₊
  have hn_le : (n : ℝ≥0) ≤ T := by exact_mod_cast Nat.floor_le T.coe_nonneg
  have hT_lt : T < (n : ℝ≥0) + 1 := by exact_mod_cast Nat.lt_floor_add_one (T : ℝ)
  have hae : ∀ᵐ ω ∂bhTreeMeasure ν (Measure.dirac 1), ∀ u : List ℕ, (ω u).2 = 1 :=
    ae_all_iff.mpr fun u ↦ by
      rw [ae_iff, show {ω : List ℕ → ℕ × ℝ≥0 | ¬ (ω u).2 = 1} =
          (fun ω ↦ ω u) ⁻¹' (Prod.snd ⁻¹' ({1}ᶜ)) from rfl,
        ← Measure.map_apply (measurable_pi_apply u)
          (measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl),
        bhTreeMeasure_map_eval ν (Measure.dirac 1) u,
        ← Measure.map_apply measurable_snd (measurableSet_singleton (1 : ℝ≥0)).compl,
        Measure.map_snd_prod]
      simp [Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]
  have hbirth : ∀ {ω : List ℕ → ℕ × ℝ≥0}, (∀ u, (ω u).2 = 1) → ∀ u : List ℕ,
      bhBirthTime ω u = (u.length : ℝ≥0) := by
    intro ω h1 u
    induction u generalizing ω with
    | nil => simp
    | cons i v ih =>
      rw [bhBirthTime_cons, h1 [], List.length_cons, Nat.cast_succ,
        ih (fun w ↦ by rw [bhShift_apply]; exact h1 (i :: w)), add_comm]
  have hae_pop : ∀ᵐ ω ∂bhTreeMeasure ν (Measure.dirac 1),
      bhPopSize ω T = bhPopSize ω (n : ℝ≥0) := by
    filter_upwards [hae] with ω h1
    have hset : bhAliveAtSet ω T = bhAliveAtSet ω (n : ℝ≥0) := by
      ext u
      simp only [mem_bhAliveAtSet_iff, bhDeathTime_def, hbirth h1 u, h1 u]
      constructor <;> rintro ⟨ha, hb, hd⟩ <;> refine ⟨ha, ?_, ?_⟩
      · have hlt : (u.length : ℝ) < (n : ℝ) + 1 :=
          lt_of_le_of_lt (by exact_mod_cast hb) (Nat.lt_floor_add_one (T : ℝ))
        have hlt_n : u.length < n + 1 := by exact_mod_cast hlt
        exact_mod_cast Nat.lt_succ_iff.mp hlt_n
      · have hlt : (n : ℝ) < (u.length : ℝ) + 1 :=
          lt_of_le_of_lt (Nat.floor_le T.coe_nonneg) (by exact_mod_cast hd)
        exact_mod_cast hlt
      · exact le_trans (by exact_mod_cast hb) hn_le
      · have hlt_n : n < u.length + 1 := by exact_mod_cast hd
        exact hT_lt.trans_le (by exact_mod_cast hlt_n)
    simp [bhPopSize_def, bhPopCount_def, hset]
  have hpgf_eq : bhPGF ν (Measure.dirac 1) T s = bhPGF ν (Measure.dirac 1) (n : ℝ≥0) s := by
    simp only [bhPGF_def]
    rw [TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_pop] with ω hω
    rw [hω]
  rw [hpgf_eq, bhPGF_dirac_one_natCast ν n hs]

private lemma iterate_pgf_zero_lt_one_of_isCriticalOffspring (ν : Measure ℕ)
    [hν : IsCriticalOffspring ν] (n : ℕ) :
    (TauCeti.Probability.pgf id ν)^[n] 0 < 1 := by
  have h1_sum := TauCeti.Probability.hasSum_pgf ν (by norm_num : |(1 : ℝ)| ≤ 1)
  simp only [one_pow, mul_one, TauCeti.Probability.pgf_one, probReal_univ] at h1_sum
  have h0_lt : ν.real {0} < 1 := by
    by_contra hge
    push Not at hge
    have h1 : ν.real {0} = 1 := le_antisymm measureReal_le_one hge
    have hmean0 : offspringMean ν = 0 := by
      rw [offspringMean_def, integral_countable hν.toHasFiniteOffspringMean.integrable_natCast,
        tsum_eq_single 0]
      · simp
      · intro k hk
        have hk0 : ν.real {k} = 0 := by
          have hle : ν.real {0} + ν.real {k} ≤ 1 := by
            have hd : Disjoint ({0} : Set ℕ) {k} := by simp [hk.symm]
            rw [← measureReal_union hd (measurableSet_singleton k)]
            exact measureReal_le_one
          linarith [measureReal_nonneg (μ := ν) (s := {k})]
        simp [hk0]
    linarith [hν.offspringMean_eq_one]
  have hk_pos : ∃ k : ℕ, 1 ≤ k ∧ 0 < ν.real {k} := by
    by_contra hall
    push Not at hall
    have hzero : ∀ k : ℕ, 1 ≤ k → ν.real {k} = 0 := fun k hk ↦
      le_antisymm (hall k hk) measureReal_nonneg
    have hsum1 : ν.real {0} = 1 := by
      have htot := h1_sum.tsum_eq
      rw [tsum_eq_single 0 (fun k hk ↦ hzero k (Nat.one_le_iff_ne_zero.mpr hk))] at htot
      exact htot
    linarith
  obtain ⟨k, hk1, hk_pos⟩ := hk_pos
  have hstrict : ∀ {x : ℝ}, 0 ≤ x → x < 1 → TauCeti.Probability.pgf id ν x < 1 := by
    intro x hx0 hx1
    have hx_sum := TauCeti.Probability.hasSum_pgf ν (abs_le.mpr ⟨by linarith, hx1.le⟩)
    have hsub_sum := h1_sum.sub hx_sum
    have hterm_nn : ∀ m : ℕ, 0 ≤ ν.real {m} - ν.real {m} * x ^ m := fun m ↦
      sub_nonneg.mpr (mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ hx0 hx1.le))
    have hle := hsub_sum.summable.le_tsum k (fun m _ ↦ hterm_nn m)
    rw [hsub_sum.tsum_eq] at hle
    have hpos_k : 0 < ν.real {k} - ν.real {k} * x ^ k := by
      rw [show ν.real {k} - ν.real {k} * x ^ k = ν.real {k} * (1 - x ^ k) by ring]
      exact mul_pos hk_pos (sub_pos.mpr (pow_lt_one₀ hx0 hx1 (by omega)))
    linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hnn : 0 ≤ (TauCeti.Probability.pgf id ν)^[n] 0 := by
      clear ih
      induction n with
      | zero => exact le_rfl
      | succ m hm =>
        rw [Function.iterate_succ_apply', TauCeti.Probability.pgf_def]
        exact integral_nonneg fun k ↦ pow_nonneg hm k
    exact hstrict hnn ih

/-- Non-degenerate critical rate-bias stabilization for discrete-time Galton–Watson processes
(`μ = Measure.dirac 1`, `II.tex:187`): for any critical finite-mean offspring law `ν`
(`offspringMean ν = 1`) with `ν.real {1} < 1`, fixed lag `u : ℝ≥0`, and family size `ℓ : ℕ`,
`bhRateBias ν (Measure.dirac 1) (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_dirac_one_atTop_of_isCriticalOffspring (ν : Measure ℕ)
    [hν : IsCriticalOffspring ν] (h1 : ν.real {1} < 1) (u : ℝ≥0) (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦ bhRateBias ν (Measure.dirac 1) (T - u) T ℓ) atTop (𝓝 1) := by
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hμ0 : μ.real {0} = 0 := by
    simp [μ, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have h0 : offspringMean ν * μ.real {0} < 1 := by simp [hμ0]
  have hlt1 : ∀ T : ℝ≥0, bhPGF ν μ T 0 < 1 := fun T ↦ by
    rw [bhPGF_dirac_one_eq_floor ν T (by norm_num)]
    exact iterate_pgf_zero_lt_one_of_isCriticalOffspring ν ⌊(T : ℝ)⌋₊
  refine tendsto_bhRateBias_atTop_of_tendsto_survival_ratio ν μ
    (Eventually.of_forall hlt1) (fun s hs ↦ ?_) u ℓ
  have hlim_0 : Tendsto (fun n : ℕ ↦ (TauCeti.Probability.pgf id ν)^[n] 0) atTop (𝓝 1) := by
    rw [← gwExtinctionProb_eq_one_of_isCriticalOffspring ν h1]
    exact tendsto_iterate_pgf_zero ν
  obtain ⟨k, hk⟩ := (tendsto_order.mp hlim_0).1 s hs.2 |> eventually_atTop.mp
  have hsk : s ≤ (TauCeti.Probability.pgf id ν)^[k] 0 := (hk k le_rfl).le
  have hmean_k : bhMean ν μ (k : ℝ≥0) = 1 := by
    rw [bhMean_dirac_one_natCast ν k, hν.offspringMean_eq_one, one_pow]
  have hlim_slope := tendsto_one_sub_bhPGF_div_nhdsLT_one ν μ h0 (k : ℝ≥0)
  rw [hmean_k] at hlim_slope
  have hlim_bh0 : Tendsto (fun T : ℝ≥0 ↦ bhPGF ν μ T 0) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hlt1)
    have hfloor : Tendsto (fun T : ℝ≥0 ↦ ⌊(T : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    exact (hlim_0.comp hfloor).congr fun T ↦ (bhPGF_dirac_one_eq_floor ν T (by norm_num)).symm
  have hlim_upper : Tendsto (fun T : ℝ≥0 ↦
      1 - (1 - bhPGF ν μ (k : ℝ≥0) (bhPGF ν μ T 0)) / (1 - bhPGF ν μ T 0)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hlim_slope.comp hlim_bh0)
  have hmono_iter : ∀ n : ℕ, MonotoneOn (fun x : ℝ ↦ (TauCeti.Probability.pgf id ν)^[n] x)
      (Icc (0 : ℝ) 1) := fun n ↦ by
    have h1' := monotoneOn_bhPGF_Icc ν μ (n : ℝ≥0)
    refine h1'.congr fun x hx ↦ ?_
    exact bhPGF_dirac_one_natCast ν n (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_upper (fun T ↦ ?_)
    (fun T ↦ ?_)
  · have hden : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr (hlt1 T)
    have hnum : 0 ≤ bhPGF ν μ T s - bhPGF ν μ T 0 := sub_nonneg.mpr
      (monotoneOn_bhPGF_Icc ν μ T ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.le⟩ hs.1)
    exact div_nonneg hnum hden.le
  · have hden : 0 < 1 - bhPGF ν μ T 0 := sub_pos.mpr (hlt1 T)
    have hT0_mem : bhPGF ν μ T 0 ∈ Icc (0 : ℝ) 1 :=
      bhPGF_mem_Icc ν μ T ⟨le_rfl, zero_le_one⟩
    have hk_mem : (TauCeti.Probability.pgf id ν)^[k] 0 ∈ Icc (0 : ℝ) 1 := by
      have h := bhPGF_mem_Icc ν μ (k : ℝ≥0) ⟨le_rfl, zero_le_one⟩
      rwa [bhPGF_dirac_one_natCast ν k (by norm_num)] at h
    have hupper : bhPGF ν μ T s ≤ bhPGF ν μ (k : ℝ≥0) (bhPGF ν μ T 0) := by
      have hL := bhPGF_dirac_one_eq_floor ν T (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
      have hR0 := bhPGF_dirac_one_eq_floor ν T (s := 0) (by norm_num)
      have hRk := bhPGF_dirac_one_natCast ν k (abs_le.mpr ⟨by linarith [hT0_mem.1], hT0_mem.2⟩)
      rw [hL, hRk, hR0]
      calc (TauCeti.Probability.pgf id ν)^[⌊(T : ℝ)⌋₊] s
          ≤ (TauCeti.Probability.pgf id ν)^[⌊(T : ℝ)⌋₊] ((TauCeti.Probability.pgf id ν)^[k] 0) :=
            hmono_iter ⌊(T : ℝ)⌋₊ ⟨hs.1, hs.2.le⟩ hk_mem hsk
        _ = (TauCeti.Probability.pgf id ν)^[⌊(T : ℝ)⌋₊ + k] 0 :=
            (Function.iterate_add_apply _ _ _ _).symm
        _ = (TauCeti.Probability.pgf id ν)^[k + ⌊(T : ℝ)⌋₊] 0 := by rw [add_comm]
        _ = (TauCeti.Probability.pgf id ν)^[k] ((TauCeti.Probability.pgf id ν)^[⌊(T : ℝ)⌋₊] 0) :=
            Function.iterate_add_apply _ _ _ _
    have h1' : (bhPGF ν μ T s - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0) ≤
        (bhPGF ν μ (k : ℝ≥0) (bhPGF ν μ T 0) - bhPGF ν μ T 0) / (1 - bhPGF ν μ T 0) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hupper _) hden.le
    refine h1'.trans_eq ?_
    have hne : 1 - bhPGF ν μ T 0 ≠ 0 := hden.ne'
    field_simp [hne]
    ring

/-- Critical binary Markov non-vacuity witness for
`Papers.arxiv_2309_05998.tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring`:
for `ν = binaryOffspringMeasure (1 / 2) 0 (1 / 2)` (`offspringMean ν = 1`, `ν.real {1} = 0 < 1`)
and `r > 0`, `bhRateBias ν (nnrealExpMeasure r) (T - u) T ℓ → 1` as `T → ∞`. -/
theorem tendsto_bhRateBias_binary_critical_nnrealExpMeasure_atTop {r : ℝ} (hr : 0 < r) (u : ℝ≥0)
    (ℓ : ℕ) :
    Tendsto (fun T : ℝ≥0 ↦
      bhRateBias (binaryOffspringMeasure (1 / 2) 0 (1 / 2)) (nnrealExpMeasure r) (T - u) T ℓ)
      atTop (𝓝 1) := by
  let ν := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
  have hcrit : IsCriticalOffspring ν :=
    isCriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : ν.real {1} < 1 := by
    rw [Measure.real, binaryOffspringMeasure_apply]
    norm_num
  exact tendsto_bhRateBias_nnrealExpMeasure_atTop_of_isCriticalOffspring ν h1 hr u ℓ

end GeneralAndCriticalStabilization

/-! ### 2. Genuine-carrier counterexamples for compiled TeX errata -/

section ErrataCounterexamples

/-- Genuine Bellman–Harris counterexample to the denominator `1 - F_t(0)` written in
`II.tex:183` (which should be `1 - F_T(0)`):
for `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, `t = 0`, and `T = 1`,
`1 - bhPGF ν μ 0 0 = 1 ≠ 3 / 4 = 1 - bhPGF ν μ 1 0`, so dividing `F_T'(s)` by `1 - F_t(0)`
gives total integral `3 / 4 ≠ 1`. -/
theorem rateBias_density_denom_ne_counterexample :
    let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let μ : Measure ℝ≥0 := Measure.dirac 1
    IsSupercriticalOffspring ν ∧ IsProbabilityMeasure μ ∧
      bhPGF ν μ 1 0 < 1 ∧
      1 - bhPGF ν μ 0 0 = 1 ∧ 1 - bhPGF ν μ 1 0 = 3 / 4 ∧
      1 - bhPGF ν μ 0 0 ≠ 1 - bhPGF ν μ 1 0 ∧
      (∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ 1) s / (1 - bhPGF ν μ 0 0)) = 3 / 4 := by
  dsimp only
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  have hν_sup : IsSupercriticalOffspring ν :=
    isSupercriticalOffspring_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
  have hμ0 : μ {0} = 0 := by
    simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ≥0))]
  have h00 : bhPGF ν μ 0 0 = 0 :=
    bhPGF_zero_of_null_zero ν μ hμ0 (by norm_num)
  have h10 : bhPGF ν μ 1 0 = 1 / 4 := by
    rw [← Nat.cast_one, bhPGF_dirac_one_natCast ν 1 (by norm_num), Function.iterate_one,
      pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hden0 : 1 - bhPGF ν μ 0 0 = 1 := by rw [h00]; norm_num
  have hden1 : 1 - bhPGF ν μ 1 0 = 3 / 4 := by rw [h10]; norm_num
  have hne : 1 - bhPGF ν μ 0 0 ≠ 1 - bhPGF ν μ 1 0 := by rw [hden0, hden1]; norm_num
  have hint : (∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ 1) s / (1 - bhPGF ν μ 0 0)) = 3 / 4 := by
    simp_rw [hden0, div_one]
    rw [integral_deriv_bhPGF_Ioo, h10]
    norm_num
  exact ⟨hν_sup, inferInstance, by rw [h10]; norm_num, hden0, hden1, hne, hint⟩

/-- Genuine Bellman–Harris counterexample to the non-strict renewal boundary `τ_{j+1} ≥ T` in
`II.tex:257, 292, 304, 328, 348` and the reversed inequality
`τ_1 ≤ T` in `II.tex:312`:
at `ν = binaryOffspringMeasure (1 / 4) 0 (3 / 4)`, `μ = Measure.dirac 1`, and `T = 1`, the i.i.d.
renewal sequence satisfies `τ_1 = 1` almost surely, so `{ξ | τ_1(ξ) ≤ 1}` and `{ξ | 1 ≤ τ_1(ξ)}`
both have product probability `1`, the `j = 0` renewal slice
`bhRenewalSlice 1 0 = {ξ | 1 < τ_1(ξ)}` has mass `0` matching
`bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0`,
and the `j = 1` renewal slice `bhRenewalSlice 1 1 = {ξ | τ_1(ξ) ≤ 1 < τ_2(ξ)}` has mass `1`. -/
theorem dirac_one_renewal_boundary_counterexample :
    let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
    let μ : Measure ℝ≥0 := Measure.dirac 1
    let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
    Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} = 1 ∧
      Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} = 1 ∧
      Pμ (bhRenewalSlice 1 0) = 0 ∧
      Pμ (bhRenewalSlice 1 1) = 1 ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0 ∧
      bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =
        ENNReal.ofReal (3 / 4) := by
  dsimp only
  let ν : Measure ℕ := binaryOffspringMeasure (1 / 4) 0 (3 / 4)
  let μ : Measure ℝ≥0 := Measure.dirac 1
  let Pμ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μ
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hae_one : ∀ᵐ ξ ∂Pμ, ξ = fun _ : ℕ ↦ (1 : ℝ≥0) := by
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ by
      rw [ae_iff, show {ξ : ℕ → ℝ≥0 | ¬ ξ k = 1} = (fun ξ : ℕ → ℝ≥0 ↦ ξ k) ⁻¹' ({1}ᶜ) from rfl,
        ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (1 : ℝ≥0)).compl,
        Measure.infinitePi_map_eval]
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton (1 : ℝ≥0)).compl]] with ξ hξ
    exact funext hξ
  have hle1 : Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} = 1 := by
    have hm : MeasurableSet
        {ξ : ℕ → ℝ≥0 | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1} :=
      measurableSet_le
        (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) 1)
        measurable_const
    have hcompl :
        Pμ {ξ | TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ ≤ 1}ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp [TauCeti.Probability.arrival_def]
    rw [← prob_compl_eq_zero_iff hm]
    exact hcompl
  have hge1 : Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} = 1 := by
    have hm : MeasurableSet
        {ξ : ℕ → ℝ≥0 | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ} :=
      measurableSet_le measurable_const
        (TauCeti.Probability.measurable_arrival (fun n ↦ measurable_pi_apply n) 1)
    have hcompl :
        Pμ {ξ | 1 ≤ TauCeti.Probability.arrival (fun n (w : ℕ → ℝ≥0) ↦ w n) 1 ξ}ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp [TauCeti.Probability.arrival_def]
    rw [← prob_compl_eq_zero_iff hm]
    exact hcompl
  have hslice0 : Pμ (bhRenewalSlice 1 0) = 0 := by
    rw [infinitePi_bhRenewalSlice_zero]
    simp [μ, Measure.dirac_apply' _ measurableSet_Ioi]
  have hslice1 : Pμ (bhRenewalSlice 1 1) = 1 := by
    have hcompl : Pμ (bhRenewalSlice 1 1)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_one] with ξ hξ
      subst hξ
      simp only [Set.mem_compl_iff, mem_bhRenewalSlice_iff, TauCeti.Probability.arrival_def]
      norm_num
    rw [← prob_compl_eq_zero_iff (measurableSet_bhRenewalSlice 1 1)]
    exact hcompl
  have hlen0 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 0} = 0 := by
    have hae := ae_length_bhUnifPicked_dirac_one ν 1
    rw [ae_iff] at hae
    refine measure_mono_null ?_ hae
    rintro ω ⟨hpos, hlen⟩ himp
    have h1 := himp (by simpa using hpos)
    simp at h1
    omega
  have hlen1 : bhUnifMeasure ν μ {ω | 0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =
      ENNReal.ofReal (3 / 4) := by
    have hcongr : {ω : (List ℕ → ℕ × ℝ≥0) × (List ℕ → ℝ) |
        0 < bhPopSize ω.1 1 ∧ (bhUnifPicked 1 ω).length = 1} =ᵐ[bhUnifMeasure ν μ]
        {ω | 0 < bhPopSize ω.1 1} := by
      rw [ae_eq_set]
      have hae := ae_length_bhUnifPicked_dirac_one ν 1
      refine ⟨measure_mono_null (by rintro ω ⟨⟨hpos, _⟩, hn⟩ _; exact hn hpos) (ae_iff.mp hae),
        measure_mono_null
          (by rintro ω ⟨hpos, hn⟩ himp; exact hn ⟨hpos, by simpa using himp (by simpa using hpos)⟩)
          (ae_iff.mp hae)⟩
    rw [measure_congr hcongr, bhUnifMeasure_pos_eq]
    have h10 : bhPGF ν μ 1 0 = 1 / 4 := by
      rw [← Nat.cast_one, bhPGF_dirac_one_natCast ν 1 (by norm_num), Function.iterate_one,
        pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
      norm_num
    rw [h10]
    norm_num
  exact ⟨hle1, hge1, hslice0, hslice1, hlen0, hlen1⟩

end ErrataCounterexamples

end Papers.arxiv_2309_05998
