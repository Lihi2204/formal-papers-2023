module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2302_00760.NNWalkBasics

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Quantitative Binomial Coupling

Constructs the monotone-shift binomial coupling `binomialCouplingPMF` between two `Bin(n, q)`
random variables (`permuted-RW-20.tex`, lines 783–794) and establishes the quantitative bounds
`P(B'_n - B_n ≥ √n / (log n)^2) ≥ c' > 0` and `P(B'_n < B_n) ≤ C' / (log n)^2` for large `n`.

## Main declarations

* `Papers.arxiv_2302_00760.binPMF`, `Papers.arxiv_2302_00760.binPMF_apply`,
  `Papers.arxiv_2302_00760.binPMF_toMeasure`.
* `Papers.arxiv_2302_00760.binomialCouplingPMF`,
  `Papers.arxiv_2302_00760.binomialCouplingPMF_support_le`,
  `Papers.arxiv_2302_00760.binomialCouplingPMF_map_fst`,
  `Papers.arxiv_2302_00760.binomialCouplingPMF_map_snd`,
  `Papers.arxiv_2302_00760.binomialCouplingPMF_asymptotic`.
* `Papers.arxiv_2302_00760.binomial_coupling`.

## Source correspondence

* `permuted-RW-20.tex` Section 5.2 (lines 783–794).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology unitInterval
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_00760

section BinomialCoupling

/-- Binomial distribution `Bin(n, q)` as a `PMF ℕ`. -/
noncomputable def binPMF (n : ℕ) (q : unitInterval) : PMF ℕ :=
  PMF.ofFinset (fun k ↦ Bin(n, q) {k}) (Finset.Iic n) (by
    have hof := congrArg ENNReal.ofReal (show ∑ k ∈ Finset.Iic n, Bin(n, q).real {k} = 1 by
      simpa [binomial_real_singleton] using
        ((integral_binomial (n := n) (p := q) (f := fun _ ↦ (1 : ℝ))).symm.trans (by simp)))
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg, ENNReal.ofReal_one] at hof
    exact (Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm).trans
      hof)
    (fun _ hk ↦ by
      simp [binomial_singleton, Nat.choose_eq_zero_of_lt
        (Nat.lt_of_not_ge (Finset.mem_Iic.not.mp hk))])

theorem binPMF_apply (n : ℕ) (q : unitInterval) (k : ℕ) :
    binPMF n q k = Bin(n, q) {k} := by rw [binPMF, PMF.ofFinset_apply]

theorem binPMF_toMeasure (n : ℕ) (q : unitInterval) : (binPMF n q).toMeasure = Bin(n, q) :=
  Measure.ext_of_singleton fun k ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), binPMF_apply]

private lemma binomial_real_singleton_le_succ {n : ℕ} {q : unitInterval} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hkq : (k : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 1)) :
    Bin(n, q).real {k - 1} ≤ Bin(n, q).real {k} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hch : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n m)
    push_cast [Nat.cast_sub (by omega : m ≤ n)] at h; exact h
  have hdiff : Bin(n, q).real {m + 1} * ((m : ℝ) + 1) - Bin(n, q).real {m} * ((m : ℝ) + 1) =
      (n.choose m : ℝ) * (q : ℝ) ^ m * (1 - (q : ℝ)) ^ (n - (m + 1)) *
        ((q : ℝ) * ((n : ℝ) + 1) - ((m : ℝ) + 1)) := by
    rw [binomial_real_singleton, binomial_real_singleton,
      show n - m = (n - (m + 1)) + 1 by omega, pow_succ (1 - (q : ℝ)), pow_succ (q : ℝ)]
    linear_combination (q : ℝ) ^ (m + 1) * (1 - (q : ℝ)) ^ (n - (m + 1)) * hch
  have hq0 := unitInterval.nonneg q; have h1q0 : 0 ≤ 1 - (q : ℝ) :=
    sub_nonneg.mpr (unitInterval.le_one q)
  have hnn : 0 ≤ Bin(n, q).real {m + 1} * ((m : ℝ) + 1) - Bin(n, q).real {m} * ((m : ℝ) + 1) :=
    hdiff ▸ mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hkq))
  exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp (sub_nonneg.mp hnn)

private lemma binomial_real_singleton_le_add {n : ℕ} {q : unitInterval} {i m : ℕ}
    (him : i + m ≤ n) (hiq : ((i + m : ℕ) : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 1)) :
    Bin(n, q).real {i} ≤ Bin(n, q).real {i + m} := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine (ih (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hiq)).trans ?_
    simpa [Nat.add_sub_assoc (by omega : 1 ≤ m + 1), Nat.add_assoc] using
      binomial_real_singleton_le_succ (q := q) (by omega) him hiq

private noncomputable def binI (n : ℕ) (q : unitInterval) : Finset ℕ :=
  (Finset.Iic n).filter fun i ↦ (q : ℝ) * n - Real.sqrt n ≤ i ∧ (i : ℝ) ≤ (q : ℝ) * n

private noncomputable def binJ (n : ℕ) (q : unitInterval) (m : ℕ) : Finset ℕ :=
  (Finset.Iic n).filter fun i ↦ (q : ℝ) * n - Real.sqrt n ≤ i ∧ (i : ℝ) ≤ (q : ℝ) * n - m

private noncomputable def binI' (n : ℕ) (q : unitInterval) (m : ℕ) : Finset ℕ :=
  (binJ n q m).image (· + m)

private lemma binJ_subset_binI (n : ℕ) (q : unitInterval) (m : ℕ) : binJ n q m ⊆ binI n q :=
  fun _ hi ↦ by
    simp only [binJ, binI, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.trans (sub_le_self _ (Nat.cast_nonneg m))⟩

private lemma binI'_subset_binI (n : ℕ) (q : unitInterval) (m : ℕ) : binI' n q m ⊆ binI n q :=
  fun _ hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [binJ, Finset.mem_filter, Finset.mem_Iic] at hi
    have hqn : ((i + m : ℕ) : ℝ) ≤ (q : ℝ) * n := by push_cast; linarith [hi.2.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by
      exact_mod_cast hqn.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) (unitInterval.le_one q))),
      by linarith [hi.2.1, Nat.cast_le (α := ℝ).mpr (Nat.le_add_right i m)], hqn⟩

private lemma mem_binI'_iff (n : ℕ) (q : unitInterval) (m k : ℕ) :
    k ∈ binI' n q m ↔ m ≤ k ∧ k - m ∈ binJ n q m := by
  simp only [binI', Finset.mem_image]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨heq ▸ Nat.le_add_left m i, by simpa [← heq]⟩,
    fun ⟨hmk, hk⟩ ↦ ⟨k - m, hk, Nat.sub_add_cancel hmk⟩⟩

private lemma binI_sdiff_binJ_card_le (n : ℕ) (q : unitInterval) (m : ℕ) :
    (binI n q \ binJ n q m).card ≤ m + 1 := by
  by_cases hneg : (q : ℝ) * n - m < 0
  · refine (Finset.card_le_card (t := Finset.range m) fun k hk ↦ ?_).trans (by simp)
    rw [Finset.mem_sdiff, binI, Finset.mem_filter] at hk
    exact Finset.mem_range.mpr (by exact_mod_cast (by linarith [hk.1.2.2] : (k : ℝ) < m))
  · push Not at hneg; set a := Nat.floor ((q : ℝ) * n - m); set b := Nat.floor ((q : ℝ) * n)
    have ha := Nat.floor_le hneg; have hlt := Nat.lt_floor_add_one ((q : ℝ) * n - m)
    have h1 : (b : ℝ) ≤ (q : ℝ) * n :=
      Nat.floor_le (mul_nonneg (unitInterval.nonneg q) (Nat.cast_nonneg n))
    have h2 : b < a + m + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
    refine (Finset.card_le_card (t := Finset.Icc (a + 1) (a + m)) fun k hk ↦ ?_).trans
      (by rw [Nat.card_Icc]; omega)
    rw [Finset.mem_sdiff, binI, binJ, Finset.mem_filter, Finset.mem_filter] at hk
    have hk_gt : (q : ℝ) * n - m < k := by_contra fun hle ↦ hk.2 ⟨hk.1.1, hk.1.2.1, not_lt.mp hle⟩
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast ha.trans_lt hk_gt,
      (Nat.le_floor hk.1.2.2).trans (by omega : b ≤ a + m)⟩

private noncomputable def binS (n : ℕ) (q : unitInterval) (m : ℕ) : ℝ :=
  ∑ i ∈ binI n q \ binJ n q m, Bin(n, q).real {i}

private noncomputable def binG (n : ℕ) (q : unitInterval) (m k : ℕ) : ℝ :=
  if k ∈ binI' n q m then Bin(n, q).real {k} - Bin(n, q).real {k - m}
  else if k ∈ binI n q then Bin(n, q).real {k} else 0

private noncomputable def binW (n : ℕ) (q : unitInterval) (m i k : ℕ) : ℝ :=
  (if i ∉ binI n q ∧ k = i then Bin(n, q).real {i} else 0) +
  (if i ∈ binJ n q m ∧ k = i + m then Bin(n, q).real {i} else 0) +
  (if i ∈ binI n q \ binJ n q m ∧ k ∈ binI n q then
    (if binS n q m = 0 then 0 else Bin(n, q).real {i} * binG n q m k / binS n q m) else 0)

private lemma binW_props (n : ℕ) (q : unitInterval) (m : ℕ) :
    (∀ i k, 0 ≤ binW n q m i k) ∧
    (∀ i ∈ Finset.Iic n, ∑ k ∈ Finset.Iic n, binW n q m i k = Bin(n, q).real {i}) ∧
    (∀ k ∈ Finset.Iic n, ∑ i ∈ Finset.Iic n, binW n q m i k = Bin(n, q).real {k}) := by
  let f : ℕ → ℝ := fun i ↦ Bin(n, q).real {i}
  have hf_nn : ∀ i, 0 ≤ f i := fun _ ↦ measureReal_nonneg
  have hI_sub : binI n q ⊆ Finset.Iic n := Finset.filter_subset _ _
  have hJ_sub := binJ_subset_binI n q m; have hI'_sub := binI'_subset_binI n q m
  have hg_nn : ∀ k, 0 ≤ binG n q m k := fun k ↦ by
    dsimp only [binG]; split_ifs with h1 _
    · obtain ⟨hmk, hm⟩ := (mem_binI'_iff n q m k).mp h1; simp only [binJ, Finset.mem_filter] at hm
      have hle_qn : ((k - m + m : ℕ) : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 1) := by
        rw [Nat.sub_add_cancel hmk, Nat.cast_sub hmk] at *; linarith [hm.2.2, unitInterval.nonneg q]
      have hmono := binomial_real_singleton_le_add (n := n) (q := q) (i := k - m) (m := m)
        (by rw [Nat.sub_add_cancel hmk]; exact Finset.mem_Iic.mp (hI_sub (hI'_sub h1))) hle_qn
      rw [Nat.sub_add_cancel hmk] at hmono; exact sub_nonneg.mpr hmono
    · exact hf_nn k
    · exact le_rfl
  have hsum_g : ∑ k ∈ binI n q, binG n q m k = binS n q m := by
    rw [← Finset.sum_sdiff hI'_sub (f := binG n q m)]
    have h1 : ∑ k ∈ binI n q \ binI' n q m, binG n q m k = ∑ k ∈ binI n q \ binI' n q m, f k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [binG, (Finset.mem_sdiff.mp hk).1, (Finset.mem_sdiff.mp hk).2]; rfl
    have h2 : ∑ k ∈ binI' n q m, binG n q m k = ∑ k ∈ binI' n q m, f k - ∑ i ∈ binJ n q m, f i := by
      rw [Finset.sum_congr rfl fun k hk ↦ by simp [binG, hk]; rfl, Finset.sum_sub_distrib]
      congr 1; rw [binI', Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [f]
    have hIp := Finset.sum_sdiff hI'_sub (f := f); have hJp := Finset.sum_sdiff hJ_sub (f := f)
    dsimp only [binS]; linarith
  have hg0 : binS n q m = 0 → ∀ k ∈ binI n q, binG n q m k = 0 := fun hS0 k hk ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hg_nn j).mp (hsum_g.trans hS0) k hk
  refine ⟨fun i k ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
  · dsimp only [binW]; refine add_nonneg (add_nonneg (by split_ifs <;> [exact hf_nn i; rfl])
      (by split_ifs <;> [exact hf_nn i; rfl])) ?_
    split_ifs <;> [rfl; exact div_nonneg (mul_nonneg (hf_nn i) (hg_nn k))
      (Finset.sum_nonneg fun _ _ ↦ hf_nn _); rfl]
  · by_cases hI : i ∈ binI n q
    · by_cases hJ : i ∈ binJ n q m
      · simp [binW, hI, hJ,
          show i ∉ binI n q \ binJ n q m from fun h ↦ (Finset.mem_sdiff.mp h).2 hJ,
          hI_sub (hI'_sub (Finset.mem_image_of_mem _ hJ))]
      · have hiIJ : i ∈ binI n q \ binJ n q m := Finset.mem_sdiff.mpr ⟨hI, hJ⟩
        simp only [binW, hI, not_true_eq_false, false_and, ↓reduceIte, hJ, hiIJ, true_and, zero_add]
        by_cases hS0 : binS n q m = 0
        · simp only [hS0, ↓reduceIte, ite_self, Finset.sum_const_zero]
          exact ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hf_nn j).mp hS0 i hiIJ).symm
        · simp only [hS0, ↓reduceIte]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hI_sub, ← Finset.sum_div, ← Finset.mul_sum, hsum_g,
            mul_div_cancel_right₀ _ hS0]
    · simp [binW, hI, hi, show i ∉ binJ n q m from fun h ↦ hI (hJ_sub h),
        show i ∉ binI n q \ binJ n q m from fun h ↦ hI (Finset.mem_sdiff.mp h).1]
  · by_cases hkI : k ∈ binI n q
    · have ht1 : ∑ i ∈ Finset.Iic n, (if i ∉ binI n q ∧ k = i then f i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨hiI, hki⟩ ↦ absurd (hki ▸ hkI) hiI
      have ht2 : ∑ i ∈ Finset.Iic n, (if i ∈ binJ n q m ∧ k = i + m then f i else 0) =
          if k ∈ binI' n q m then f (k - m) else 0 := by
        by_cases hkI' : k ∈ binI' n q m
        · obtain ⟨hmk, hkmJ⟩ := (mem_binI'_iff n q m k).mp hkI'
          rw [Finset.sum_eq_single (k - m) (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (by omega : i = k - m) hi) (fun hm ↦ absurd (hI_sub (hJ_sub hkmJ)) hm)]
          simp [hkmJ, Nat.sub_add_cancel hmk, hkI']
        · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
            absurd (h2 ▸ Finset.mem_image_of_mem _ h1) hkI', ite_eq_right_iff.mpr (absurd · hkI')]
      have ht3 : ∑ i ∈ Finset.Iic n, (if i ∈ binI n q \ binJ n q m ∧ k ∈ binI n q then
            if binS n q m = 0 then 0 else f i * binG n q m k / binS n q m else 0) =
          binG n q m k := by
        simp only [hkI, and_true]; by_cases hS0 : binS n q m = 0
        · simp [hS0, hg0 hS0 k hkI]
        · simp only [hS0, ↓reduceIte]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hI_sub), ← Finset.sum_div,
            ← Finset.sum_mul]; exact mul_div_cancel_left₀ _ hS0
      dsimp only [binW]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht1, zero_add, ht2, ht3]
      by_cases hkI' : k ∈ binI' n q m <;> simp [hkI, hkI', binG, f]
    · have hcongr : ∀ i ∈ Finset.Iic n, binW n q m i k = if i = k then f k else 0 := fun i _ ↦ by
        have hnot : ¬ (i ∈ binJ n q m ∧ k = i + m) := fun ⟨h1, h2⟩ ↦
          hkI (hI'_sub (h2 ▸ Finset.mem_image_of_mem _ h1))
        dsimp only [binW]; simp only [hnot, ↓reduceIte, hkI, and_false, add_zero]
        by_cases hik : i = k <;> [(subst hik; simp [hkI, f]); simp [hik, Ne.symm hik]]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']; simp [hk, f]

private lemma binW_eq_zero_of_not_mem {n m i k : ℕ} {q : unitInterval}
    (hp : (i, k) ∉ Finset.Iic n ×ˢ Finset.Iic n) : binW n q m i k = 0 := by
  have hI : binI n q ⊆ Finset.Iic n := Finset.filter_subset _ _
  rcases not_and_or.mp fun h ↦ hp (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr h.1,
      Finset.mem_Iic.mpr h.2⟩) with hi | hk
  · have hiI : i ∉ binI n q := fun h ↦ hi (Finset.mem_Iic.mp (hI h))
    have h0 : Bin(n, q).real {i} = 0 := by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]; simp
    simp [binW, hiI, show i ∉ binJ n q m from fun h ↦ hiI (binJ_subset_binI n q m h),
      show i ∉ binI n q \ binJ n q m from fun h ↦ hiI (Finset.mem_sdiff.mp h).1, h0]
  · have hkI : k ∉ binI n q := fun h ↦ hk (Finset.mem_Iic.mp (hI h))
    have h1 : (if i ∉ binI n q ∧ k = i then Bin(n, q).real {i} else 0) = 0 :=
      ite_eq_right_iff.mpr fun ⟨_, hki⟩ ↦ by
        rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (hki ▸ hk))]; simp
    simp [binW, h1, show ¬ (i ∈ binJ n q m ∧ k = i + m) from fun ⟨h1', h2'⟩ ↦
      hkI (binI'_subset_binI n q m (h2' ▸ Finset.mem_image_of_mem _ h1')), hkI]

/-- Coupled joint distribution on `{0, ..., n} × {0, ..., n}` with marginals `Bin(n, q)`
implementing the monotone shift by `m` on `binJ`. -/
noncomputable def binomialCouplingPMF (n : ℕ) (q : unitInterval) (m : ℕ) : PMF (ℕ × ℕ) :=
  PMF.ofFinset (fun p : ℕ × ℕ ↦ ENNReal.ofReal (binW n q m p.1 p.2))
    (Finset.Iic n ×ˢ Finset.Iic n)
    (by
      have hp := binW_props n q m; rw [Finset.sum_product, Finset.sum_congr rfl fun i hi ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp.1 i k), hp.2.1 i hi, ofReal_measureReal,
          ← binPMF_apply]]
      have hsum := (binPMF n q).tsum_coe
      rwa [tsum_eq_sum (s := Finset.Iic n) fun i hi ↦ by simp [binPMF_apply, binomial_singleton,
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (Finset.mem_Iic.not.mp hi))]] at hsum)
    (fun ⟨_, _⟩ hp ↦ by rw [binW_eq_zero_of_not_mem hp, ENNReal.ofReal_zero])

theorem binomialCouplingPMF_support_le (n : ℕ) (q : unitInterval) (m : ℕ) :
    ∀ p ∈ (binomialCouplingPMF n q m).support, p.1 ≤ n ∧ p.2 ≤ n := fun p hp ↦ by_contra fun h ↦
  (PMF.mem_support_iff _ _).mp hp (by rw [binomialCouplingPMF, PMF.ofFinset_apply_of_notMem _ _ (by
    simpa [Finset.mem_product, Finset.mem_Iic] using h)])

theorem binomialCouplingPMF_map_fst (n : ℕ) (q : unitInterval) (m : ℕ) :
    (binomialCouplingPMF n q m).map Prod.fst = binPMF n q := by
  ext i; rw [PMF.map_apply, binPMF_apply, tsum_eq_sum (s := Finset.Iic n ×ˢ Finset.Iic n)
    fun ⟨a, b⟩ hab ↦ by split_ifs <;> simp [binomialCouplingPMF, binW_eq_zero_of_not_mem hab]]
  have hp := binW_props n q m; rw [Finset.sum_product]; by_cases hi : i ≤ n
  · rw [Finset.sum_eq_single i (fun _ _ hxi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hxi])
      (fun hm ↦ absurd (Finset.mem_Iic.mpr hi) hm)]
    simp only [ite_true, binomialCouplingPMF, PMF.ofFinset_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hp.1 i _), hp.2.1 i (Finset.mem_Iic.mpr hi),
      ofReal_measureReal]
  · simp only [binomial_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), Nat.cast_zero,
      zero_mul, ENNReal.ofReal_zero]
    exact Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show i ≠ x from fun heq ↦ hi (heq ▸ Finset.mem_Iic.mp hx)]

theorem binomialCouplingPMF_map_snd (n : ℕ) (q : unitInterval) (m : ℕ) :
    (binomialCouplingPMF n q m).map Prod.snd = binPMF n q := by
  ext k; rw [PMF.map_apply, binPMF_apply, tsum_eq_sum (s := Finset.Iic n ×ˢ Finset.Iic n)
    fun ⟨a, b⟩ hab ↦ by split_ifs <;> simp [binomialCouplingPMF, binW_eq_zero_of_not_mem hab]]
  have hp := binW_props n q m; rw [Finset.sum_product_right]; by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k (fun _ _ hyk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyk])
      (fun hm ↦ absurd (Finset.mem_Iic.mpr hk) hm)]
    simp only [ite_true, binomialCouplingPMF, PMF.ofFinset_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hp.1 _ k), hp.2.2 k (Finset.mem_Iic.mpr hk),
      ofReal_measureReal]
  · simp only [binomial_singleton, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero,
      zero_mul, ENNReal.ofReal_zero]
    exact Finset.sum_eq_zero fun y hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [show k ≠ y from fun heq ↦ hk (heq ▸ Finset.mem_Iic.mp hy)]

private lemma binomialCouplingPMF_le_add_ge (n : ℕ) (q : unitInterval) (m : ℕ) :
    Bin(n, q).real (binJ n q m : Set ℕ) ≤
      (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.1 + m ≤ p.2} := by
  let S : Finset (ℕ × ℕ) := (binJ n q m).image fun i ↦ (i, i + m)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) ?_).trans (measureReal_mono (s₁ := (S : Set _))
    fun ⟨a, b⟩ h ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp h) with ⟨i, _, hEq⟩; rw [← hEq]; simp)
  rw [← binPMF_toMeasure, PMF.toMeasure_apply_finset, PMF.toMeasure_apply_finset,
    Finset.sum_image (fun _ _ _ _ hab ↦ by injection hab)]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [binPMF_apply, binomialCouplingPMF, PMF.ofFinset_apply, binW, ← ofReal_measureReal]
  have hnot : ¬ (i ∈ binI n q \ binJ n q m ∧ i + m ∈ binI n q) :=
    fun h ↦ (Finset.mem_sdiff.mp h.1).2 hi
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hi, true_and, ↓reduceIte, hnot, add_zero]
  exact le_add_of_nonneg_left (by split_ifs <;> [exact measureReal_nonneg; exact le_rfl])

private lemma binomialCouplingPMF_snd_lt_fst_le (n : ℕ) (q : unitInterval) (m : ℕ) :
    (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.2 < p.1} ≤
      Bin(n, q).real ((binI n q \ binJ n q m : Finset ℕ) : Set ℕ) := by
  have hsub : {p : ℕ × ℕ | p.2 < p.1} ∩ (binomialCouplingPMF n q m).support ⊆
      ((binI n q \ binJ n q m) ×ˢ Finset.Iic n : Finset (ℕ × ℕ)) := by
    rintro ⟨i, k⟩ ⟨(hlt : k < i), hsupp⟩
    have hik := binomialCouplingPMF_support_le n q m (i, k) hsupp
    rw [PMF.mem_support_iff, binomialCouplingPMF, PMF.ofFinset_apply, binW, ne_eq,
      ENNReal.ofReal_eq_zero, not_le] at hsupp
    have hiIJ : i ∈ binI n q \ binJ n q m := by
      by_contra hn; simp [show ¬ (i ∉ binI n q ∧ k = i) by omega,
        show ¬ (i ∈ binJ n q m ∧ k = i + m) by omega, hn] at hsupp
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hiIJ, Finset.mem_Iic.mpr hik.2⟩)
  refine ENNReal.toReal_mono (measure_ne_top _ _)
    ((PMF.toMeasure_mono _ MeasurableSet.of_discrete hsub).trans_eq ?_)
  rw [PMF.toMeasure_apply_finset, Finset.sum_product, ← binPMF_toMeasure,
    PMF.toMeasure_apply_finset]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hp := binW_props n q m; simp only [binomialCouplingPMF, PMF.ofFinset_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hp.1 i k),
    hp.2.1 i (Finset.filter_subset _ _ (Finset.sdiff_subset hi)), binPMF_apply, ofReal_measureReal]

theorem binomialCouplingPMF_asymptotic (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    ∃ (c' C' : ℝ) (N₀ : ℕ), 0 < c' ∧ 0 < C' ∧ ∀ n : ℕ, N₀ ≤ n →
      let m : ℕ := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
      c' ≤ (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.1 + m ≤ p.2} ∧
      (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.2 < p.1} ≤
        C' / (Real.log n) ^ 2 := by
  let v₀ : ℝ := (q : ℝ) * (1 - (q : ℝ)); have hv₀ : 0 < v₀ := mul_pos hq0 (sub_pos.mpr hq1)
  have hsv₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀
  let C_loc : ℝ := 1 / Real.sqrt (2 * Real.pi * v₀) + 10000 / v₀
  have hb_ber : ∀ᵐ x ∂Ber((1 : ℝ), 0, q), |x| ≤ 1 := by
    have hm01 : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) := (measurableSet_singleton (1 : ℝ)).insert 0
    have hmem : ∀ᵐ x ∂Ber((1 : ℝ), 0, q), x ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      rw [ae_iff, show {a : ℝ | a ∉ ({(0 : ℝ), 1} : Set ℝ)} = ({(0 : ℝ), 1} : Set ℝ)ᶜ from rfl,
        measure_compl hm01 (measure_ne_top _ _), bernoulliMeasure_apply _ hm01]; simp
    filter_upwards [hmem] with x hx; rcases hx with rfl | rfl <;> norm_num
  obtain ⟨K_BE, _, hBE⟩ := infinitePi_real_berry_esseen Ber((1 : ℝ), 0, q) hb_ber
    (by simp [v₀, hv₀])
  let a : ℝ := -1 / Real.sqrt v₀; let b : ℝ := -1 / (4 * Real.sqrt v₀)
  have hab : a < b := by
    dsimp [a, b]; rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt hsv₀ (by linarith)
  let c' : ℝ := (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) / 2
  have hc' : 0 < c' := half_pos (gaussian_Ioc_pos hab)
  have hlog_div : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / Real.sqrt n) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
        |>.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 8 ≤ (Real.log n) ^ 2 ∧
      (Real.log n) ^ 2 / Real.sqrt n ≤ 1 / 4 ∧ 2 * K_BE / Real.sqrt n ≤ c' :=
    (eventually_ge_atTop 2).and
      ((((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (3 : ℝ))).mono fun n (hn : 3 ≤ Real.log n) ↦ by nlinarith).and
      ((hlog_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (((by simpa [div_eq_mul_inv, mul_zero] using ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul (2 * K_BE) :
        Tendsto (fun n : ℕ ↦ 2 * K_BE / Real.sqrt n) atTop (𝓝 0))).eventually (Iic_mem_nhds hc'))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c', 2 * C_loc, N₀, hc', by dsimp only [C_loc]; positivity, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hlog8, hrat, hBE_err⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  set m : ℕ := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  have hm_lt : (m : ℝ) < Real.sqrt n / (Real.log n) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_div : (4 : ℝ) ≤ Real.sqrt n / (Real.log n) ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < (Real.log n) ^ 2)).mpr
      (by have := (div_le_iff₀ hsqn_pos).mp hrat; linarith)
  have h_a : Real.sqrt n / (Real.log n) ^ 2 ≤ Real.sqrt n / 8 :=
    div_le_div_of_nonneg_left hsqn_pos.le (by norm_num) hlog8
  have hm_le4 : (m : ℝ) ≤ Real.sqrt n / 4 := by linarith
  have hm_add1_le : (m : ℝ) + 1 ≤ 2 * (Real.sqrt n / (Real.log n) ^ 2) := by linarith
  have h_low : c' ≤ (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.1 + m ≤ p.2} := by
    refine le_trans ?_ (binomialCouplingPMF_le_add_ge n q m)
    let P_nat := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)
    let castSeq : (ℕ → ℕ) → (ℕ → ℝ) := fun ω j ↦ (ω j : ℝ)
    have hcast_meas : Measurable castSeq :=
      measurable_pi_iff.mpr fun j ↦ measurable_from_top.comp (measurable_pi_apply j)
    have hmap_nr : P_nat.map castSeq = Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), 0, q) := by
      rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_from_top]
      exact congrArg Measure.infinitePi (funext fun _ ↦
        (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure q).map_eq)
    have hlaw_sum : HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, ω j) Bin(n, q) P_nat := by
      simpa [Fin.sum_univ_eq_sum_range, Fintype.card_fin] using
        TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli ((iIndepFun_infinitePi fun _ ↦
          measurable_id).precomp (Fin.val_injective : Function.Injective (Fin.val : Fin n → ℕ)))
          (fun j : Fin n ↦ ⟨(measurable_pi_apply j.1).aemeasurable,
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, q)) j.1).map_eq⟩)
    change c' ≤ Bin(n, q).real {k : ℕ | k ∈ binJ n q m}
    rw [← hlaw_sum.measureReal_eq (p := fun k : ℕ ↦ k ∈ binJ n q m) MeasurableSet.of_discrete]
    let Z : (ℕ → ℝ) → ℝ := fun ω ↦ (Real.sqrt Var[id; Ber((1 : ℝ), 0, q)] * Real.sqrt n)⁻¹ *
      ∑ j ∈ Finset.range n, (ω j - ∫ t, t ∂Ber((1 : ℝ), 0, q))
    have hZ_meas : Measurable Z := measurable_const.mul
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).sub measurable_const)
    have hsub_ev : castSeq ⁻¹' {ω : ℕ → ℝ | a < Z ω ∧ Z ω ≤ b} ⊆
        {ω : ℕ → ℕ | ∑ j ∈ Finset.range n, ω j ∈ binJ n q m} := fun ω ⟨hZa, hZb⟩ ↦ by
      have hscale_pos : 0 < Real.sqrt v₀ * Real.sqrt n := by positivity
      have hscale_eq : (Real.sqrt v₀ * Real.sqrt n) * Z (castSeq ω) =
          ((∑ j ∈ Finset.range n, ω j : ℕ) : ℝ) - (q : ℝ) * n := by
        dsimp only [Z, castSeq]
        rw [TauCeti.Probability.variance_id_bernoulliMeasure,
          TauCeti.Probability.integral_id_bernoulliMeasure]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_sum]
        dsimp only [v₀]; field_simp [hscale_pos.ne']
      have ha_eq : (Real.sqrt v₀ * Real.sqrt n) * a = -Real.sqrt n := by
        dsimp [a]; field_simp [hsv₀.ne']
      have hb_eq : (Real.sqrt v₀ * Real.sqrt n) * b = -Real.sqrt n / 4 := by
        dsimp [b]; field_simp [hsv₀.ne']
      have h1 := ha_eq ▸ hscale_eq ▸ mul_lt_mul_of_pos_left hZa hscale_pos
      have h2 := hb_eq ▸ hscale_eq ▸ mul_le_mul_of_nonneg_left hZb hscale_pos.le
      have hqn_le : (q : ℝ) * n ≤ n :=
        mul_le_of_le_one_left (Nat.cast_nonneg n) (unitInterval.le_one q)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.cast_le (α := ℝ).mp
        (by linarith [Real.sqrt_nonneg n])), by linarith, by linarith [hm_le4]⟩
    refine le_trans ?_ (measureReal_mono hsub_ev)
    change c' ≤ P_nat.real (castSeq ⁻¹' ({ω : ℕ → ℝ | a < Z ω} ∩ {ω | Z ω ≤ b}))
    rw [← map_measureReal_apply hcast_meas ((measurableSet_lt measurable_const hZ_meas).inter
        (measurableSet_le hZ_meas measurable_const)), hmap_nr,
      show ({ω : ℕ → ℝ | a < Z ω} ∩ {ω | Z ω ≤ b}) = {ω | Z ω ≤ b} \ {ω | Z ω ≤ a} from by
        ext ω; simp [not_le]; tauto,
      measureReal_sdiff (fun _ hω ↦ le_trans hω hab.le) (measurableSet_le hZ_meas measurable_const)]
    dsimp only [c'] at hBE_err ⊢; rw [mul_div_assoc] at hBE_err
    linarith [(abs_le.mp (hBE n hn1 a)).2, (abs_le.mp (hBE n hn1 b)).1]
  have h_upp : (binomialCouplingPMF n q m).toMeasure.real {p : ℕ × ℕ | p.2 < p.1} ≤
      2 * C_loc / (Real.log n) ^ 2 := by
    refine (binomialCouplingPMF_snd_lt_fst_le n q m).trans ?_
    have hsum_bin : Bin(n, q).real ((binI n q \ binJ n q m : Finset ℕ) : Set ℕ) =
        ∑ k ∈ binI n q \ binJ n q m, Bin(n, q).real {k} := by
      rw [← binPMF_toMeasure, measureReal_def, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), measureReal_def]
    have hpt : ∀ k : ℕ, Bin(n, q).real {k} ≤ C_loc / Real.sqrt n := fun k ↦ by
      have hloc := (abs_le.mp (abs_binomial_real_singleton_sub_gaussian_le hn1 hq0 hq1 k)).2
      have hpi : Real.sqrt (2 * Real.pi * (n * v₀)) =
          Real.sqrt (2 * Real.pi * v₀) * Real.sqrt n := by
        rw [show 2 * Real.pi * (n * v₀) = 2 * Real.pi * v₀ * n by ring,
          Real.sqrt_mul (by positivity)]
      have h1 : 1 / Real.sqrt (2 * Real.pi * (n * v₀)) * Real.exp (-((k : ℝ) - (q : ℝ) * n) ^ 2 /
          (2 * (n * v₀))) ≤ (1 / Real.sqrt (2 * Real.pi * v₀)) / Real.sqrt n := by
        rw [hpi, one_div, mul_inv, ← one_div]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (by ring)
      have hsq_le_n : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by
        have : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1; nlinarith⟩
      have h2 : 10000 / (n * v₀) ≤ (10000 / v₀) / Real.sqrt n := by
        rw [div_div, mul_comm v₀ (Real.sqrt n)]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hsq_le_n hv₀.le)
      rw [show (n : ℝ) * (q : ℝ) * (1 - (q : ℝ)) = n * v₀ by dsimp only [v₀]; ring,
        mul_comm (n : ℝ) (q : ℝ)] at hloc
      dsimp only [C_loc]; linarith [add_div (1 / Real.sqrt (2 * Real.pi * v₀)) (10000 / v₀)
        (Real.sqrt n)]
    rw [hsum_bin]
    calc ∑ _k ∈ binI n q \ binJ n q m, Bin(n, q).real {_k}
        ≤ ∑ _k ∈ binI n q \ binJ n q m, (C_loc / Real.sqrt n) := Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ((binI n q \ binJ n q m).card : ℝ) * (C_loc / Real.sqrt n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((m : ℝ) + 1) * (C_loc / Real.sqrt n) := by
          gcongr; exact_mod_cast binI_sdiff_binJ_card_le n q m
      _ ≤ (2 * (Real.sqrt n / (Real.log n) ^ 2)) * (C_loc / Real.sqrt n) :=
          mul_le_mul_of_nonneg_right hm_add1_le (by positivity)
      _ = 2 * C_loc / (Real.log n) ^ 2 := by field_simp [hsqn_pos.ne']
  exact ⟨h_low, h_upp⟩

/-- Quantitative binomial coupling (`permuted-RW-20.tex` lines 783–794): for fixed `q ∈ (0, 1)`
and sufficiently large `n`, there exist coupled `Bin(n, q)` variables `(B_n, B'_n)` satisfying
`P(B'_n - B_n ≥ √n / (log n)^2) ≥ c' > 0` and `P(B'_n < B_n) ≤ C' / (log n)^2`. -/
theorem binomial_coupling (q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃ (c' C' : ℝ) (N₀ : ℕ), 0 < c' ∧ 0 < C' ∧
      ∀ n : ℕ, N₀ ≤ n → ∃ μ : PMF (ℕ × ℕ),
        (μ.map Prod.fst).toMeasure = Bin(n, q) ∧
        (μ.map Prod.snd).toMeasure = Bin(n, q) ∧
        c' ≤ μ.toMeasure.real {p : ℕ × ℕ | Real.sqrt n / (Real.log n) ^ 2 ≤ (p.2 : ℝ) - p.1} ∧
        μ.toMeasure.real {p : ℕ × ℕ | p.2 < p.1} ≤ C' / (Real.log n) ^ 2 := by
  obtain ⟨c', C', N₀, hc', hC', hN₀⟩ := binomialCouplingPMF_asymptotic q hq0 hq1
  refine ⟨c', C', N₀, hc', hC', fun n hn ↦ ?_⟩
  set m : ℕ := Nat.ceil (Real.sqrt n / (Real.log n) ^ 2)
  obtain ⟨hlow, hupp⟩ := hN₀ n hn
  refine ⟨binomialCouplingPMF n q m, by rw [binomialCouplingPMF_map_fst, binPMF_toMeasure],
    by rw [binomialCouplingPMF_map_snd, binPMF_toMeasure], hlow.trans (measureReal_mono
      fun ⟨a, b⟩ hab ↦ by
        have hab_r : (a : ℝ) + (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hab : a + m ≤ b)
        have hm_ge : Real.sqrt n / (Real.log n) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
        change Real.sqrt n / (Real.log n) ^ 2 ≤ (b : ℝ) - (a : ℝ); linarith), hupp⟩

end BinomialCoupling

end Papers.arxiv_2302_00760
