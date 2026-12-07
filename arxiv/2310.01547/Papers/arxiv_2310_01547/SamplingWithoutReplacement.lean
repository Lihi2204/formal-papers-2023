module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.LimitingWidth
public import TauCeti.Probability.PopulationSampling.Finite
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
public import PaperLib.Probability.Concentration.Serfling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Sampling Without Replacement: Setup, Background Facts, and Concentration (arXiv:2310.01547, §6.3)

Formalizes the finite-population sampling without replacement (WoR) setup, background concentration
facts, and high-probability empirical-mean/variance concentration from Shekhar and Ramdas (2023,
arXiv:2310.01547v2, §6.3 and Appendix F):
- Finite `[0, 1]` population mean `worPopMean`, variance `worPopVar`, uniform permutation
  observations `worObs`, WoR PrPl-EB CI (`worWeightedMean`, `worPrplWidth`, `worPrplCI`), WoR
  betting CI (`worCondMean`, `worBettingWealth`, `worSymmBettingWealth`, `worBettingCI`),
  Assumption `WorLimitingAssumption`, and WoR first-order limiting width `worFirstOrderWidth`.
- Hoeffding's convex comparison (`fact_hoeffding_relation`), Hoeffding's WoR tail inequality
  (`fact_wor_hoeffding_1`, `fact_wor_hoeffding_1_sampleWithoutReplacement`), Serfling's WoR tail
  inequality (`fact_wor_serfling`), and the Bardenet–Maillard Bernstein–Serfling width formula,
  its first-order limiting width (`worBernsteinWidth_tendsto`), and the `ρ = 1/2` remark
  comparison (`remark_wor_bernstein_lt_prpl_half`).
- Concentration events `worEventE1`, `worEventE2`, `worEventE` with `P(ℰ_n^c) ≤ 2 / n²`
  (`lemma_eb_cs_width_1`), Borel–Cantelli almost-sure convergence (`lemma_eb_cs_width_2`),
  small-`t` cutoff and uniform bet decay (`worCutoff`, `wor_eventually_prplBet_le`), and harmonic
  tail convergence (`wor_harmonic_diff_tendsto`).

The numerator and denominator limits (`lemma:eb-cs-width-3`, `lemma:eb-cs-width-4`), WoR PrPl-EB
limiting width, betting CI band enclosure (`lemma:wor-lemma-2`, `lemma:wor-lemma-3`), and main
comparison (`prop:wor-limiting-width`) live in `SamplingWithoutReplacementBetting`.

## Source correspondence

* `fact:hoeffding-relation`: `fact_hoeffding_relation`.
* `fact:wor-hoeffding-1`: `fact_wor_hoeffding_1`, `fact_wor_hoeffding_1_sampleWithoutReplacement`,
  `fact_wor_serfling`.
* `fact:wor-bernstein` and Remark (`newMain.tex:607–609`, `1684–1694`): `worBernsteinHalfWidth`,
  `worBernsteinWidth`, `worBernsteinCI`, `worBernsteinWidth_tendsto`,
  `remark_wor_bernstein_lt_prpl_half`.
* `assump:eb-cs-limiting-width`: `WorLimitingAssumption`, `worFirstOrderWidth`.
* `lemma:eb-cs-width-1`: `worEventE1`, `worEventE2`, `worEventE`, `lemma_eb_cs_width_1`.
* `lemma:eb-cs-width-2`: `lemma_eb_cs_width_2`.

## Formalization notes

* `newMain.tex:1708` writes denominator `1 + 1/(M - i + 1)` in `μ̃_t`, whereas `1714`, `1779`,
  `1802`, `1839`, `1904`, `1938`, and `1944` all use `1 + (i - 1)/(M - (i - 1)) = M/(M - i + 1)`;
  formalized with the consistent weight `worWeight M i = 1 + i / (M - i) = M / (M - i)` (0-indexed).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory Filter Finset ProbabilityTheory

namespace Papers.arxiv_2310_01547

/-! ### 1. Finite population, WoR observations, and WoR confidence intervals -/

/-- Finite-population mean `μ_M = (1 / M) ∑_{i : Fin M} x_i` (`newMain.tex:575`). -/
noncomputable def worPopMean {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, x i) / M

lemma worPopMean_def {M : ℕ} (x : Fin M → ℝ) :
    worPopMean x = (∑ i : Fin M, x i) / M := by rfl

lemma worPopMean_mem_Icc {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : worPopMean x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [worPopMean_def]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hx i).1) hM_pos.le,
    (div_le_one hM_pos).mpr ?_⟩
  calc ∑ i : Fin M, x i ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hx i).2
    _ = M := by simp

/-- Finite-population variance `σ_M² = (1 / M) ∑_{i : Fin M} (x_i - μ_M)²` (`newMain.tex:575`). -/
noncomputable def worPopVar {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, (x i - worPopMean x) ^ 2) / M

lemma worPopVar_def {M : ℕ} (x : Fin M → ℝ) :
    worPopVar x = (∑ i : Fin M, (x i - worPopMean x) ^ 2) / M := by rfl

lemma worPopVar_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ worPopVar x := by
  rw [worPopVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)

lemma worPopVar_le_one_fourth {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : worPopVar x ≤ 1 / 4 := by
  rw [worPopVar_def]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set μ := worPopMean x
  have hμ : ∑ i : Fin M, x i = (M : ℝ) * μ := by
    rw [show μ = (∑ i : Fin M, x i) / M from rfl]; field_simp [hM_pos.ne']
  have hsum : ∑ i : Fin M, (x i - μ) ^ 2 = (∑ i : Fin M, x i ^ 2) - (M : ℝ) * μ ^ 2 := by
    have hpt : ∀ i : Fin M, (x i - μ) ^ 2 = x i ^ 2 - 2 * μ * x i + μ ^ 2 := fun i ↦ by ring
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hμ]
    ring
  have hsq : ∑ i : Fin M, x i ^ 2 ≤ ∑ i : Fin M, x i :=
    Finset.sum_le_sum fun i _ ↦ by nlinarith [(hx i).1, (hx i).2]
  rw [hsum, div_le_iff₀ hM_pos]
  nlinarith [sq_nonneg (μ - 1 / 2), hsq, hμ]

/-- Without-replacement observation sequence `X_t(ω) = x (π ω t)` for `t < M` (and `0` for
`t ≥ M`), where `π : Ω → Equiv.Perm (Fin M)` is a random permutation. -/
def worObs {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    (t : ℕ) (ω : Ω) : ℝ :=
  if h : t < M then x (π ω ⟨t, h⟩) else 0

lemma worObs_def {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    (t : ℕ) (ω : Ω) : worObs x π t ω = if h : t < M then x (π ω ⟨t, h⟩) else 0 := by rfl

@[simp]
lemma worObs_of_lt {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    {t : ℕ} (ht : t < M) (ω : Ω) : worObs x π t ω = x (π ω ⟨t, ht⟩) := by
  simp [worObs, ht]

lemma worObs_mem_Icc {Ω : Type*} {M : ℕ} {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (π : Ω → Equiv.Perm (Fin M)) (t : ℕ) (ω : Ω) :
    worObs x π t ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [worObs_def]
  split_ifs with ht
  · exact hx _
  · exact ⟨le_rfl, zero_le_one⟩

private lemma measurable_worObs {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin M))] [MeasurableSingletonClass (Equiv.Perm (Fin M))]
    (x : Fin M → ℝ) {π : Ω → Equiv.Perm (Fin M)} (hπ : Measurable π) (t : ℕ) :
    Measurable (worObs x π t) := by
  have heq : worObs x π t = fun ω ↦ if h : t < M then x (π ω ⟨t, h⟩) else 0 := rfl
  rw [heq]
  by_cases ht : t < M
  · simp only [ht, ↓reduceDIte]
    exact (measurable_of_finite (fun σ : Equiv.Perm (Fin M) ↦ x (σ ⟨t, ht⟩))).comp hπ
  · simp only [ht, ↓reduceDIte]
    exact measurable_const

/-- WoR finite-population weight `1 + i / (M - i) = M / (M - i)` at 0-indexed step `i < M`
(`newMain.tex:1714`, `1779`, `1904`, `1938`). -/
noncomputable def worWeight (M i : ℕ) : ℝ :=
  1 + (i : ℝ) / ((M : ℝ) - (i : ℝ))

lemma worWeight_def (M i : ℕ) : worWeight M i = 1 + (i : ℝ) / ((M : ℝ) - (i : ℝ)) := by rfl

lemma worWeight_eq_div {M i : ℕ} (hi : i < M) :
    worWeight M i = (M : ℝ) / ((M : ℝ) - (i : ℝ)) := by
  rw [worWeight_def]
  have hne : (M : ℝ) - (i : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hi).ne'
  field_simp [hne]; ring

lemma one_le_worWeight {M i : ℕ} (hi : i < M) : 1 ≤ worWeight M i := by
  rw [worWeight_def]
  have hpos : (0 : ℝ) < (M : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hi)
  linarith [div_nonneg (Nat.cast_nonneg i) hpos.le]

lemma worWeight_le_of_div_le {M n i : ℕ} {ρ' : ℝ} (hi : i < n) (hn : n < M) (hρ' : ρ' < 1)
    (hdiv : (n : ℝ) / M ≤ ρ') : worWeight M i ≤ 1 / (1 - ρ') := by
  rw [worWeight_eq_div (hi.trans hn)]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1ρ : 0 < 1 - ρ' := sub_pos.mpr hρ'
  have hMi : (1 - ρ') * M ≤ (M : ℝ) - (i : ℝ) := by
    have hnle : (n : ℝ) ≤ ρ' * M := (div_le_iff₀ hM).mp hdiv
    have hile : (i : ℝ) ≤ n := Nat.cast_le.mpr hi.le
    linarith
  have hMi_pos : (0 : ℝ) < (M : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (hi.trans hn))
  rw [div_le_div_iff₀ hMi_pos h1ρ]
  linarith

/-- WoR PrPl-EB weighted mean estimate `μ̃_n` (`newMain.tex:1708`, `1938`, using the consistent
weight `worWeight M i = 1 + i / (M - i)` in the denominator). -/
noncomputable def worWeightedMean {Ω : Type*} (X lam : ℕ → Ω → ℝ) (M n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n,
      lam i ω * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i))) /
    ∑ i ∈ Finset.range n, lam i ω * worWeight M i

lemma worWeightedMean_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (M n : ℕ) (ω : Ω) :
    worWeightedMean X lam M n ω =
      (∑ i ∈ Finset.range n,
          lam i ω * (X i ω + (∑ j ∈ Finset.range i, X j ω) / ((M : ℝ) - i))) /
        ∑ i ∈ Finset.range n, lam i ω * worWeight M i := by rfl

/-- WoR PrPl-EB half-width `w_n^(PrPl-EB) / 2` (`newMain.tex:1714`). -/
noncomputable def worPrplHalfWidth {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ)
    (M n : ℕ) (ω : Ω) : ℝ :=
  (Real.log (2 / α) + 4 * ∑ i ∈ Finset.range n,
      psiE (lam i ω) * (X i ω - sampleMeanPrefix X i ω) ^ 2) /
    ∑ i ∈ Finset.range n, lam i ω * worWeight M i

lemma worPrplHalfWidth_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ) (M n : ℕ) (ω : Ω) :
    worPrplHalfWidth X lam α M n ω =
      (Real.log (2 / α) + 4 * ∑ i ∈ Finset.range n,
          psiE (lam i ω) * (X i ω - sampleMeanPrefix X i ω) ^ 2) /
        ∑ i ∈ Finset.range n, lam i ω * worWeight M i := by rfl

lemma worPrplHalfWidth_nonneg {Ω : Type*} (X lam : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {M n : ℕ} (hn : n ≤ M) {ω : Ω} (hlam0 : ∀ i < n, 0 ≤ lam i ω)
    (hlam1 : ∀ i < n, lam i ω < 1) : 0 ≤ worPrplHalfWidth X lam α M n ω := by
  rw [worPrplHalfWidth_def]
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hden : 0 ≤ ∑ i ∈ Finset.range n, lam i ω * worWeight M i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hlam0 i (Finset.mem_range.mp hi))
      (zero_le_one.trans (one_le_worWeight ((Finset.mem_range.mp hi).trans_le hn)))
  have hnum : 0 ≤ ∑ i ∈ Finset.range n,
      psiE (lam i ω) * (X i ω - sampleMeanPrefix X i ω) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (psiE_nonneg (hlam1 i (Finset.mem_range.mp hi))) (sq_nonneg _)
  positivity

/-- WoR PrPl-EB full width `w_n^(PrPl-EB)` (`newMain.tex:1714`). -/
noncomputable def worPrplWidth {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ)
    (M n : ℕ) (ω : Ω) : ℝ :=
  2 * worPrplHalfWidth X lam α M n ω

lemma worPrplWidth_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ) (M n : ℕ) (ω : Ω) :
    worPrplWidth X lam α M n ω = 2 * worPrplHalfWidth X lam α M n ω := by rfl

/-- WoR PrPl-EB confidence interval `C_n^(PrPl-EB) = [μ̃_n ± w_n^(PrPl-EB)/2]`
(`newMain.tex:1712`). -/
noncomputable def worPrplCI {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ)
    (M n : ℕ) (ω : Ω) : Set ℝ :=
  Set.Icc (worWeightedMean X lam M n ω - worPrplHalfWidth X lam α M n ω)
    (worWeightedMean X lam M n ω + worPrplHalfWidth X lam α M n ω)

lemma worPrplCI_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (α : ℝ) (M n : ℕ) (ω : Ω) :
    worPrplCI X lam α M n ω =
      Set.Icc (worWeightedMean X lam M n ω - worPrplHalfWidth X lam α M n ω)
        (worWeightedMean X lam M n ω + worPrplHalfWidth X lam α M n ω) := by rfl

lemma ciWidth_worPrplCI {Ω : Type*} (X lam : ℕ → Ω → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {M n : ℕ} (hn : n ≤ M) {ω : Ω} (hlam0 : ∀ i < n, 0 ≤ lam i ω)
    (hlam1 : ∀ i < n, lam i ω < 1) :
    ciWidth (worPrplCI X lam α M n ω) = worPrplWidth X lam α M n ω := by
  rw [worPrplCI_def, worPrplWidth_def,
    ciWidth_Icc (by linarith [worPrplHalfWidth_nonneg X lam hα0 hα1 hn hlam0 hlam1])]
  ring

/-- WoR time-varying conditional mean `m_t = (M m - ∑_{j < t} X_j) / (M - t)` at 0-indexed step
`t` (`newMain.tex:1720`). -/
noncomputable def worCondMean {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℕ) (m : ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  ((M : ℝ) * m - ∑ j ∈ Finset.range t, X j ω) / ((M : ℝ) - t)

lemma worCondMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (M : ℕ) (m : ℝ) (t : ℕ) (ω : Ω) :
    worCondMean X M m t ω = ((M : ℝ) * m - ∑ j ∈ Finset.range t, X j ω) / ((M : ℝ) - t) := by
  rfl

@[simp]
lemma worCondMean_zero {Ω : Type*} (X : ℕ → Ω → ℝ) {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (ω : Ω) :
    worCondMean X M m 0 ω = m := by
  rw [worCondMean_def]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hM_ne]

lemma worCondMean_true_mem_Icc {Ω : Type*} {M : ℕ} {x : Fin M → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (π : Ω → Equiv.Perm (Fin M)) {t : ℕ} (ht : t < M)
    (ω : Ω) : worCondMean (worObs x π) M (worPopMean x) t ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [worCondMean_def]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hMt : (0 : ℝ) < (M : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr ht)
  have hsum_all : (M : ℝ) * worPopMean x = ∑ i ∈ Finset.range M, worObs x π i ω := by
    rw [worPopMean_def, mul_div_cancel₀ _ hM_pos.ne', ← Equiv.sum_comp (π ω) x]
    have hfg : ∑ i : Fin M, x (π ω i) = ∑ i : Fin M, worObs x π i.1 ω :=
      Finset.sum_congr rfl fun i _ ↦ (worObs_of_lt x π i.2 ω).symm
    rw [hfg, Fin.sum_univ_eq_sum_range (fun i ↦ worObs x π i ω)]
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ worObs x π i ω) ht.le
  have hdiff : (M : ℝ) * worPopMean x - ∑ j ∈ Finset.range t, worObs x π j ω =
      ∑ i ∈ Finset.Ico t M, worObs x π i ω := by linarith
  rw [hdiff]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (worObs_mem_Icc hx π i ω).1) hMt.le,
    (div_le_one hMt).mpr ?_⟩
  calc ∑ i ∈ Finset.Ico t M, worObs x π i ω
      ≤ ∑ _i ∈ Finset.Ico t M, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (worObs_mem_Icc hx π i ω).2
    _ = ((M - t : ℕ) : ℝ) := by simp
    _ = (M : ℝ) - t := by rw [Nat.cast_sub ht.le]

lemma abs_sub_worCondMean_le {Ω : Type*} {X : ℕ → Ω → ℝ} {M t : ℕ} (ht : t < M) {m : ℝ} {ω : Ω}
    (hX : ∀ j ≤ t, X j ω ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    |X t ω - worCondMean X M m t ω| ≤ (M : ℝ) / ((M : ℝ) - t) := by
  have hMt : (0 : ℝ) < (M : ℝ) - t := sub_pos.mpr (Nat.cast_lt.mpr ht)
  have heq : X t ω - worCondMean X M m t ω =
      (((M : ℝ) - t) * X t ω + (∑ j ∈ Finset.range t, X j ω) - (M : ℝ) * m) / ((M : ℝ) - t) := by
    rw [worCondMean_def]; field_simp [hMt.ne']; ring
  rw [heq, abs_div, abs_of_pos hMt]
  refine div_le_div_of_nonneg_right ?_ hMt.le
  have hS0 : 0 ≤ ∑ j ∈ Finset.range t, X j ω :=
    Finset.sum_nonneg fun j hj ↦ (hX j (Finset.mem_range.mp hj).le).1
  have hS1 : ∑ j ∈ Finset.range t, X j ω ≤ t := by
    calc ∑ j ∈ Finset.range t, X j ω
        ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ (hX j (Finset.mem_range.mp hj).le).2
      _ = t := by simp
  have hX0 := (hX t le_rfl).1
  have hX1 := (hX t le_rfl).2
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [abs_le]
  constructor <;> nlinarith [hm.1, hm.2]

/-- WoR betting wealth process `W_n(m) = ∏_{t < n} (1 + λ_t(m) (X_t - m_t))`
(`newMain.tex:1724`). -/
noncomputable def worBettingWealth {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (M : ℕ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ Finset.range n, (1 + lam m t ω * (X t ω - worCondMean X M m t ω))

lemma worBettingWealth_def {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (M : ℕ) (m : ℝ) (n : ℕ) (ω : Ω) :
    worBettingWealth X lam M m n ω =
      ∏ t ∈ Finset.range n, (1 + lam m t ω * (X t ω - worCondMean X M m t ω)) := by rfl

@[simp]
lemma worBettingWealth_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℝ → ℕ → Ω → ℝ)
    (M : ℕ) (m : ℝ) (ω : Ω) : worBettingWealth X lam M m 0 ω = 1 := by
  simp [worBettingWealth]

/-- Symmetric two-sided WoR betting wealth `W_n(m) = (W_n^+(m) + W_n^-(m)) / 2`
(`newMain.tex:1789`). -/
noncomputable def worSymmBettingWealth {Ω : Type*} (X lam : ℕ → Ω → ℝ)
    (M : ℕ) (m : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (worBettingWealth X (fun _ ↦ lam) M m n ω +
    worBettingWealth X (fun _ t ω' ↦ -lam t ω') M m n ω) / 2

lemma worSymmBettingWealth_def {Ω : Type*} (X lam : ℕ → Ω → ℝ) (M : ℕ) (m : ℝ) (n : ℕ) (ω : Ω) :
    worSymmBettingWealth X lam M m n ω =
      (worBettingWealth X (fun _ ↦ lam) M m n ω +
        worBettingWealth X (fun _ t ω' ↦ -lam t ω') M m n ω) / 2 := by rfl

/-- WoR betting confidence interval `C_n^(bet) = {m ∈ [0, 1] : W_n(m) < 1 / α}`
(`newMain.tex:1793`). -/
def worBettingCI {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  bettingCI W α n ω

lemma worBettingCI_def {Ω : Type*} (W : ℝ → ℕ → Ω → ℝ) (α : ℝ) (n : ℕ) (ω : Ω) :
    worBettingCI W α n ω = bettingCI W α n ω := by rfl

@[simp]
lemma mem_worBettingCI_iff {Ω : Type*} {W : ℝ → ℕ → Ω → ℝ} {α : ℝ} {n : ℕ} {ω : Ω} {m : ℝ} :
    m ∈ worBettingCI W α n ω ↔ m ∈ Set.Icc (0 : ℝ) 1 ∧ W m n ω < 1 / α :=
  mem_bettingCI_iff

/-- Assumption `assump:eb-cs-limiting-width` (`newMain.tex:585–592`): a sequence of `[0, 1]`-valued
finite populations `(x_M)_{M ≥ 1}` whose variances `σ_M²` converge to `σ² > 0`. -/
def WorLimitingAssumption (x : (M : ℕ) → Fin M → ℝ) (σ : ℝ) : Prop :=
  (∀ M i, x M i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < σ ∧
    Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2))

lemma worLimitingAssumption_iff {x : (M : ℕ) → Fin M → ℝ} {σ : ℝ} :
    WorLimitingAssumption x σ ↔
      (∀ M i, x M i ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < σ ∧
        Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)) := by exact Iff.rfl

/-- WoR first-order limiting width `γ₁(ρ) = limsup_{M → ∞} √(n(M)) * w_M(ω)` in `EReal`
(`newMain.tex:595`). -/
noncomputable def worFirstOrderWidth {Ω : Type*} (n : ℕ → ℕ) (w : ℕ → Ω → ℝ) (ω : Ω) : EReal :=
  Filter.limsup (fun M : ℕ ↦ ((Real.sqrt (n M) * w M ω : ℝ) : EReal)) Filter.atTop

lemma worFirstOrderWidth_def {Ω : Type*} (n : ℕ → ℕ) (w : ℕ → Ω → ℝ) (ω : Ω) :
    worFirstOrderWidth n w ω =
      Filter.limsup (fun M : ℕ ↦ ((Real.sqrt (n M) * w M ω : ℝ) : EReal)) Filter.atTop := by rfl

lemma worFirstOrderWidth_of_tendsto {Ω : Type*} {n : ℕ → ℕ} {w : ℕ → Ω → ℝ} {ω : Ω} {L : ℝ}
    (hL : Tendsto (fun M : ℕ ↦ Real.sqrt (n M) * w M ω) atTop (𝓝 L)) :
    worFirstOrderWidth n w ω = (L : EReal) :=
  worFirstOrderWidth_def n w ω ▸ (EReal.tendsto_coe.mpr hL).limsup_eq

lemma worFirstOrderWidth_le_of_eventually_le {Ω : Type*} {n : ℕ → ℕ} {w : ℕ → Ω → ℝ} {ω : Ω}
    {f : ℕ → ℝ} {L : ℝ} (hle : ∀ᶠ M : ℕ in atTop, Real.sqrt (n M) * w M ω ≤ f M)
    (hf : Tendsto f atTop (𝓝 L)) : worFirstOrderWidth n w ω ≤ (L : EReal) := by
  rw [worFirstOrderWidth_def]
  refine (Filter.limsup_le_limsup ?_).trans_eq (EReal.tendsto_coe.mpr hf).limsup_eq
  filter_upwards [hle] with M hM
  exact EReal.coe_le_coe_iff.mpr hM

lemma tendsto_nat_of_div_tendsto {n : ℕ → ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    Tendsto n atTop atTop := by
  have hmul := hn_ratio.pos_mul_atTop hρ0 tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun M : ℕ ↦ (n M : ℝ)) atTop atTop :=
    hmul.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ div_mul_cancel₀ _ (by positivity)⟩)
  rw [tendsto_atTop_atTop] at hreal ⊢
  intro b; obtain ⟨M₀, hM₀⟩ := hreal b
  exact ⟨M₀, fun M hM ↦ Nat.cast_le.mp (hM₀ M hM)⟩

/-! ### 2. Background facts (`fact:hoeffding-relation`, `fact:wor-hoeffding-1`, `wor-bernstein`) -/

/-- **Hoeffding convex comparison (`fact:hoeffding-relation`, `newMain.tex:1664–1671`)**: for any
convex function `f : ℝ → ℝ`, `E[f(∑_{i < n} X_i)] ≤ E[f(∑_{i < n} Y_i)]` comparing uniform
sampling without replacement (`π` uniform on `Equiv.Perm (Fin M)`) against i.i.d. uniform sampling
with replacement (`σ_i` i.i.d. uniform on `Fin M`). -/
theorem fact_hoeffding_relation {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {M n : ℕ} (hn : n ≤ M) (x : Fin M → ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P)
    {σ : Fin n → Ω' → Fin M} (hind : iIndepFun σ P')
    (hσ : ∀ i, IsUniformFintype (σ i) P') :
    ∫ ω, f (∑ i : Fin n, x (π ω (Fin.castLE hn i))) ∂P ≤
      ∫ ω', f (∑ i : Fin n, x (σ i ω')) ∂P' :=
  hoeffding_withoutReplacement_le_withReplacement_integral_univ (Fin.castLEEmb hn) hf x hπ hind hσ

/-- **Serfling inequality (`newMain.tex:581`, `1680`)** for
`TauCeti.Probability.sampleWithoutReplacement` on a `[0, 1]`-valued population of size `M`. -/
theorem fact_wor_serfling {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {x : Fin M → ℝ}
    (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (Measure.dirac x)).real
        {ω : Fin n → ℝ | ε ≤ |(∑ i : Fin n, ω i) / n - worPopMean x|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (1 - ((n : ℝ) - 1) / M)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have htail := sampleWithoutReplacement_serfling_tail (κ := Fin M) (s := n)
    hn1 (by simpa using hnM) (a := 0) (b := 1) (r := (n : ℝ) * ε) zero_le_one
    (fun k ↦ hx k) (mul_nonneg hn_pos.le hε)
  simp only [Fintype.card_fin] at htail
  have hset : {ω : Fin n → ℝ | ε ≤ |(∑ i : Fin n, ω i) / n - worPopMean x|} =
      {ω : Fin n → ℝ |
        (n : ℝ) * ε ≤ |(∑ i : Fin n, ω i) - (n : ℝ) * ((∑ k : Fin M, x k) / M)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, worPopMean_def]
    have hmul : |(∑ i : Fin n, ω i) - (n : ℝ) * ((∑ k : Fin M, x k) / M)| =
        (n : ℝ) * |(∑ i : Fin n, ω i) / n - (∑ k : Fin M, x k) / M| := by
      rw [show (∑ i : Fin n, ω i) - (n : ℝ) * ((∑ k : Fin M, x k) / M) =
        (n : ℝ) * ((∑ i : Fin n, ω i) / n - (∑ k : Fin M, x k) / M) by field_simp [hn_pos.ne'],
        abs_mul, abs_of_pos hn_pos]
    rw [hmul, mul_le_mul_iff_right₀ hn_pos]
  rw [hset]
  refine htail.trans_eq ?_
  congr 2
  have hsub : (1 : ℝ) - 0 = 1 := sub_zero 1
  rw [hsub]; field_simp [hn_pos.ne']

/-- **Hoeffding's WoR inequality (`fact:wor-hoeffding-1`, `newMain.tex:1673–1679`)** on
`TauCeti.Probability.sampleWithoutReplacement`, deduced from `fact_wor_serfling`. -/
theorem fact_wor_hoeffding_1_sampleWithoutReplacement {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {x : Fin M → ℝ} (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin n) (Measure.dirac x)).real
        {ω : Fin n → ℝ | ε ≤ |(∑ i : Fin n, ω i) / n - worPopMean x|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  refine (fact_wor_serfling hn1 hnM hx hε).trans ?_
  gcongr
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hfac_pos : 0 < 1 - ((n : ℝ) - 1) / M := by
    rw [sub_pos, div_lt_one hM_pos]
    have : (n : ℝ) ≤ M := Nat.cast_le.mpr hnM
    linarith
  have hfac_le : 1 - ((n : ℝ) - 1) / M ≤ 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    linarith [div_nonneg (sub_nonneg.mpr this) hM_pos.le]
  have hnum_nn : 0 ≤ 2 * (n : ℝ) * ε ^ 2 := by positivity
  rw [div_le_iff₀ hfac_pos]
  nlinarith

private lemma single_draw_mgf_le {M : ℕ} (hM : 1 ≤ M) {x : Fin M → ℝ}
    (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (s * (x k - worPopMean x)) ≤ Real.exp (s ^ 2 / 8) := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _ : MeasurableSpace (Fin M) := ⊤
  have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
  obtain ⟨ν, hν_prob, hν_unif⟩ := ProbabilityTheory.exists_isUniformFintype (Fin M)
  have hint_eq : ∫ k, x k ∂ν = worPopMean x := by
    simpa [Fintype.card_fin, smul_eq_mul, worPopMean_def, div_eq_inv_mul] using
      hν_unif.integral_comp x
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := x) (a := 0) (b := 1)
    (measurable_of_finite x).aemeasurable (Filter.Eventually.of_forall fun k ↦ hx k)
  have hmgf := hsg.mgf_le s
  rw [mgf, hint_eq] at hmgf
  have hcomp := hν_unif.integral_comp (fun k : Fin M ↦ Real.exp (s * (x k - worPopMean x)))
  simp only [id_eq, Fintype.card_fin, smul_eq_mul] at hcomp
  rw [hcomp] at hmgf
  refine hmgf.trans_eq ?_
  congr 1; norm_num; ring

private lemma worObs_sum_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {x : Fin M → ℝ}
    (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P) :
    HasSubgaussianMGF (fun ω ↦ (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x)
      (Real.toNNReal ((n : ℝ) / 4)) P := by
  have hM : 1 ≤ M := hn1.trans hnM
  set μ := worPopMean x
  have hsum_eq : ∀ ω, (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * μ =
      ∑ i : Fin n, (x (π ω (Fin.castLE hnM i)) - μ) := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have hfg : ∑ i : Fin n, x (π ω (Fin.castLE hnM i)) = ∑ i : Fin n, worObs x π i.1 ω :=
      Finset.sum_congr rfl fun i _ ↦ (worObs_of_lt x π (i.2.trans_le hnM) ω).symm
    rw [hfg, Fin.sum_univ_eq_sum_range (fun i ↦ worObs x π i ω)]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
  · have : (fun ω ↦ Real.exp (s * ((∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * μ))) =
        (fun σ : Equiv.Perm (Fin M) ↦
          Real.exp (s * (∑ i : Fin n, (x (σ (Fin.castLE hnM i)) - μ)))) ∘ π := by
      ext ω; simp [hsum_eq ω]
    rw [this]; exact hπ.integrable_comp _
  · rw [mgf]
    have hcomp : ∫ ω, Real.exp (s * ((∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * μ)) ∂P =
        (Nat.factorial M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M),
          Real.exp (s * (∑ i : Fin n, (x (σ (Fin.castLE hnM i)) - μ))) := by
      have hint := hπ.integral_comp
        (fun σ : Equiv.Perm (Fin M) ↦ Real.exp (s * ∑ i : Fin n, (x (σ (Fin.castLE hnM i)) - μ)))
      simpa only [Fintype.card_perm, Fintype.card_fin, smul_eq_mul, ← hsum_eq] using hint
    rw [hcomp]
    have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ Real.exp (s * y)) :=
      ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ by
        simpa [smul_eq_mul, mul_add, mul_left_comm] using
          convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) hu hv huv⟩
    have hhoeff := hoeffding_withoutReplacement_le_withReplacement_sum_univ
      (e := Fin.castLEEmb hnM) hconv (fun k : Fin M ↦ x k - μ)
    have hrhs : ((M : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Fin M,
        Real.exp (s * ∑ i : Fin n, (x (τ i) - μ)) =
        ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (s * (x k - μ))) ^ n := by
      have hprod : ∑ τ : Fin n → Fin M, Real.exp (s * ∑ i : Fin n, (x (τ i) - μ)) =
          (∑ k : Fin M, Real.exp (s * (x k - μ))) ^ n := by
        calc ∑ τ : Fin n → Fin M, Real.exp (s * ∑ i : Fin n, (x (τ i) - μ))
            = ∑ τ : Fin n → Fin M, ∏ i : Fin n, Real.exp (s * (x (τ i) - μ)) := by
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [Finset.mul_sum, Real.exp_sum]
          _ = ∏ _i : Fin n, ∑ k : Fin M, Real.exp (s * (x k - μ)) :=
              (Fintype.prod_sum fun (_ : Fin n) (k : Fin M) ↦ Real.exp (s * (x k - μ))).symm
          _ = (∑ k : Fin M, Real.exp (s * (x k - μ))) ^ n := by simp
      rw [hprod, mul_pow, inv_pow]
    calc (Nat.factorial M : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin M),
            Real.exp (s * ∑ i : Fin n, (x (σ (Fin.castLE hnM i)) - μ))
        ≤ ((M : ℝ) ^ n)⁻¹ * ∑ τ : Fin n → Fin M,
            Real.exp (s * ∑ i : Fin n, (x (τ i) - μ)) := hhoeff
      _ = ((M : ℝ)⁻¹ * ∑ k : Fin M, Real.exp (s * (x k - μ))) ^ n := hrhs
      _ ≤ (Real.exp (s ^ 2 / 8)) ^ n :=
          pow_le_pow_left₀ (by positivity) (single_draw_mgf_le hM hx s) n
      _ = Real.exp (↑(Real.toNNReal ((n : ℝ) / 4)) * s ^ 2 / 2) := by
          rw [← Real.exp_nat_mul, Real.coe_toNNReal _ (by positivity)]; congr 1; ring

/-- **Hoeffding's WoR inequality (`fact:wor-hoeffding-1`, `newMain.tex:1673–1679`)** for uniform
random permutations `IsUniformFintype π P`, proved via `fact:hoeffding-relation` and sub-Gaussian
MGFs. -/
theorem fact_wor_hoeffding_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {x : Fin M → ℝ}
    (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |sampleMeanPrefix (worObs x π) n ω - worPopMean x|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsg := worObs_sum_hasSubgaussianMGF hn1 hnM hx hπ
  have hup := hsg.measure_ge_le (mul_nonneg hn_pos.le hε)
  have hlo := hsg.neg.measure_ge_le (mul_nonneg hn_pos.le hε)
  have hexp : -((n : ℝ) * ε) ^ 2 / (2 * ↑(Real.toNNReal ((n : ℝ) / 4))) =
      -2 * (n : ℝ) * ε ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hn_pos.ne']; ring
  rw [hexp] at hup hlo
  have hsub : {ω | ε ≤ |sampleMeanPrefix (worObs x π) n ω - worPopMean x|} ⊆
      {ω | (n : ℝ) * ε ≤ (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x} ∪
      {ω | (n : ℝ) * ε ≤ -((∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sampleMeanPrefix_apply] at hω
    have hmul : (n : ℝ) * ε ≤
        |(∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x| := by
      have : |(∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x| =
          (n : ℝ) * |(∑ i ∈ Finset.range n, worObs x π i ω) / n - worPopMean x| := by
        rw [show (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x =
          (n : ℝ) * ((∑ i ∈ Finset.range n, worObs x π i ω) / n - worPopMean x) by
            field_simp [hn_pos.ne'], abs_mul, abs_of_pos hn_pos]
      rw [this]; exact mul_le_mul_of_nonneg_left hω hn_pos.le
    rcases le_abs.mp hmul with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have _ : IsProbabilityMeasure P := hπ.isProbabilityMeasure
  calc P.real {ω | ε ≤ |sampleMeanPrefix (worObs x π) n ω - worPopMean x|}
      ≤ P.real ({ω | (n : ℝ) * ε ≤
          (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x} ∪
        {ω | (n : ℝ) * ε ≤
          -((∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x)}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | (n : ℝ) * ε ≤
          (∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x} +
        P.real {ω | (n : ℝ) * ε ≤
          -((∑ i ∈ Finset.range n, worObs x π i ω) - (n : ℝ) * worPopMean x)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) + Real.exp (-2 * (n : ℝ) * ε ^ 2) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by ring

/-- Bardenet–Maillard (2015) Bernstein–Serfling half-width `w_n^(BM) / 2` (`fact:wor-bernstein`,
`newMain.tex:1689`). -/
noncomputable def worBernsteinHalfWidth (M n : ℕ) (σ α : ℝ) : ℝ :=
  σ * Real.sqrt (2 * (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) * Real.log (2 / α) / n) +
    (4 / 3 + Real.sqrt (((M : ℝ) / (n + 1) - 1) * (1 - (n : ℝ) / M))) * (Real.log (2 / α) / n)

lemma worBernsteinHalfWidth_def (M n : ℕ) (σ α : ℝ) :
    worBernsteinHalfWidth M n σ α =
      σ * Real.sqrt (2 * (1 - (n : ℝ) / M) * (1 + 1 / (n : ℝ)) * Real.log (2 / α) / n) +
        (4 / 3 + Real.sqrt (((M : ℝ) / (n + 1) - 1) * (1 - (n : ℝ) / M))) *
          (Real.log (2 / α) / n) := by rfl

/-- Bardenet–Maillard (2015) Bernstein–Serfling full width `w_n^(BM)` (`newMain.tex:1689`). -/
noncomputable def worBernsteinWidth (M n : ℕ) (σ α : ℝ) : ℝ :=
  2 * worBernsteinHalfWidth M n σ α

lemma worBernsteinWidth_def (M n : ℕ) (σ α : ℝ) :
    worBernsteinWidth M n σ α = 2 * worBernsteinHalfWidth M n σ α := by rfl

lemma worBernsteinWidth_nonneg {M n : ℕ} {σ α : ℝ} (hσ : 0 ≤ σ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ worBernsteinWidth M n σ α := by
  rw [worBernsteinWidth_def, worBernsteinHalfWidth_def]
  have hlog : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  positivity

/-- Bardenet–Maillard Bernstein–Serfling CI `[μ̂_n ± w_n^(BM) / 2]` (`newMain.tex:1688`). -/
noncomputable def worBernsteinCI {Ω : Type*} (X : ℕ → Ω → ℝ) (M n : ℕ) (σ α : ℝ)
    (ω : Ω) : Set ℝ :=
  Set.Icc (sampleMeanPrefix X n ω - worBernsteinHalfWidth M n σ α)
    (sampleMeanPrefix X n ω + worBernsteinHalfWidth M n σ α)

lemma worBernsteinCI_def {Ω : Type*} (X : ℕ → Ω → ℝ) (M n : ℕ) (σ α : ℝ) (ω : Ω) :
    worBernsteinCI X M n σ α ω =
      Set.Icc (sampleMeanPrefix X n ω - worBernsteinHalfWidth M n σ α)
        (sampleMeanPrefix X n ω + worBernsteinHalfWidth M n σ α) := by rfl

lemma ciWidth_worBernsteinCI {Ω : Type*} (X : ℕ → Ω → ℝ) {M n : ℕ} {σ α : ℝ} (hσ : 0 ≤ σ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ω : Ω) :
    ciWidth (worBernsteinCI X M n σ α ω) = worBernsteinWidth M n σ α := by
  have hnn : 0 ≤ worBernsteinHalfWidth M n σ α := by
    have := worBernsteinWidth_nonneg (M := M) (n := n) hσ hα0 hα1
    rw [worBernsteinWidth_def] at this; linarith
  rw [worBernsteinCI_def, worBernsteinWidth_def, ciWidth_Icc (by linarith)]; ring

/-- First-order limiting width of the Bardenet–Maillard Bernstein–Serfling CI (`newMain.tex:608`):
`√(n M) * worBernsteinWidth M (n M) σ α → 2 σ √(2 log(2/α) (1 - ρ))` as `M → ∞, n M / M → ρ`. -/
theorem worBernsteinWidth_tendsto {n : ℕ → ℕ} {ρ σ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    Tendsto (fun M : ℕ ↦ Real.sqrt (n M) * worBernsteinWidth M (n M) σ α) atTop
      (𝓝 (2 * σ * Real.sqrt (2 * Real.log (2 / α) * (1 - ρ)))) := by
  have hn_atTop : Tendsto (fun M : ℕ ↦ (n M : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_of_div_tendsto hρ0 hn_ratio)
  have hinv_n : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (n M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_atTop
  have hsqrt_n : Tendsto (fun M : ℕ ↦ Real.sqrt (n M)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn_atTop
  have h1 : Tendsto (fun M : ℕ ↦
      2 * σ * Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) * Real.log (2 / α)))
      atTop (𝓝 (2 * σ * Real.sqrt (2 * Real.log (2 / α) * (1 - ρ)))) := by
    have hinner : Tendsto (fun M : ℕ ↦
        2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) * Real.log (2 / α)) atTop
        (𝓝 (2 * Real.log (2 / α) * (1 - ρ))) := by
      have ha : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (n M : ℝ) / M) atTop (𝓝 (1 - ρ)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio
      have hb : Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / (n M : ℝ)) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_n
      have h := ((ha.const_mul 2).mul hb).mul_const (Real.log (2 / α))
      simpa only [one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).const_mul (2 * σ)
  have hM_div_n1 : Tendsto (fun M : ℕ ↦ (M : ℝ) / ((n M : ℝ) + 1)) atTop (𝓝 ρ⁻¹) := by
    have hden : Tendsto (fun M : ℕ ↦ ((n M : ℝ) + 1) / M) atTop (𝓝 ρ) := by
      have h := hn_ratio.add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
        tendsto_natCast_atTop_atTop)
      rw [add_zero] at h; exact h.congr fun M ↦ by ring
    have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden hρ0.ne'
    rw [one_div] at hinv
    refine hinv.congr' (eventually_atTop.mpr ⟨1, fun M hM ↦ ?_⟩)
    dsimp only [Pi.div_apply]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n M : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hM0, hn1]
  have h2 : Tendsto (fun M : ℕ ↦
      2 * (4 / 3 + Real.sqrt (((M : ℝ) / ((n M : ℝ) + 1) - 1) * (1 - (n M : ℝ) / M))) *
        (Real.log (2 / α) / Real.sqrt (n M))) atTop (𝓝 0) := by
    have hcoeff : Tendsto (fun M : ℕ ↦
        2 * (4 / 3 + Real.sqrt (((M : ℝ) / ((n M : ℝ) + 1) - 1) * (1 - (n M : ℝ) / M)))) atTop
        (𝓝 (2 * (4 / 3 + Real.sqrt ((ρ⁻¹ - 1) * (1 - ρ))))) :=
      (((Real.continuous_sqrt.continuousAt.tendsto.comp
        ((hM_div_n1.sub_const 1).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio))).const_add
        (4 / 3)).const_mul 2)
    have htail : Tendsto (fun M : ℕ ↦ Real.log (2 / α) / Real.sqrt (n M)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_n
    simpa only [mul_zero] using hcoeff.mul htail
  have htot := h1.add h2
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hn_atTop.eventually (eventually_gt_atTop 0),
    hn_ratio.eventually (Iio_mem_nhds hρ1)] with M hnpos _
  have hsqn : Real.sqrt (n M) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
  have hprod : Real.sqrt (n M) *
      Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) * Real.log (2 / α) / (n M : ℝ)) =
      Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) * Real.log (2 / α)) := by
    rw [← Real.sqrt_mul hnpos.le, mul_div_cancel₀ _ hnpos.ne']
  have hdiv : Real.sqrt (n M) * (Real.log (2 / α) / (n M : ℝ)) =
      Real.log (2 / α) / Real.sqrt (n M) := by
    rw [eq_div_iff hsqn, mul_comm (Real.sqrt (n M)), mul_assoc,
      Real.mul_self_sqrt hnpos.le, div_mul_cancel₀ _ hnpos.ne']
  rw [worBernsteinWidth_def, worBernsteinHalfWidth_def]
  calc 2 * σ * Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) * Real.log (2 / α)) +
        2 * (4 / 3 + Real.sqrt (((M : ℝ) / ((n M : ℝ) + 1) - 1) * (1 - (n M : ℝ) / M))) *
          (Real.log (2 / α) / Real.sqrt (n M))
      = 2 * σ * (Real.sqrt (n M) *
          Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) *
            Real.log (2 / α) / (n M : ℝ))) +
        2 * (4 / 3 + Real.sqrt (((M : ℝ) / ((n M : ℝ) + 1) - 1) * (1 - (n M : ℝ) / M))) *
          (Real.sqrt (n M) * (Real.log (2 / α) / (n M : ℝ))) := by rw [hprod, hdiv]
    _ = Real.sqrt (n M) * (2 * (σ *
          Real.sqrt (2 * (1 - (n M : ℝ) / M) * (1 + 1 / (n M : ℝ)) *
            Real.log (2 / α) / (n M : ℝ)) +
          (4 / 3 + Real.sqrt (((M : ℝ) / ((n M : ℝ) + 1) - 1) * (1 - (n M : ℝ) / M))) *
            (Real.log (2 / α) / (n M : ℝ)))) := by ring

/-- **Remark at `ρ = 1/2` (`newMain.tex:607–609`)**: at `ρ = 1/2`, the Bardenet–Maillard
Bernstein–Serfling limiting width strictly beats the WoR PrPl-EB limiting width because
`√(1/2) < 1 / (2 log 2)`. -/
theorem remark_wor_bernstein_lt_prpl_half {σ α : ℝ} (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    2 * σ * Real.sqrt (2 * Real.log (2 / α) * (1 - 1 / 2)) <
      2 * σ * Real.sqrt (2 * Real.log (2 / α)) * ((1 / 2 : ℝ) / (-Real.log (1 - 1 / 2))) := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hcmp : Real.sqrt (1 / 2 : ℝ) < 1 / (2 * Real.log 2) := by
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, lt_div_iff₀ (by positivity)]
    nlinarith
  have hneg : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hscale : 0 < 2 * σ * Real.sqrt (2 * Real.log (2 / α)) := by positivity
  rw [h12, hneg, Real.sqrt_mul (by positivity), ← mul_assoc]
  rw [show (1 / 2 : ℝ) / Real.log 2 = 1 / (2 * Real.log 2) by ring]
  exact mul_lt_mul_of_pos_left hcmp hscale

/-! ### 3. High-probability concentration events (`lemma:eb-cs-width-1`, `lemma:eb-cs-width-2`) -/

/-- Empirical-mean concentration event `ℰ_{n,1}` (`lemma:eb-cs-width-1`, `newMain.tex:1744`). -/
def worEventE1 {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    (n : ℕ) : Set Ω :=
  {ω | ∀ t ∈ Finset.Icc 1 n,
    |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤ Real.sqrt (2 * Real.log n / t)}

lemma worEventE1_def {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M)) (n : ℕ) :
    worEventE1 x π n = {ω | ∀ t ∈ Finset.Icc 1 n,
      |sampleMeanPrefix (worObs x π) t ω - worPopMean x| ≤ Real.sqrt (2 * Real.log n / t)} := by
  rfl

/-- Predictable-variance concentration event `ℰ_{n,2}` (`lemma:eb-cs-width-1`,
`newMain.tex:1744`). -/
def worEventE2 {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    (n : ℕ) : Set Ω :=
  {ω | ∀ t ∈ Finset.Icc 1 n,
    |predVar (worObs x π) t ω - worPopVar x| ≤ 17 * Real.sqrt (Real.log n / t)}

lemma worEventE2_def {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M)) (n : ℕ) :
    worEventE2 x π n = {ω | ∀ t ∈ Finset.Icc 1 n,
      |predVar (worObs x π) t ω - worPopVar x| ≤ 17 * Real.sqrt (Real.log n / t)} := by rfl

/-- Joint concentration event `ℰ_n = ℰ_{n,1} ∩ ℰ_{n,2}` (`lemma:eb-cs-width-1`,
`newMain.tex:1746`). -/
def worEventE {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M))
    (n : ℕ) : Set Ω :=
  worEventE1 x π n ∩ worEventE2 x π n

lemma worEventE_def {Ω : Type*} {M : ℕ} (x : Fin M → ℝ) (π : Ω → Equiv.Perm (Fin M)) (n : ℕ) :
    worEventE x π n = worEventE1 x π n ∩ worEventE2 x π n := by rfl

lemma sum_inv_sqrt_Ico_le (t : ℕ) :
    ∑ i ∈ Finset.Ico 1 t, (1 : ℝ) / Real.sqrt i ≤ 2 * Real.sqrt t := by
  have hind : ∀ m : ℕ, ∑ j ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / Real.sqrt j ≤ 2 * Real.sqrt m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : (2 * Real.sqrt k * Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
          (2 * (k : ℝ) + 1) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity)]
        push_cast; nlinarith
      have hprod := (abs_le_of_sq_le_sq' hsq (by positivity)).2
      have hdiv := div_le_div_of_nonneg_right (by push_cast at hprod ⊢; linarith :
        2 * Real.sqrt k * Real.sqrt ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ)) hk1.le
      rw [add_div, mul_div_cancel_right₀ _ hk1.ne', show 2 * ((k + 1 : ℕ) : ℝ) /
        Real.sqrt ((k + 1 : ℕ) : ℝ) = 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) by
          rw [div_eq_iff hk1.ne', mul_assoc, Real.mul_self_sqrt (by positivity)]] at hdiv
      rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      linarith [ih]
  rcases t with _ | m
  · simp
  · exact (hind m).trans (by gcongr; exact_mod_cast m.le_succ)

private lemma predVar_sub_worPopVar_bound {Ω : Type*} {M n t : ℕ} (hn2 : 2 ≤ n) (hnM : n ≤ M)
    (ht1 : 1 ≤ t) (htn : t ≤ n) {x : Fin M → ℝ} (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} {ω : Ω}
    (hmean : ∀ s ∈ Finset.Icc 1 n,
      |sampleMeanPrefix (worObs x π) s ω - worPopMean x| ≤ Real.sqrt (2 * Real.log n / s))
    (hsq : |(∑ i ∈ Finset.range t, (worObs x π i ω - worPopMean x) ^ 2) / t - worPopVar x| ≤
      Real.sqrt (2 * Real.log n / t)) :
    |predVar (worObs x π) t ω - worPopVar x| ≤ 17 * Real.sqrt (Real.log n / t) := by
  set X := worObs x π
  set μ := worPopMean x
  have hM1 : 1 ≤ M := by omega
  have hμ01 : μ ∈ Set.Icc (0 : ℝ) 1 := worPopMean_mem_Icc hM1 hx
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hlog2 : (1 / 4 : ℝ) < Real.log n := by
    have hle : Real.log 2 ≤ Real.log n := Real.log_le_log two_pos (Nat.cast_le.mpr hn2)
    linarith [Real.log_two_gt_d9]
  have hlog_nn : 0 ≤ Real.log n := by linarith
  have hinv_t : (1 : ℝ) / t ≤ 2 * Real.sqrt (Real.log n / t) := by
    have hsqt : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr ht1)
    have hsqlog : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log n) := Real.le_sqrt_of_sq_le (by linarith)
    have hle_t : Real.sqrt t ≤ t := by nlinarith [Real.sq_sqrt ht_pos.le, hsqt]
    rw [Real.sqrt_div hlog_nn]
    have h1 : (1 : ℝ) / t ≤ 1 / Real.sqrt t :=
      div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr ht_pos) hle_t
    have h2 : (1 : ℝ) / Real.sqrt t ≤ 2 * (Real.sqrt (Real.log n) / Real.sqrt t) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg t)
    exact h1.trans h2
  set S_sq : ℝ := (∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) / t - worPopVar x
  set S_cr : ℝ := (∑ i ∈ Finset.range t,
    (2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω) + (μ - sampleMeanPrefix X i ω) ^ 2)) / t
  have hdecomp : predVar X t ω - worPopVar x = S_sq + (1 / 4 : ℝ) / t + S_cr := by
    rw [predVar_def, ite_eq_right_iff.mpr (by omega)]
    have hexp : ∑ i ∈ Finset.range t, (X i ω - sampleMeanPrefix X i ω) ^ 2 =
        (∑ i ∈ Finset.range t, (X i ω - μ) ^ 2) +
          ∑ i ∈ Finset.range t, (2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω) +
            (μ - sampleMeanPrefix X i ω) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp [S_sq, S_cr]; rw [hexp]; ring
  have hcross_term : ∀ i ∈ Finset.range t,
      |2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω) + (μ - sampleMeanPrefix X i ω) ^ 2| ≤
        3 * |sampleMeanPrefix X i ω - μ| := fun i _ ↦ by
    have hXi : X i ω ∈ Set.Icc (0 : ℝ) 1 := worObs_mem_Icc hx π i ω
    have hmi : sampleMeanPrefix X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      sampleMeanPrefix_mem_Icc (fun j ↦ worObs_mem_Icc hx π j ω) i
    have h1 : |X i ω - μ| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hXi.1, hμ01.2], by linarith [hXi.2, hμ01.1]⟩
    have h2 : |μ - sampleMeanPrefix X i ω| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hmi.2, hμ01.1], by linarith [hmi.1, hμ01.2]⟩
    calc |2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω) + (μ - sampleMeanPrefix X i ω) ^ 2|
        ≤ |2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω)| + |(μ - sampleMeanPrefix X i ω) ^ 2| :=
          abs_add_le _ _
      _ = 2 * |X i ω - μ| * |μ - sampleMeanPrefix X i ω| + |μ - sampleMeanPrefix X i ω| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      _ ≤ 2 * 1 * |μ - sampleMeanPrefix X i ω| + 1 * |μ - sampleMeanPrefix X i ω| := by
          nlinarith [abs_nonneg (μ - sampleMeanPrefix X i ω)]
      _ = 3 * |sampleMeanPrefix X i ω - μ| := by rw [abs_sub_comm]; ring
  have hsum_abs : ∑ i ∈ Finset.range t, |sampleMeanPrefix X i ω - μ| ≤
      1 + 2 * Real.sqrt (2 * Real.log n) * Real.sqrt t := by
    have hsplit : Finset.range t = insert 0 (Finset.Ico 1 t) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : |sampleMeanPrefix X 0 ω - μ| ≤ 1 := by
      rw [sampleMeanPrefix_zero, zero_sub, abs_neg, abs_of_nonneg hμ01.1]; exact hμ01.2
    have hIco : ∑ i ∈ Finset.Ico 1 t, |sampleMeanPrefix X i ω - μ| ≤
        Real.sqrt (2 * Real.log n) * ∑ i ∈ Finset.Ico 1 t, (1 : ℝ) / Real.sqrt i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem : i ∈ Finset.Icc 1 n := by
        simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_Icc]; omega
      calc |sampleMeanPrefix X i ω - μ|
          ≤ Real.sqrt (2 * Real.log n / i) := hmean i hi_mem
        _ = Real.sqrt (2 * Real.log n) * ((1 : ℝ) / Real.sqrt i) := by
            rw [Real.sqrt_div (by positivity)]; ring
    nlinarith [sum_inv_sqrt_Ico_le t, Real.sqrt_nonneg (2 * Real.log n)]
  have hcross_div : |S_cr| ≤ 3 / t + 6 * Real.sqrt 2 * Real.sqrt (Real.log n / t) := by
    dsimp [S_cr]; rw [abs_div, abs_of_pos ht_pos]
    calc |∑ i ∈ Finset.range t, (2 * (X i ω - μ) * (μ - sampleMeanPrefix X i ω) +
            (μ - sampleMeanPrefix X i ω) ^ 2)| / t
        ≤ (∑ i ∈ Finset.range t, 3 * |sampleMeanPrefix X i ω - μ|) / t :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum hcross_term)) ht_pos.le
      _ = 3 * (∑ i ∈ Finset.range t, |sampleMeanPrefix X i ω - μ|) / t := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * (1 + 2 * Real.sqrt (2 * Real.log n) * Real.sqrt t) / t :=
          div_le_div_of_nonneg_right (by linarith) ht_pos.le
      _ = 3 / t + 6 * Real.sqrt 2 * Real.sqrt (Real.log n / t) := by
          rw [Real.sqrt_mul two_pos.le, Real.sqrt_div hlog_nn]
          have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          field_simp [ht_pos.ne', hsqt_ne]
          have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
          calc 3 * Real.sqrt t * (1 + 2 * Real.sqrt 2 * Real.sqrt (Real.log n) * Real.sqrt t)
              = 3 * Real.sqrt t + Real.sqrt 2 * Real.sqrt (Real.log n) *
                  (Real.sqrt t * Real.sqrt t) * 6 := by ring
            _ = 3 * Real.sqrt t + Real.sqrt 2 * Real.sqrt (Real.log n) * t * 6 := by rw [hst]
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_eq : Real.sqrt (2 * Real.log n / t) = Real.sqrt 2 * Real.sqrt (Real.log n / t) := by
    rw [mul_div_assoc, Real.sqrt_mul two_pos.le]
  rw [hdecomp]
  have habs_tri : |S_sq + (1 / 4 : ℝ) / t + S_cr| ≤ |S_sq| + (1 / 4 : ℝ) / t + |S_cr| := by
    have h1 := abs_add_le (S_sq + (1 / 4 : ℝ) / t) S_cr
    have h2 := abs_add_le S_sq ((1 / 4 : ℝ) / t)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (1 / 4 : ℝ) / t)] at h2
    linarith
  have hsq_bd : |S_sq| ≤ Real.sqrt 2 * Real.sqrt (Real.log n / t) := hsq_eq ▸ hsq
  have h14 : (1 / 4 : ℝ) / t + 3 / t = (13 / 4 : ℝ) * (1 / t) := by ring
  nlinarith [habs_tri, hsq_bd, hcross_div, hinv_t, hsq2, h14, Real.sqrt_nonneg (Real.log n / t)]

/-- **Lemma `lemma:eb-cs-width-1` (`newMain.tex:1740–1752`)**: for any fixed `1 ≤ n ≤ M`, the joint
concentration event `worEventE x π n` fails with probability at most `2 / n²`. -/
theorem lemma_eb_cs_width_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {x : Fin M → ℝ}
    (hx : ∀ k : Fin M, x k ∈ Set.Icc (0 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin M)} (hπ : IsUniformFintype π P) :
    P.real (worEventE x π n)ᶜ ≤ 2 / (n : ℝ) ^ 2 := by
  have _ : IsProbabilityMeasure P := hπ.isProbabilityMeasure
  by_cases hn2 : 2 ≤ n
  · set μ := worPopMean x
    set y : Fin M → ℝ := fun k ↦ (x k - μ) ^ 2
    have hM1 : 1 ≤ M := hn1.trans hnM
    have hμ01 : μ ∈ Set.Icc (0 : ℝ) 1 := worPopMean_mem_Icc hM1 hx
    have hy : ∀ k : Fin M, y k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨sq_nonneg _, by nlinarith [(hx k).1, (hx k).2, hμ01.1, hμ01.2]⟩
    have hy_mean : worPopMean y = worPopVar x := rfl
    set A : ℕ → Set Ω := fun t ↦
      {ω | Real.sqrt (2 * Real.log n / t) ≤ |sampleMeanPrefix (worObs x π) t ω - μ|}
    set B : ℕ → Set Ω := fun t ↦
      {ω | Real.sqrt (2 * Real.log n / t) ≤ |sampleMeanPrefix (worObs y π) t ω - worPopMean y|}
    have hsub : (worEventE x π n)ᶜ ⊆
        (⋃ t ∈ Finset.Icc 1 n, A t) ∪ (⋃ t ∈ Finset.Icc 1 n, B t) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, A, B,
        Set.mem_ofPred_eq, not_le] at hnot
      apply hω
      refine ⟨fun t ht ↦ (hnot.1 t ht).le, fun t ht ↦ ?_⟩
      have hts := Finset.mem_Icc.mp ht
      have hsq_eq : sampleMeanPrefix (worObs y π) t ω =
          (∑ i ∈ Finset.range t, (worObs x π i ω - μ) ^ 2) / t := by
        rw [sampleMeanPrefix_apply]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < M := (Finset.mem_range.mp hi).trans_le (hts.2.trans hnM)
        simp [worObs, hi_lt, y]
      have hB : |(∑ i ∈ Finset.range t, (worObs x π i ω - μ) ^ 2) / t - worPopVar x| ≤
          Real.sqrt (2 * Real.log n / t) := by
        rw [← hsq_eq, ← hy_mean]; exact (hnot.2 t ht).le
      exact predVar_sub_worPopVar_bound hn2 hnM hts.1 hts.2 hx
        (fun s hs ↦ (hnot.1 s hs).le) hB
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hbound_exp : ∀ t ∈ Finset.Icc 1 n,
        2 * Real.exp (-2 * (t : ℝ) * (Real.sqrt (2 * Real.log n / t)) ^ 2) = 2 / (n : ℝ) ^ 4 := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1
      rw [Real.sq_sqrt (by positivity)]
      have hexp : -2 * (t : ℝ) * (2 * Real.log n / t) = Real.log (((n : ℝ) ^ 4)⁻¹) := by
        rw [Real.log_inv, Real.log_pow]; field_simp [ht_pos.ne']; ring
      rw [hexp, Real.exp_log (by positivity), div_eq_mul_inv]
    have hA_le : ∀ t ∈ Finset.Icc 1 n, P.real (A t) ≤ 2 / (n : ℝ) ^ 4 := fun t ht ↦ by
      have hts := Finset.mem_Icc.mp ht
      exact (fact_wor_hoeffding_1 hts.1 (hts.2.trans hnM) hx hπ (Real.sqrt_nonneg _)).trans_eq
        (hbound_exp t ht)
    have hB_le : ∀ t ∈ Finset.Icc 1 n, P.real (B t) ≤ 2 / (n : ℝ) ^ 4 := fun t ht ↦ by
      have hts := Finset.mem_Icc.mp ht
      exact (fact_wor_hoeffding_1 hts.1 (hts.2.trans hnM) hy hπ (Real.sqrt_nonneg _)).trans_eq
        (hbound_exp t ht)
    calc P.real (worEventE x π n)ᶜ
        ≤ P.real ((⋃ t ∈ Finset.Icc 1 n, A t) ∪ (⋃ t ∈ Finset.Icc 1 n, B t)) :=
          measureReal_mono hsub
      _ ≤ P.real (⋃ t ∈ Finset.Icc 1 n, A t) + P.real (⋃ t ∈ Finset.Icc 1 n, B t) :=
          measureReal_union_le _ _
      _ ≤ (∑ t ∈ Finset.Icc 1 n, P.real (A t)) + (∑ t ∈ Finset.Icc 1 n, P.real (B t)) :=
          add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ _t ∈ Finset.Icc 1 n, (2 / (n : ℝ) ^ 4)) +
          (∑ _t ∈ Finset.Icc 1 n, (2 / (n : ℝ) ^ 4)) :=
          add_le_add (Finset.sum_le_sum hA_le) (Finset.sum_le_sum hB_le)
      _ = 4 / (n : ℝ) ^ 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
          field_simp [hn_pos.ne']; ring
      _ ≤ 2 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hn2' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn2
          nlinarith [sq_pos_of_pos hn_pos]
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    calc P.real (worEventE x π 1)ᶜ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ 2 / ((1 : ℕ) : ℝ) ^ 2 := by norm_num

lemma tendsto_log_pow_div_nat (p : ℕ) :
    Tendsto (fun k : ℕ ↦ (Real.log k) ^ p / k) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 p one_ne_zero
  simp only [one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_sqrt_log_div_nat :
    Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log k / k)) atTop (𝓝 0) := by
  have h1 := tendsto_log_pow_div_nat 1
  simp only [pow_one] at h1
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h1

/-- **Lemma `lemma:eb-cs-width-2` (`newMain.tex:1755–1763`)**: for any sample-size schedule `n M`
with `n M / M → ρ > 0` and eventually `1 ≤ n M ≤ M`, Borel–Cantelli yields
`P(ℰ_{n(M)}^c i.o.) = 0`, and hence `|V_{n(M)} - σ_M²| → 0` and `|μ̂_{n(M)} - μ_M| → 0` a.s. -/
theorem lemma_eb_cs_width_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : (M : ℕ) → Fin M → ℝ}
    (hx : ∀ M i, x M i ∈ Set.Icc (0 : ℝ) 1)
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} (hπ : ∀ M, 1 ≤ M → IsUniformFintype (π M) P)
    {n : ℕ → ℕ} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hn_le : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M ≤ M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    P (Filter.limsup (fun M : ℕ ↦ (worEventE (x M) (π M) (n M))ᶜ) atTop) = 0 ∧
      (∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun M : ℕ ↦
          |predVar (worObs (x M) (π M)) (n M) ω - worPopVar (x M)|) atTop (𝓝 0) ∧
        Tendsto (fun M : ℕ ↦
          |sampleMeanPrefix (worObs (x M) (π M)) (n M) ω - worPopMean (x M)|) atTop (𝓝 0)) := by
  have hev_lb : ∀ᶠ M : ℕ in atTop, ρ / 2 ≤ (n M : ℝ) / M :=
    hn_ratio.eventually (Ici_mem_nhds (half_lt_self hρ0))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hn_le.and hev_lb)
  have hsum : Summable (fun M : ℕ ↦ P.real (worEventE (x M) (π M) (n M))ᶜ) := by
    rw [← summable_nat_add_iff (max M₀ 1)]
    refine (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
      (add_left_injective (max M₀ 1))).mul_left (8 / ρ ^ 2)).of_nonneg_of_le
      (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
    set M := k + max M₀ 1
    have hM_ge : M₀ ≤ M := (le_max_left _ _).trans (Nat.le_add_left _ _)
    have hM1 : 1 ≤ M := (le_max_right _ _).trans (Nat.le_add_left _ _)
    obtain ⟨⟨hn1, hnM⟩, hlb⟩ := hM₀ M hM_ge
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hn_lb : (ρ / 2) * M ≤ n M := (le_div_iff₀ hM_pos).mp hlb
    have hle := lemma_eb_cs_width_1 hn1 hnM (hx M) (hπ M hM1)
    refine hle.trans ?_
    have hsq_lb : (ρ / 2) ^ 2 * (M : ℝ) ^ 2 ≤ (n M : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn_lb 2
    have : 2 / (n M : ℝ) ^ 2 ≤ 2 / ((ρ / 2) ^ 2 * (M : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left zero_le_two (by positivity) hsq_lb
    refine this.trans_eq ?_
    simp only [Function.comp_apply]; field_simp [hρ0.ne', hM_pos.ne']; ring
  obtain ⟨hbc0, hbc_ae⟩ := borel_cantelli_first P hsum
  have hae_E : ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M) := by
    filter_upwards [hbc_ae] with ω hω
    simpa only [Set.mem_compl_iff, not_not] using hω
  have hn_atTop : Tendsto n atTop atTop := tendsto_nat_of_div_tendsto hρ0 hn_ratio
  have hsqrt_n : Tendsto (fun M : ℕ ↦ Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) :=
    tendsto_sqrt_log_div_nat.comp hn_atTop
  refine ⟨hbc0, hae_E, ?_⟩
  filter_upwards [hae_E] with ω hω
  refine ⟨?_, ?_⟩
  · have h17 : Tendsto (fun M : ℕ ↦ 17 * Real.sqrt (Real.log (n M) / n M)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt_n.const_mul (17 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h17
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hω, hn_le] with M hEM ⟨hn1, _⟩
    exact hEM.2 (n M) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  · have hsqrt2 : Tendsto (fun M : ℕ ↦ Real.sqrt (2 * Real.log (n M) / n M)) atTop (𝓝 0) := by
      have h := hsqrt_n.const_mul (Real.sqrt 2)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [hn_le] with M ⟨hn1, _⟩
      have hlog : 0 ≤ Real.log (n M) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
      rw [mul_div_assoc, Real.sqrt_mul two_pos.le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hω, hn_le] with M hEM ⟨hn1, _⟩
    exact hEM.1 (n M) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)

/-! ### 4. Uniform small-`t` cutoff, numerator limit (`lemma:eb-cs-width-3`), and harmonic tail -/

lemma psiE_sub_sq_div_eight_nonneg_wor {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    lam ^ 2 / 8 ≤ psiE lam := by
  let h : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) lam, HasDerivAt h (t ^ 2 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ((Set.mem_Icc.mp ht).2.trans_lt h1).ne'
    refine (((((hasDerivAt_id t).const_sub (1 : ℝ)).log ht1).neg.fun_sub
      (hasDerivAt_id t)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ht1]; ring
  have hmono : MonotoneOn h (Set.Icc 0 lam) := monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact div_nonneg (sq_nonneg _) (sub_pos.mpr ((Set.mem_Ioo.mp ht).2.trans h1)).le
  have hnn : 0 ≤ h lam := (show h 0 = 0 by simp [h]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [h] at hnn; rw [psiE_def]; linarith

lemma psiE_sub_sq_div_eight_le_wor {lam c : ℝ} (h0 : 0 ≤ lam) (hc_le : lam ≤ c)
    (hc1 : c < 1) : psiE lam - lam ^ 2 / 8 ≤ lam ^ 3 / (12 * (1 - c)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 3 / (3 * (1 - c)) - (-Real.log (1 - t) - t - t ^ 2 / 2)
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) lam,
      HasDerivAt g (t ^ 2 / (1 - c) - t ^ 2 / (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (((Set.mem_Icc.mp ht).2.trans hc_le).trans_lt hc1).ne'
    refine (((hasDerivAt_pow 3 t).div_const (3 * (1 - c))).congr_deriv
      (by field_simp [hc1_pos.ne']; ring)).fun_sub
      ((((((hasDerivAt_id t).const_sub (1 : ℝ)).log ht1).neg.fun_sub
        (hasDerivAt_id t)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [ht1]; ring))
  have hmono : MonotoneOn g (Set.Icc 0 lam) := monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonneg]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hc1_pos
        (by linarith [(Set.mem_Ioo.mp ht).2, hc_le])
  have hglam : 0 ≤ g lam := (show g 0 = 0 by simp [g]) ▸ hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [g] at hglam; rw [psiE_def]
  have h4 : (lam ^ 3 / (3 * (1 - c))) / 4 = lam ^ 3 / (12 * (1 - c)) := by
    field_simp [hc1_pos.ne']; ring
  linarith [h4]

lemma abs_inv_sqrt_sub_inv_sqrt_le {a b δ : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    |(Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹| ≤ |a - b| / (2 * δ * Real.sqrt δ) := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hb0 : 0 < b := hδ.trans_le hb
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) :=
    mul_pos (mul_pos hsa hsb) (add_pos hsa hsb)
  have hid : (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have hsum_ne : Real.sqrt a + Real.sqrt b ≠ 0 := (add_pos hsa hsb).ne'
    field_simp [hsa.ne', hsb.ne', hsum_ne]
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]
  rw [hid, abs_div, abs_sub_comm, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left (abs_nonneg (a - b)) (by positivity) ?_
  have h1 : Real.sqrt δ ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have h2 : Real.sqrt δ ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have h3 : δ ≤ Real.sqrt a * Real.sqrt b := by
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul h1 h2 hsd.le hsa.le
  nlinarith

/-- Cutoff index `t₀(σ, n) = max 1 ⌈(68 / σ²)² log n⌉₊` separating the small-`t` transient from the
concentrated regime `V_t ∈ [σ²/2, 3σ²/2]`. -/
noncomputable def worCutoff (σ : ℝ) (n : ℕ) : ℕ :=
  max 1 ⌈(68 / σ ^ 2) ^ 2 * Real.log n⌉₊

lemma worCutoff_def (σ : ℝ) (n : ℕ) :
    worCutoff σ n = max 1 ⌈(68 / σ ^ 2) ^ 2 * Real.log n⌉₊ := by rfl

lemma one_le_worCutoff (σ : ℝ) (n : ℕ) : 1 ≤ worCutoff σ n := le_max_left _ _

lemma worCutoff_le_bound {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn2 : 2 ≤ n) :
    (worCutoff σ n : ℝ) ≤ (68 / σ ^ 2) ^ 2 * Real.log n + 1 := by
  rw [worCutoff_def]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hce : (⌈(68 / σ ^ 2) ^ 2 * Real.log n⌉₊ : ℝ) < (68 / σ ^ 2) ^ 2 * Real.log n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rcases max_cases 1 ⌈(68 / σ ^ 2) ^ 2 * Real.log n⌉₊ with ⟨h1, _⟩ | ⟨h2, _⟩
  · rw [h1]; push_cast; linarith [show (0 : ℝ) ≤ (68 / σ ^ 2) ^ 2 * Real.log n by positivity]
  · rw [h2]; exact hce.le

lemma tendsto_worCutoff_sq_div {n : ℕ → ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hn_atTop : Tendsto n atTop atTop) :
    Tendsto (fun M : ℕ ↦ ((worCutoff σ (n M) : ℝ) ^ 2) / n M) atTop (𝓝 0) := by
  set C₀ : ℝ := (68 / σ ^ 2) ^ 2
  have hlog2 : Tendsto (fun M : ℕ ↦ (Real.log (n M)) ^ 2 / n M) atTop (𝓝 0) :=
    (tendsto_log_pow_div_nat 2).comp hn_atTop
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / n M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_atTop)
  have hup : Tendsto (fun M : ℕ ↦
      (2 * C₀ ^ 2 * (Real.log (n M)) ^ 2 + 2) / n M) atTop (𝓝 0) := by
    have h := (hlog2.const_mul (2 * C₀ ^ 2)).add (hinv.const_mul 2)
    simp only [mul_zero, add_zero] at h
    exact h.congr fun M ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hn_atTop.eventually (eventually_ge_atTop 2)] with M hn2
  have hle := worCutoff_le_bound hσ hn2
  have hsq : (worCutoff σ (n M) : ℝ) ^ 2 ≤ 2 * C₀ ^ 2 * (Real.log (n M)) ^ 2 + 2 := by
    have h1 : (worCutoff σ (n M) : ℝ) ^ 2 ≤ (C₀ * Real.log (n M) + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    nlinarith [sq_nonneg (C₀ * Real.log (n M) - 1)]
  exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)

lemma tendsto_worCutoff_div {n : ℕ → ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hn_atTop : Tendsto n atTop atTop) :
    Tendsto (fun M : ℕ ↦ (worCutoff σ (n M) : ℝ) / n M) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_worCutoff_sq_div hσ hn_atTop) (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hn_atTop.eventually (eventually_ge_atTop 1)] with M _
  have h1 : (1 : ℝ) ≤ worCutoff σ (n M) := Nat.one_le_cast.mpr (one_le_worCutoff σ (n M))
  exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)

lemma predVar_mem_of_ge_worCutoff {Ω : Type*} {M n t : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x : Fin M → ℝ} {π : Ω → Equiv.Perm (Fin M)} {ω : Ω}
    (hE : ω ∈ worEventE x π n) (hvar_lo : 3 * σ ^ 2 / 4 ≤ worPopVar x)
    (hvar_hi : worPopVar x ≤ 5 * σ ^ 2 / 4) (ht_ge : worCutoff σ n ≤ t) (ht_le : t ≤ n) :
    σ ^ 2 / 2 ≤ predVar (worObs x π) t ω ∧ predVar (worObs x π) t ω ≤ 3 * σ ^ 2 / 2 := by
  have ht1 : 1 ≤ t := (one_le_worCutoff σ n).trans ht_ge
  have hE2 := hE.2 t (Finset.mem_Icc.mpr ⟨ht1, ht_le⟩)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  have hce_le : (68 / σ ^ 2) ^ 2 * Real.log n ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht_ge))
  have hlog_div : Real.log n / t ≤ (σ ^ 2 / 68) ^ 2 := by
    rw [div_le_iff₀ ht_pos]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    have hmul : (σ ^ 2 / 68) ^ 2 * ((68 / σ ^ 2) ^ 2 * Real.log n) = Real.log n := by
      field_simp [hσ2.ne']
    have hle := mul_le_mul_of_nonneg_left hce_le (sq_nonneg (σ ^ 2 / 68))
    linarith
  have hrad : 17 * Real.sqrt (Real.log n / t) ≤ σ ^ 2 / 4 := by
    have hsq : Real.sqrt (Real.log n / t) ≤ σ ^ 2 / 68 :=
      (Real.sqrt_le_sqrt hlog_div).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  have habs := abs_sub_le_iff.mp (hE2.trans hrad)
  constructor <;> linarith

lemma inv_predVar_le_of_lt_worCutoff {Ω : Type*} (X : ℕ → Ω → ℝ) {σ : ℝ} {n i : ℕ}
    (hi : i < worCutoff σ n) (ω : Ω) :
    (predVar X i ω)⁻¹ ≤ 4 * (worCutoff σ n : ℝ) := by
  have ht₀1 : 1 ≤ worCutoff σ n := one_le_worCutoff σ n
  rcases i.eq_zero_or_pos with rfl | hi1
  · rw [predVar_zero]; have h1 : (1 : ℝ) ≤ worCutoff σ n := Nat.one_le_cast.mpr ht₀1; norm_num
    linarith
  · rw [inv_le_comm₀ (predVar_pos X i ω) (by positivity)]
    have hle := one_div_four_mul_le_predVar X hi1 ω
    calc (4 * (worCutoff σ n : ℝ))⁻¹ = 1 / (4 * (worCutoff σ n : ℝ)) := (one_div _).symm
      _ ≤ 1 / (4 * (i : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (by norm_num))
      _ ≤ predVar X i ω := hle

/-- Deterministic uniform bet decay: if `ω ∈ worEventE (x M) (π M) (n M)` eventually and
`worPopVar (x M) → σ² > 0` with `n M → ∞`, then for every `c > 0`, eventually
`∀ t < n M, prplBet (worObs (x M) (π M)) α (n M) t ω ≤ c`. -/
lemma wor_eventually_prplBet_le {Ω : Type*} {x : (M : ℕ) → Fin M → ℝ}
    {π : (M : ℕ) → Ω → Equiv.Perm (Fin M)} {n : ℕ → ℕ} {σ α c : ℝ}
    (hσ : 0 < σ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 < c)
    (hvar : Tendsto (fun M : ℕ ↦ worPopVar (x M)) atTop (𝓝 (σ ^ 2)))
    (hn_atTop : Tendsto n atTop atTop) {ω : Ω}
    (hE_ev : ∀ᶠ M : ℕ in atTop, ω ∈ worEventE (x M) (π M) (n M)) :
    ∀ᶠ M : ℕ in atTop, ∀ t < n M, prplBet (worObs (x M) (π M)) α (n M) t ω ≤ c := by
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hL : 0 < 2 * Real.log (2 / α) := mul_pos two_pos hlog_pos
  have hvar_ev : ∀ᶠ M : ℕ in atTop,
      3 * σ ^ 2 / 4 ≤ worPopVar (x M) ∧ worPopVar (x M) ≤ 5 * σ ^ 2 / 4 :=
    hvar.eventually (Icc_mem_nhds (by nlinarith) (by nlinarith))
  have hsmall_ev : ∀ᶠ M : ℕ in atTop,
      8 * Real.log (2 / α) * ((worCutoff σ (n M) : ℝ) / n M) ≤ c ^ 2 :=
    ((tendsto_worCutoff_div hσ hn_atTop).const_mul (8 * Real.log (2 / α))).eventually
      (by rw [mul_zero]; exact Iic_mem_nhds (sq_pos_of_pos hc))
  have hlarge_ev : ∀ᶠ M : ℕ in atTop, 4 * Real.log (2 / α) / (σ ^ 2 * n M) ≤ c ^ 2 := by
    have h : Tendsto (fun M : ℕ ↦ 4 * Real.log (2 / α) / (σ ^ 2 * n M)) atTop (𝓝 0) := by
      have h1 := tendsto_const_nhds (x := 4 * Real.log (2 / α) / σ ^ 2) |>.div_atTop
        (tendsto_natCast_atTop_atTop.comp hn_atTop)
      exact h1.congr fun M ↦ by dsimp only [Function.comp_apply]; ring
    exact h.eventually (Iic_mem_nhds (sq_pos_of_pos hc))
  filter_upwards [hE_ev, hvar_ev, hn_atTop.eventually (eventually_ge_atTop 2),
    hsmall_ev, hlarge_ev] with M hEM ⟨hlo, hhi⟩ hn2 hsmall hlarge t ht
  rw [prplBet_def]
  refine Real.sqrt_le_iff.mpr ⟨hc.le, ?_⟩
  have hn_pos : (0 : ℝ) < n M := Nat.cast_pos.mpr (by omega)
  by_cases hcut : worCutoff σ (n M) ≤ t
  · have hV := (predVar_mem_of_ge_worCutoff hσ hEM hlo hhi hcut ht.le).1
    calc 2 * Real.log (2 / α) / ((n M : ℝ) * predVar (worObs (x M) (π M)) t ω)
        ≤ 2 * Real.log (2 / α) / ((n M : ℝ) * (σ ^ 2 / 2)) :=
          div_le_div_of_nonneg_left hL.le (by positivity)
            (mul_le_mul_of_nonneg_left hV hn_pos.le)
      _ = 4 * Real.log (2 / α) / (σ ^ 2 * n M) := by ring
      _ ≤ c ^ 2 := hlarge
  · push Not at hcut
    have hinv := inv_predVar_le_of_lt_worCutoff (worObs (x M) (π M)) hcut ω
    calc 2 * Real.log (2 / α) / ((n M : ℝ) * predVar (worObs (x M) (π M)) t ω)
        = (2 * Real.log (2 / α) / n M) * (predVar (worObs (x M) (π M)) t ω)⁻¹ := by ring
      _ ≤ (2 * Real.log (2 / α) / n M) * (4 * (worCutoff σ (n M) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 8 * Real.log (2 / α) * ((worCutoff σ (n M) : ℝ) / n M) := by ring
      _ ≤ c ^ 2 := hsmall

/-- Harmonic tail sum convergence: `∑_{i < n(M)} 1 / (M - i) → -log(1 - ρ)` when `n(M) / M → ρ`
with `ρ ∈ (0, 1)` and eventually `1 ≤ n(M) < M`. -/
lemma wor_harmonic_diff_tendsto {n : ℕ → ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hn_lt : ∀ᶠ M : ℕ in atTop, 1 ≤ n M ∧ n M < M)
    (hn_ratio : Tendsto (fun M : ℕ ↦ (n M : ℝ) / M) atTop (𝓝 ρ)) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (n M), (1 : ℝ) / ((M : ℝ) - i)) atTop
      (𝓝 (-Real.log (1 - ρ))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlo : Tendsto (fun M : ℕ ↦ Real.log (((M : ℝ) + 1) / ((M : ℝ) - n M + 1))) atTop
      (𝓝 (-Real.log (1 - ρ))) := by
    have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun M : ℕ ↦ (1 + (1 : ℝ) / M) / (1 - (n M : ℝ) / M + 1 / M)) atTop
        (𝓝 (1 / (1 - ρ))) := by
      have hnum : Tendsto (fun M : ℕ ↦ (1 : ℝ) + 1 / M) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      have hden : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (n M : ℝ) / M + 1 / M) atTop (𝓝 (1 - ρ)) := by
        simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio).add hinv
      exact hnum.div hden h1ρ.ne'
    have hlog := (Real.continuousAt_log (div_pos one_pos h1ρ).ne').tendsto.comp hq
    rw [Real.log_div one_ne_zero h1ρ.ne', Real.log_one, zero_sub] at hlog
    refine hlog.congr' ?_
    filter_upwards [hn_lt] with M ⟨_, hnM⟩
    dsimp only [Function.comp_apply]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hden : (M : ℝ) - n M + 1 ≠ 0 := by
      have : (n M : ℝ) < M := Nat.cast_lt.mpr hnM; linarith
    congr 1; field_simp [hM_pos.ne', hden]
  have hhi : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) / ((M : ℝ) - n M))) atTop
      (𝓝 (-Real.log (1 - ρ))) := by
    have hq : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (1 - (n M : ℝ) / M)) atTop (𝓝 (1 / (1 - ρ))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hn_ratio)
        h1ρ.ne'
    have hlog := (Real.continuousAt_log (div_pos one_pos h1ρ).ne').tendsto.comp hq
    rw [Real.log_div one_ne_zero h1ρ.ne', Real.log_one, zero_sub] at hlog
    refine hlog.congr' ?_
    filter_upwards [hn_lt] with M ⟨_, hnM⟩
    dsimp only [Function.comp_apply]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hden : (M : ℝ) - n M ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hnM).ne'
    congr 1; field_simp [hM_pos.ne', hden]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hn_lt] with M ⟨_, hnM⟩
    have htel : Real.log (((M : ℝ) + 1) / ((M : ℝ) - n M + 1)) =
        ∑ i ∈ Finset.range (n M), (Real.log ((M : ℝ) - i + 1) - Real.log ((M : ℝ) - i)) := by
      have hsub : ∀ k : ℕ, k ≤ M →
          ∑ i ∈ Finset.range k, (Real.log ((M : ℝ) - i + 1) - Real.log ((M : ℝ) - i)) =
            Real.log ((M : ℝ) + 1) - Real.log ((M : ℝ) - k + 1) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]; push_cast; ring
      rw [hsub (n M) hnM.le, Real.log_div (by positivity) (by
        have : (n M : ℝ) < M := Nat.cast_lt.mpr hnM; linarith)]
    rw [htel]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < M := (Finset.mem_range.mp hi).trans hnM
    have hMi : (0 : ℝ) < (M : ℝ) - i := sub_pos.mpr (Nat.cast_lt.mpr hi_lt)
    have hlog_le :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < (M : ℝ) - i + 1) hMi)
    rw [Real.log_div (by linarith) hMi.ne'] at hlog_le
    refine hlog_le.trans_eq ?_
    field_simp [hMi.ne']; ring
  · filter_upwards [hn_lt] with M ⟨_, hnM⟩
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have htel : Real.log ((M : ℝ) / ((M : ℝ) - n M)) =
        ∑ i ∈ Finset.range (n M), (Real.log ((M : ℝ) - i) - Real.log ((M : ℝ) - i - 1)) := by
      have hsub : ∀ k : ℕ, k < M →
          ∑ i ∈ Finset.range k, (Real.log ((M : ℝ) - i) - Real.log ((M : ℝ) - i - 1)) =
            Real.log (M : ℝ) - Real.log ((M : ℝ) - k) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hk)]; push_cast; ring
      rw [hsub (n M) hnM, Real.log_div hM_pos.ne' (sub_ne_zero.mpr (Nat.cast_lt.mpr hnM).ne')]
    rw [htel]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hMi : (0 : ℝ) < (M : ℝ) - i :=
      sub_pos.mpr (Nat.cast_lt.mpr ((Finset.mem_range.mp hi).trans hnM))
    have hMi1 : (0 : ℝ) < (M : ℝ) - i - 1 := by
      have : (i : ℝ) + 1 ≤ n M := by exact_mod_cast Finset.mem_range.mp hi
      have : (n M : ℝ) < M := Nat.cast_lt.mpr hnM
      linarith
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hMi1 hMi)
    rw [Real.log_div hMi1.ne' hMi.ne'] at hlog_le
    have : ((M : ℝ) - i - 1) / ((M : ℝ) - i) - 1 = -((1 : ℝ) / ((M : ℝ) - i)) := by
      field_simp [hMi.ne']; ring
    linarith

end Papers.arxiv_2310_01547
