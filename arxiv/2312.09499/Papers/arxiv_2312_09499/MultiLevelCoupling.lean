module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_09499.Defs
public import Papers.arxiv_2312_09499.LevelBandProcess

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Papers.arxiv_2312_09499.WeakCoupling
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Multilevel Exceedance Process and Partial-Sum Joint Weak Convergence

Joint Laplace–Fourier and Prokhorov tightness argument proving that the tuple of level-band point
processes `(Δ_{n,0}, ..., Δ_{n,s-1})` and normalized partial sum `S_n / √n` converge jointly in
distribution to `(∏_{r=0}^{s-1} Pois(levelIncrementIntensity G x r)) × N(0, 1)` under
`IsStandardIIDMaxDomain`, supporting Theorems 2.4, 2.5, and Corollary 2.6 of Li and Tan
(`arXiv:2312.09499`).

## Main declarations

- `Papers.«arxiv-2312.09499».tendsto_levelBandProcess_prod_gaussianReal`: joint weak convergence
  of `(levelBandProcess X a b s x n, partialSum X n / √n)` in
  `ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)` to the product of independent
  homogeneous Poisson point process laws with intensities `levelIncrementIntensity G x r` and
  `gaussianReal 0 1`.

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 2):
  - Multilevel exceedance & thinning setup (`\label{eqt2.1}`, lines 155–168), Theorem 2.4
    (lines 169–173, proof lines 420–421), Theorem 2.5 (`\label{eq2.5}`, lines 177–184), and
    Corollary 2.6 (`\label{eq2.4}`, lines 189–195).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

private lemma tendsto_riemann_sum_Ioc_zero_one {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (((i : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, g u ∂volume)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_lt : (n : ℝ)⁻¹ < δ := by
    have h1 : 1 / δ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
    rw [one_div, inv_lt_comm₀ hδ_pos hn_pos] at h1; exact h1
  let I_n : ℕ → Set ℝ := fun i ↦ Set.Ioc ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))
  have hpart : Set.Ioc (0 : ℝ) 1 = ⋃ i ∈ Finset.range n, I_n i := by
    ext u; simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_range, I_n]
    constructor
    · rintro ⟨hu0, hu1⟩
      let c := ⌈u * (n : ℝ)⌉₊
      have hc1 : 1 ≤ c := Nat.one_le_ceil_iff.mpr (mul_pos hu0 hn_pos)
      have hcn : c ≤ n := Nat.ceil_le.mpr (by exact_mod_cast (mul_le_of_le_one_left hn_pos.le hu1))
      refine ⟨c - 1, by omega, ?_, ?_⟩
      · rw [div_lt_iff₀ hn_pos]; exact Nat.lt_ceil.mp (by omega : c - 1 < c)
      · rw [le_div_iff₀ hn_pos]
        have hc_eq : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
          exact_mod_cast (by omega : (c - 1) + 1 = c)
        rw [hc_eq]; exact Nat.le_ceil (u * (n : ℝ))
    · rintro ⟨i, hi, hu0, hu1⟩
      exact ⟨(div_nonneg (Nat.cast_nonneg i) hn_pos.le).trans_lt hu0,
        hu1.trans ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n)))⟩
  have hlen : ∀ i : ℕ, (volume (I_n i)).toReal = (n : ℝ)⁻¹ := fun i ↦ by
    dsimp only [I_n]
    have hle_i : (i : ℝ) / (n : ℝ) ≤ ((i : ℝ) + 1) / (n : ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hle_i)]; ring
  have hvol_ne : ∀ i : ℕ, volume (I_n i) ≠ ∞ := fun i ↦ by
    dsimp only [I_n]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (((i : ℝ) + 1) / (n : ℝ)) =
      ∑ i ∈ Finset.range n, ∫ _ in I_n i, g (((i : ℝ) + 1) / (n : ℝ)) ∂volume := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_const, Measure.real_def, hlen i, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, hsum_eq, hpart, integral_biUnion_finset (Finset.range n)
    (fun _ _ ↦ measurableSet_Ioc)
    (fun i _ j _ hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.Ioc_disjoint_Ioc_of_le
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i + 1 ≤ j)) hn_pos.le)
      · exact (Set.Ioc_disjoint_Ioc_of_le
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ i)) hn_pos.le)).symm)
    (fun _ _ ↦ hg.integrableOn_Ioc), ← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range n,
        ((∫ _ in I_n i, g (((i : ℝ) + 1) / (n : ℝ)) ∂volume) - ∫ u in I_n i, g u ∂volume)|
      ≤ ∑ i ∈ Finset.range n,
          |(∫ _ in I_n i, g (((i : ℝ) + 1) / (n : ℝ)) ∂volume) - ∫ u in I_n i, g u ∂volume| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range n, (ε / 2) * (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have h_c_int : IntegrableOn (fun _ : ℝ ↦ g (((i : ℝ) + 1) / (n : ℝ))) (I_n i) volume :=
          integrableOn_const (hs := hvol_ne i)
        rw [← integral_sub h_c_int hg.integrableOn_Ioc]
        calc |∫ u in I_n i, (g (((i : ℝ) + 1) / (n : ℝ)) - g u) ∂volume|
            ≤ ∫ u in I_n i, |g (((i : ℝ) + 1) / (n : ℝ)) - g u| ∂volume := by
              have h_norm := norm_integral_le_integral_norm
                (fun u : ℝ ↦ g (((i : ℝ) + 1) / (n : ℝ)) - g u)
                (μ := volume.restrict (I_n i))
              simpa only [Real.norm_eq_abs] using h_norm
          _ ≤ ∫ _ in I_n i, (ε / 2) ∂volume := by
              refine setIntegral_mono_on (continuous_const.sub hg).norm.integrableOn_Ioc
                (integrableOn_const (hs := hvol_ne i)) measurableSet_Ioc fun u hu ↦ ?_
              have hu_ioc : u ∈ Set.Ioc (0 : ℝ) 1 := by
                rw [hpart]; exact Set.mem_biUnion (Finset.mem_range.mpr hi_lt) hu
              have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu_ioc
              have hr_icc : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : i + 1 ≤ n))⟩
              have hdist : dist (((i : ℝ) + 1) / (n : ℝ)) u < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
                have hlen_sub : (((i : ℝ) + 1) / (n : ℝ)) - (i : ℝ) / (n : ℝ) = (n : ℝ)⁻¹ := by
                  ring
                linarith [hu.1, hlen_sub, hinv_lt]
              simpa only [Real.dist_eq] using (hδ _ hr_icc _ hu_icc hdist).le
          _ = (ε / 2) * (n : ℝ)⁻¹ := by
              rw [setIntegral_const, Measure.real_def, hlen i, smul_eq_mul, mul_comm]
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
          mul_inv_cancel₀ hn_pos.ne', mul_one]
    _ < ε := half_lt_self hε

private lemma norm_finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖z i - 1‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
    set S := ∑ i ∈ s, ‖z i - 1‖
    have hexpS : 1 ≤ Real.exp S := Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have h_id : z a * (∏ i ∈ s, z i) - 1 =
        (z a - 1) * ((∏ i ∈ s, z i) - 1) + (z a - 1) + ((∏ i ∈ s, z i) - 1) := by ring
    calc ‖z a * (∏ i ∈ s, z i) - 1‖
        ≤ ‖(z a - 1) * ((∏ i ∈ s, z i) - 1)‖ + ‖z a - 1‖ + ‖(∏ i ∈ s, z i) - 1‖ := by
          rw [h_id]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖z a - 1‖ * (Real.exp S - 1) + ‖z a - 1‖ + (Real.exp S - 1) := by
          rw [norm_mul]; gcongr
      _ = (1 + ‖z a - 1‖) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖z a - 1‖ * Real.exp S - 1 := by
          gcongr; linarith [Real.add_one_le_exp ‖z a - 1‖]

private lemma levelBandProcess_supp {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (s : ℕ)
    (x : Fin s → ℝ) (n : ℕ) (r : Fin s) (ω : Ω) :
    ((levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
  have hsum_apply : ∀ (t : Finset ℕ) (ν : ℕ → Measure ℝ) (B : Set ℝ),
      (∑ i ∈ t, ν i) B = ∑ i ∈ t, ν i B := fun t ν B ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [Finset.sum_insert hi, ih]
  rw [coe_levelBandProcess, levelBandMeasure_def, hsum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
  have hmem : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hi))⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]

private lemma levelBandProcess_toReal_Ioc_zero_one {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℕ → ℝ)
    (s : ℕ) (x : Fin s → ℝ) (n : ℕ) (r : Fin s) (ω : Ω) :
    ((levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal =
      ∑ i ∈ Finset.range n,
        ((X i) ⁻¹' levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  rw [coe_levelBandProcess, levelBandMeasure_apply, ENNReal.toReal_natCast,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
  have hmem : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hi))⟩
  by_cases hX : X i ω ∈ levelBandSet a b n x r <;> simp [hX, hmem]

private lemma integrable_and_integral_finset_sum_ml {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧ ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    obtain ⟨h2, h2_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨h1.add h2, (integral_add h1 h2).trans (congrArg₂ (· + ·) rfl h2_eq)⟩

private lemma levelBandProcess_integrable_Ioc_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ i : ℕ, Measurable (X i))
    (a b : ℕ → ℝ) (s : ℕ) (x : Fin s → ℝ) (n : ℕ) (r : Fin s) :
    Integrable
      (fun ω ↦ ((levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal) P := by
  simp_rw [levelBandProcess_toReal_Ioc_zero_one]
  exact (integrable_and_integral_finset_sum_ml _ _ fun i _ ↦
    Integrable.indicator (integrable_const 1) ((hX i) (measurableSet_levelBandSet a b n x r))).1

private lemma tendsto_integral_levelBandProcess_Ioc_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) (r : Fin s) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ((levelBandProcess X a b s x n r ω : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P)
      atTop (𝓝 (levelIncrementIntensity G x r)) := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine (tendsto_mul_probReal_mem_levelBandSet h hs hx hx_pos r).congr fun n ↦ ?_
  simp_rw [levelBandProcess_toReal_Ioc_zero_one]
  rw [(integrable_and_integral_finset_sum_ml (Finset.range n) _ fun i _ ↦
    Integrable.indicator (integrable_const 1)
      ((h.measurable i) (measurableSet_levelBandSet a b n x r))).2]
  have hterm : ∀ i ∈ Finset.range n,
      (∫ ω, ((X i) ⁻¹' levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) =
        P.real {ω | X 0 ω ∈ levelBandSet a b n x r} := fun i _ ↦ by
    rw [integral_indicator_const (1 : ℝ) ((h.measurable i) (measurableSet_levelBandSet a b n x r)),
      smul_eq_mul, mul_one, Measure.real_def,
      ← Measure.map_apply (h.measurable i) (measurableSet_levelBandSet a b n x r),
      (h.hasLaw i).map_eq, ← (h.hasLaw 0).map_eq,
      Measure.map_apply (h.measurable 0) (measurableSet_levelBandSet a b n x r),
      ← Measure.real_def]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma integral_finset_sum_measure_mc {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (μ : ι → Measure α) {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  have hint_tail : ∀ t : Finset ι, (∀ j ∈ t, Integrable f (μ j)) →
      Integrable f (∑ j ∈ t, μ j) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert j t' hj' ih' =>
      intro ht; simp only [Finset.sum_insert hj']
      exact (ht j (Finset.mem_insert_self j t')).add_measure
        (ih' fun k hk ↦ ht k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add_measure (hf i (Finset.mem_insert_self i s))
      (hint_tail s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_and_integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧ ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    obtain ⟨h2, h2_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨h1.add h2, (integral_add h1 h2).trans (congrArg₂ (· + ·) rfl h2_eq)⟩

private lemma tendsto_laplace_prod_mul_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩))
    (f : Fin s → C_c(ℝ, ℝ)) (hf : ∀ r u, 0 ≤ f r u) (t : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (∏ r : Fin s, Real.exp (-∫ u, f r u ∂(levelBandProcess X a b s x n r ω : Measure ℝ))) *
          Complex.exp (↑t * ↑(partialSum X n ω / Real.sqrt (n : ℝ)) * Complex.I) ∂P)
      atTop
      (𝓝 (Complex.ofReal (∏ r : Fin s,
        ∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
          ∂(poissonIntervalLaw (levelIncrementIntensity G x r) :
            Measure (LocallyFiniteMeasure ℝ))) * charFun (gaussianReal 0 1) t)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let _ : IsNonDegenerateLaw G := h.admissibleEVD.isNonDegenerateLaw
  obtain ⟨_, hG_prob, ha_inv_pos, _⟩ := inMaxDomainOfAttractionAlong_iff.mp h.maxDomain
  let _ : IsProbabilityMeasure G := hG_prob
  have hz_sq_int : Integrable (fun z : ℝ ↦ z ^ 2) μ := by
    rw [← (h.hasLaw 0).map_eq]
    exact (integrable_map_measure (by fun_prop) (h.measurable 0).aemeasurable).mpr
      h.memLp_two.integrable_sq
  have hz_abs_int : Integrable (fun z : ℝ ↦ |z|) μ := by
    have h1 := (h.memLp_two.mono_exponent one_le_two).integrable le_rfl
    rw [← (h.hasLaw 0).map_eq]
    exact (integrable_map_measure (by fun_prop) (h.measurable 0).aemeasurable).mpr h1.norm
  let x_min := x ⟨s - 1, by omega⟩
  let lam := levelIncrementIntensity G x
  have hlam_nn : ∀ r : Fin s, 0 ≤ lam r := levelIncrementIntensity_nonneg hs hx hx_pos
  have h_std_char : Tendsto (fun n : ℕ ↦ (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
      atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum
      (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
        HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
      h.integral_eq_zero h.integral_sq_eq_one h.indep
      (fun k ↦ (h.hasLaw k).identDistrib (h.hasLaw 0))
    have hpm_lim := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hclt.tendsto) t
    have hpm_eq : (⟨Measure.map id (gaussianReal 0 1), inferInstance⟩ : ProbabilityMeasure ℝ) =
        (gaussianReal 0 1).toProbabilityMeasure := Subtype.ext Measure.map_id
    rw [hpm_eq] at hpm_lim
    refine hpm_lim.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    change charFun (Measure.map (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω) P) t =
      charFun μ (t / Real.sqrt (n : ℝ)) ^ n
    rw [charFun_apply_real,
      integral_map ((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
          h.measurable k).const_mul _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
    have hexp_eq : ∀ ω : Ω,
        Complex.exp (↑t * ↑((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω) * Complex.I) =
          ∏ k ∈ Finset.range n,
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X k ω)) := fun ω ↦ by
      rw [← Complex.exp_sum]; congr 1; push_cast
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hexp_eq]
    change ∫ ω, ∏ k ∈ Finset.range n,
      ((fun z : ℝ ↦ Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) ∘ X k) ω ∂P = _
    rw [integral_finset_prod_of_iIndepFun
      (h.indep.comp (fun _ z ↦ Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z))
        (fun _ ↦ by fun_prop))
      (fun k ↦ (by fun_prop : Measurable fun z : ℝ ↦
        Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)).comp (h.measurable k))
      (Finset.range n)]
    have hfac : ∀ k ∈ Finset.range n,
        (∫ ω, ((fun z : ℝ ↦
          Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) ∘ X k) ω ∂P) =
          charFun μ (t / Real.sqrt (n : ℝ)) := fun k _ ↦ by
      dsimp only [Function.comp_apply]
      have hm : (∫ z : ℝ, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ) =
          ∫ ω, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X k ω)) ∂P := by
        rw [← (h.hasLaw k).map_eq,
          integral_map (h.measurable k).aemeasurable
            (Continuous.aestronglyMeasurable (by fun_prop))]
      rw [← hm, charFun_apply_real]
      exact integral_congr_ae (ae_of_all _ fun _ ↦
        congrArg Complex.exp (by push_cast; ring))
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
  let g_ni : ℕ → ℕ → ℝ → ℝ := fun n i z ↦
    ∏ r : Fin s, Real.exp (-(levelBandSet a b n x r).indicator
      (fun _ ↦ f r (((i : ℝ) + 1) / (n : ℝ))) z)
  let c_ni : ℕ → ℕ → Fin s → ℝ := fun n i r ↦ 1 - Real.exp (-f r (((i : ℝ) + 1) / (n : ℝ)))
  have hc_bounds : ∀ n i r, 0 ≤ c_ni n i r ∧ c_ni n i r ≤ 1 := fun n i r ↦
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf r _))),
      sub_le_self 1 (Real.exp_pos _).le⟩
  have hg_sub : ∀ {n : ℕ} (_ : 1 ≤ n) (i : ℕ) (z : ℝ),
      1 - g_ni n i z = ∑ r : Fin s, (levelBandSet a b n x r).indicator (fun _ ↦ c_ni n i r) z := by
    intro n hn1 i z
    have hdisj := levelBandSet_pairwiseDisjoint (a := a) (b := b) (n := n)
      (inv_pos.mp (ha_inv_pos n hn1)) hx
    by_cases hex : ∃ r₀ : Fin s, z ∈ levelBandSet a b n x r₀
    · obtain ⟨r₀, hr₀⟩ := hex
      have h_prod : g_ni n i z = Real.exp (-f r₀ (((i : ℝ) + 1) / (n : ℝ))) := by
        dsimp only [g_ni]
        rw [Finset.prod_eq_single r₀
          (fun r _ hne ↦ by
            rw [Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hne) hr₀),
              neg_zero, Real.exp_zero])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ r₀))),
          Set.indicator_of_mem hr₀]
      have h_sum : (∑ r : Fin s, (levelBandSet a b n x r).indicator (fun _ ↦ c_ni n i r) z) =
          c_ni n i r₀ := by
        rw [Finset.sum_eq_single r₀
          (fun r _ hne ↦ Set.indicator_of_notMem (Set.disjoint_right.mp (hdisj hne) hr₀) _)
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ r₀))),
          Set.indicator_of_mem hr₀]
      rw [h_prod, h_sum]
    · push Not at hex
      have h_prod : g_ni n i z = 1 := by
        dsimp only [g_ni]
        exact Finset.prod_eq_one fun r _ ↦ by
          rw [Set.indicator_of_notMem (hex r), neg_zero, Real.exp_zero]
      have h_sum : (∑ r : Fin s, (levelBandSet a b n x r).indicator (fun _ ↦ c_ni n i r) z) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (hex r) _
      rw [h_prod, h_sum, sub_self]
  let z_ni : ℕ → ℕ → ℂ := fun n i ↦
    (∑ r : Fin s, (c_ni n i r : ℂ) *
      ∫ z in levelBandSet a b n x r, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ) /
      charFun μ (t / Real.sqrt (n : ℝ))
  let L_real : ℝ := ∑ r : Fin s, lam r * ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-f r u)) ∂volume
  have hcf_lim : Tendsto (fun n : ℕ ↦ charFun μ (t / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
    have h1 : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂μ := by simp
    rw [h1]; simp_rw [charFun_apply_real]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun m ↦ ae_of_all _ fun z ↦ by
        rw [show ↑(t / Real.sqrt (m : ℝ)) * ↑z * Complex.I =
              Complex.I * ↑((t / Real.sqrt (m : ℝ)) * z) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal])
      (integrable_const (1 : ℝ)) (ae_of_all _ fun z ↦ ?_)
    have ht0 : Tendsto (fun n : ℕ ↦ ↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I) atTop (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := t)).div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const z
      rw [zero_mul] at h0
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
    have hexp0 := (Complex.continuous_exp.continuousAt.tendsto.comp ht0).congr fun _ ↦ rfl
    rwa [Complex.exp_zero] at hexp0
  let B_rate : ℝ := (∑ r : Fin s, lam r) + 1
  have hB_pos : 0 < B_rate := by
    have : 0 ≤ ∑ r : Fin s, lam r := Finset.sum_nonneg fun r _ ↦ hlam_nn r
    dsimp only [B_rate]; linarith
  have hrate_sum : Tendsto (fun n : ℕ ↦ ∑ r : Fin s, (n : ℝ) * μ.real (levelBandSet a b n x r))
      atTop (𝓝 (∑ r : Fin s, lam r)) := by
    have hsum_r : ∀ (t_s : Finset (Fin s)) (f_t : Fin s → ℕ → ℝ) (l_t : Fin s → ℝ),
        (∀ r ∈ t_s, Tendsto (f_t r) atTop (𝓝 (l_t r))) →
        Tendsto (fun n : ℕ ↦ ∑ r ∈ t_s, f_t r n) atTop (𝓝 (∑ r ∈ t_s, l_t r)) := by
      intro t_s; induction t_s using Finset.induction_on with
      | empty => intro _ _ _; simp
      | @insert r t_s hr ih =>
        intro f_t l_t hf_t; simp only [Finset.sum_insert hr]
        exact (hf_t r (Finset.mem_insert_self r t_s)).add
          (ih f_t l_t fun q hq ↦ hf_t q (Finset.mem_insert_of_mem hq))
    refine (hsum_r Finset.univ _ _ fun r _ ↦
      tendsto_mul_probReal_mem_levelBandSet h hs hx hx_pos r).congr fun n ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
    rw [← (h.hasLaw 0).map_eq, Measure.real_def, Measure.real_def,
      Measure.map_apply (h.measurable 0) (measurableSet_levelBandSet a b n x r)]; rfl
  have hz_unif : ∀ᶠ n : ℕ in atTop, ∀ i < n, (n : ℝ) * ‖z_ni n i‖ ≤ 2 * B_rate := by
    filter_upwards [hrate_sum.eventually
        (Iio_mem_nhds (show ∑ r : Fin s, lam r < B_rate by dsimp only [B_rate]; linarith)),
      hcf_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n hrate hcf2 hn1 i _
    have hcf2' : ‖charFun μ (t / Real.sqrt (n : ℝ)) - 1‖ < 1 / 2 := by
      simpa only [Metric.mem_ball, Complex.dist_eq] using hcf2
    have hcf_ge : 1 / 2 ≤ ‖charFun μ (t / Real.sqrt (n : ℝ))‖ := by
      have hsub := norm_sub_norm_le 1 (charFun μ (t / Real.sqrt (n : ℝ)))
      rw [norm_one, norm_sub_rev] at hsub; linarith
    dsimp only [z_ni]; rw [norm_div]
    have hnum_le : ‖∑ r : Fin s, (c_ni n i r : ℂ) *
        ∫ z in levelBandSet a b n x r, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ‖ ≤
        ∑ r : Fin s, μ.real (levelBandSet a b n x r) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_bounds n i r).1]
      calc c_ni n i r * ‖∫ z in levelBandSet a b n x r,
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ‖
          ≤ 1 * ∫ _ in levelBandSet a b n x r, (1 : ℝ) ∂μ := by
            refine mul_le_mul (hc_bounds n i r).2 ?_ (norm_nonneg _) zero_le_one
            calc ‖∫ z in levelBandSet a b n x r,
                  Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ‖
                ≤ ∫ z in levelBandSet a b n x r,
                    ‖Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)‖ ∂μ :=
                  norm_integral_le_integral_norm _
              _ = ∫ _ in levelBandSet a b n x r, (1 : ℝ) ∂μ :=
                  setIntegral_congr_fun (measurableSet_levelBandSet a b n x r) fun z _ ↦ by
                    rw [show Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z =
                      Complex.I * ↑((t / Real.sqrt (n : ℝ)) * z) by push_cast; ring,
                      Complex.norm_exp_I_mul_ofReal]
        _ = μ.real (levelBandSet a b n x r) := by
            rw [one_mul, setIntegral_const, smul_eq_mul, mul_one]
    calc (n : ℝ) * (‖∑ r : Fin s, (c_ni n i r : ℂ) *
          ∫ z in levelBandSet a b n x r,
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ‖ /
          ‖charFun μ (t / Real.sqrt (n : ℝ))‖)
        ≤ (n : ℝ) * ((∑ r : Fin s, μ.real (levelBandSet a b n x r)) / (1 / 2)) := by
          gcongr
      _ = 2 * ((n : ℝ) * ∑ r : Fin s, μ.real (levelBandSet a b n x r)) := by ring
      _ = 2 * ∑ r : Fin s, (n : ℝ) * μ.real (levelBandSet a b n x r) := by rw [Finset.mul_sum]
      _ ≤ 2 * B_rate := by linarith
  have hz_sum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, z_ni n i) atTop (𝓝 (L_real : ℂ)) := by
    let S_num : ℕ → ℂ := fun n ↦ ∑ i ∈ Finset.range n, ∑ r : Fin s, (c_ni n i r : ℂ) *
      ∫ z in levelBandSet a b n x r, Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ
    have hS_num : Tendsto S_num atTop (𝓝 (L_real : ℂ)) := by
      let S_main : ℕ → ℝ := fun n ↦ ∑ r : Fin s,
        ((n : ℝ) * μ.real (levelBandSet a b n x r)) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c_ni n i r)
      have hS_main : Tendsto S_main atTop (𝓝 L_real) := by
        dsimp only [S_main, L_real]
        have hsum_r : ∀ (t_s : Finset (Fin s)) (f_t : Fin s → ℕ → ℝ) (l_t : Fin s → ℝ),
            (∀ r ∈ t_s, Tendsto (f_t r) atTop (𝓝 (l_t r))) →
            Tendsto (fun n : ℕ ↦ ∑ r ∈ t_s, f_t r n) atTop (𝓝 (∑ r ∈ t_s, l_t r)) := by
          intro t_s; induction t_s using Finset.induction_on with
          | empty => intro _ _ _; simp
          | @insert r t_s hr ih =>
            intro f_t l_t hf_t; simp only [Finset.sum_insert hr]
            exact (hf_t r (Finset.mem_insert_self r t_s)).add
              (ih f_t l_t fun q hq ↦ hf_t q (Finset.mem_insert_of_mem hq))
        refine hsum_r Finset.univ _ _ fun r _ ↦ ?_
        have hr1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (levelBandSet a b n x r))
            atTop (𝓝 (lam r)) :=
          (tendsto_mul_probReal_mem_levelBandSet h hs hx hx_pos r).congr fun n ↦ by
            congr 1; rw [← (h.hasLaw 0).map_eq, Measure.real_def, Measure.real_def,
              Measure.map_apply (h.measurable 0) (measurableSet_levelBandSet a b n x r)]; rfl
        have hr2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c_ni n i r)
            atTop (𝓝 (∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-f r u)) ∂volume)) :=
          tendsto_riemann_sum_Ioc_zero_one (by fun_prop)
        exact hr1.mul hr2
      have hdiff_zero : Tendsto (fun n : ℕ ↦ ‖S_num n - (S_main n : ℂ)‖) atTop (𝓝 0) := by
        have hnp_min : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μ (threshold a b n x_min)))
            atTop (𝓝 (-Real.log (cdf G x_min))) :=
          tendsto_mul_one_sub_cdf_threshold h.maxDomain hx_pos
        have hp0_min : Tendsto (fun n : ℕ ↦ μ.real (Set.Ioi (threshold a b n x_min)))
            atTop (𝓝 0) := by
          refine (hnp_min.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
            (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [cdf_eq_real (μ := μ), ← probReal_compl_eq_one_sub measurableSet_Iic,
            show (Set.Iic (threshold a b n x_min))ᶜ =
              Set.Ioi (threshold a b n x_min) by ext z; simp]
          dsimp only; field_simp [hn_ne]
        have hsq_zero : Tendsto (fun n : ℕ ↦ ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ)
            atTop (𝓝 0) := by
          refine hz_sq_int.tendsto_setIntegral_nhds_zero ?_
          have hp_enn : (⇑μ ∘ fun n : ℕ ↦ Set.Ioi (threshold a b n x_min)) =
              fun n : ℕ ↦ ENNReal.ofReal (μ.real (Set.Ioi (threshold a b n x_min))) := by
            ext n; simp [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          rw [hp_enn, ← ENNReal.ofReal_zero]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp0_min
        have hdom_min : Tendsto (fun n : ℕ ↦ (s : ℝ) * ((n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
            ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ))) atTop (𝓝 0) := by
          suffices h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
              ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ)) atTop (𝓝 0) by
            simpa using h1.const_mul (s : ℝ)
          rw [Metric.tendsto_nhds]; intro ε hε
          let C_min : ℝ := -Real.log (cdf G x_min) + 1
          have hC_pos : 0 < C_min := by
            have := neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg G x_min) (cdf_le_one G x_min))
            dsimp only [C_min]; linarith
          let δ : ℝ := ε / (3 * (|t| + 1) * C_min)
          have hδ_pos : 0 < δ := by positivity
          obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hnp_min.eventually (Iio_mem_nhds
            (show -Real.log (cdf G x_min) < C_min by dsimp only [C_min]; linarith)))
          obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
            (hsq_zero.eventually (Iio_mem_nhds (by positivity : 0 < ε * δ / (3 * (|t| + 1)))))
          filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
          have hn1 : 1 ≤ n := (le_max_right _ 1).trans hn
          have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          let M : ℝ := δ * Real.sqrt (n : ℝ)
          have hM_pos : 0 < M := mul_pos hδ_pos hsn_pos
          have habs_split : ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ ≤
              M * μ.real (Set.Ioi (threshold a b n x_min)) +
                M⁻¹ * ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ := by
            calc ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ
                ≤ ∫ z in Set.Ioi (threshold a b n x_min), (M + M⁻¹ * z ^ 2) ∂μ :=
                  setIntegral_mono_on hz_abs_int.integrableOn
                    ((integrableOn_const (hs := measure_ne_top μ _)).add
                      (hz_sq_int.const_mul _).integrableOn) measurableSet_Ioi fun z _ ↦ by
                    rw [← mul_le_mul_iff_left₀ hM_pos]
                    nlinarith [sq_nonneg (|z| - M), sq_abs z, mul_inv_cancel₀ hM_pos.ne']
              _ = M * μ.real (Set.Ioi (threshold a b n x_min)) +
                    M⁻¹ * ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ := by
                  rw [integral_add (integrableOn_const (hs := measure_ne_top μ _))
                    (hz_sq_int.const_mul _).integrableOn,
                    setIntegral_const, smul_eq_mul, mul_comm (μ.real _), integral_const_mul]
          have hnp_lt : (n : ℝ) * μ.real (Set.Ioi (threshold a b n x_min)) < C_min := by
            rw [show Set.Ioi (threshold a b n x_min) = (Set.Iic (threshold a b n x_min))ᶜ by
              ext z; simp, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real (μ := μ)]
            exact hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn))
          have hsq_lt : ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ <
              ε * δ / (3 * (|t| + 1)) :=
            hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn))
          have hsq_n : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt (Nat.cast_nonneg n)
          have h_nn1 : 0 ≤ (n : ℝ) * μ.real (Set.Ioi (threshold a b n x_min)) :=
            mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
          have h_nn2 : 0 ≤ ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ :=
            setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
          have h1_lt : |t| * δ * ((n : ℝ) * μ.real (Set.Ioi (threshold a b n x_min))) ≤
              (|t| + 1) * δ * C_min := by gcongr; linarith
          have h2_lt : |t| * δ⁻¹ * (∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ) ≤
              (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) := by gcongr; linarith
          have hsum_eq : (|t| + 1) * δ * C_min + (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) =
              2 * ε / 3 := by
            dsimp only [δ]; field_simp [hC_pos.ne', (show |t| + 1 ≠ 0 by positivity)]; ring
          calc (n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ)
              ≤ (n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                  (M * μ.real (Set.Ioi (threshold a b n x_min)) +
                    M⁻¹ * ∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left habs_split (by positivity)) (Nat.cast_nonneg n)
            _ = |t| * δ * ((n : ℝ) * μ.real (Set.Ioi (threshold a b n x_min))) +
                  |t| * δ⁻¹ * (∫ z in Set.Ioi (threshold a b n x_min), z ^ 2 ∂μ) := by
                dsimp only [M]; field_simp [hsn_pos.ne', hδ_pos.ne']; rw [sq, hsq_n]; ring
            _ ≤ (|t| + 1) * δ * C_min + (|t| + 1) * δ⁻¹ * (ε * δ / (3 * (|t| + 1))) :=
                add_le_add h1_lt h2_lt
            _ < ε := by linarith
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom_min
        filter_upwards [eventually_ge_atTop 1] with n hn1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hmain_c : (S_main n : ℂ) = ∑ i ∈ Finset.range n, ∑ r : Fin s,
            (c_ni n i r : ℂ) * (μ.real (levelBandSet a b n x r) : ℂ) := by
          dsimp only [S_main]; push_cast
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.sum_mul]
          calc ((n : ℂ) * (μ.real (levelBandSet a b n x r) : ℂ)) *
                ((n : ℂ)⁻¹ * ∑ i ∈ Finset.range n, (c_ni n i r : ℂ))
              = ((n : ℂ) * (n : ℂ)⁻¹) *
                  ((μ.real (levelBandSet a b n x r) : ℂ) *
                    ∑ i ∈ Finset.range n, (c_ni n i r : ℂ)) := by
                ring
            _ = (∑ i ∈ Finset.range n, (c_ni n i r : ℂ)) *
                  (μ.real (levelBandSet a b n x r) : ℂ) := by
                rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul, mul_comm]
        rw [hmain_c]; dsimp only [S_num]; rw [← Finset.sum_sub_distrib]
        calc ‖∑ i ∈ Finset.range n,
              ((∑ r : Fin s, (c_ni n i r : ℂ) *
                ∫ z in levelBandSet a b n x r,
                  Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ) -
              ∑ r : Fin s, (c_ni n i r : ℂ) * (μ.real (levelBandSet a b n x r) : ℂ))‖
            ≤ ∑ i ∈ Finset.range n,
                ‖(∑ r : Fin s, (c_ni n i r : ℂ) *
                  ∫ z in levelBandSet a b n x r,
                    Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ) -
                ∑ r : Fin s, (c_ni n i r : ℂ) * (μ.real (levelBandSet a b n x r) : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _ ∈ Finset.range n, (s : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans ?_
              calc ∑ r : Fin s,
                    ‖(c_ni n i r : ℂ) *
                      ∫ z in levelBandSet a b n x r,
                        Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) ∂μ -
                    (c_ni n i r : ℂ) * (μ.real (levelBandSet a b n x r) : ℂ)‖
                  ≤ ∑ _ : Fin s, (|t| / Real.sqrt (n : ℝ)) *
                      ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ := by
                    refine Finset.sum_le_sum fun r _ ↦ ?_
                    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (hc_bounds n i r).1]
                    have h1 : (μ.real (levelBandSet a b n x r) : ℂ) =
                        ∫ _ in levelBandSet a b n x r, (1 : ℂ) ∂μ := by
                      rw [setIntegral_const, Complex.real_smul, mul_one]
                    have hexp_int : Integrable (fun z : ℝ ↦
                        Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) μ :=
                      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
                        (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp])
                    rw [h1, ← integral_sub hexp_int.integrableOn
                      (integrableOn_const (hs := measure_ne_top μ _))]
                    have hsub_min : levelBandSet a b n x r ⊆ Set.Ioi (threshold a b n x_min) := by
                      dsimp only [x_min]
                      rw [← biUnion_levelBandSet_eq_Ioi (inv_pos.mp (ha_inv_pos n hn1)) hx
                        ⟨s - 1, by omega⟩]
                      exact Set.subset_biUnion_of_mem
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_pred_of_lt r.2⟩)
                    calc c_ni n i r * ‖∫ z in levelBandSet a b n x r,
                          (Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) - 1) ∂μ‖
                        ≤ 1 * ∫ z in levelBandSet a b n x r,
                            ‖Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) - 1‖ ∂μ :=
                          mul_le_mul (hc_bounds n i r).2 (norm_integral_le_integral_norm _)
                            (norm_nonneg _) zero_le_one
                      _ ≤ ∫ z in levelBandSet a b n x r, (|t| / Real.sqrt (n : ℝ)) * |z| ∂μ := by
                          rw [one_mul]
                          refine setIntegral_mono_on
                            (hexp_int.sub (integrable_const 1)).norm.integrableOn
                            (hz_abs_int.const_mul _).integrableOn
                            (measurableSet_levelBandSet a b n x r) fun z _ ↦ ?_
                          rw [show Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z =
                            Complex.I * ↑((t / Real.sqrt (n : ℝ)) * z) by push_cast; ring]
                          exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
                            (by rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hsn_pos.le])
                      _ ≤ ∫ z in Set.Ioi (threshold a b n x_min),
                            (|t| / Real.sqrt (n : ℝ)) * |z| ∂μ :=
                          setIntegral_mono_set (hz_abs_int.const_mul _).integrableOn
                            (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ fun _ hz ↦ hsub_min hz)
                      _ = (|t| / Real.sqrt (n : ℝ)) *
                            ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ :=
                          integral_const_mul _ _
                _ = (s : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                      ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = (s : ℝ) * ((n : ℝ) * ((|t| / Real.sqrt (n : ℝ)) *
                ∫ z in Set.Ioi (threshold a b n x_min), |z| ∂μ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hS_lim := (Complex.continuous_ofReal.tendsto L_real).comp hS_main
      simpa using hS_lim.add (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero)
    have h_eq_div : (fun n : ℕ ↦ ∑ i ∈ Finset.range n, z_ni n i) =
        fun n : ℕ ↦ S_num n / charFun μ (t / Real.sqrt (n : ℝ)) := by
      ext n; dsimp only [z_ni, S_num]; rw [Finset.sum_div]
    rw [h_eq_div]
    have hdiv : Tendsto (fun n ↦ S_num n / charFun μ (t / Real.sqrt (n : ℝ))) atTop
        (𝓝 ((L_real : ℂ) / 1)) := hS_num.div hcf_lim one_ne_zero
    rwa [div_one] at hdiv
  have hprod_1mz : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range n, (1 - z_ni n i))
      atTop (𝓝 (Complex.exp (-(L_real : ℂ)))) := by
    let w_ni : ℕ → ℕ → ℂ := fun n i ↦ (1 - z_ni n i) * Complex.exp (z_ni n i)
    have hw_prod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range n, w_ni n i) atTop (𝓝 1) := by
      have hw_sum0 : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ‖w_ni n i - 1‖) atTop (𝓝 0) := by
        have hdom : Tendsto (fun n : ℕ ↦ 3 * (2 * B_rate) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        refine squeeze_zero' (Eventually.of_forall fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_ hdom
        filter_upwards [hz_unif,
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
            Tendsto (fun n : ℕ ↦ (2 * B_rate) / (n : ℝ)) atTop (𝓝 0)).eventually
            (Iio_mem_nhds zero_lt_one),
          eventually_ge_atTop 1] with n hzu hlt1 hn1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        calc ∑ i ∈ Finset.range n, ‖w_ni n i - 1‖
            ≤ ∑ _ ∈ Finset.range n, 3 * ((2 * B_rate) / (n : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hz_le1 : ‖z_ni n i‖ ≤ 1 :=
                ((le_div_iff₀' hn_pos).mpr (hzu i (Finset.mem_range.mp hi))).trans hlt1.le
              have hid : w_ni n i - 1 =
                  (Complex.exp (z_ni n i) - 1 - z_ni n i) -
                    z_ni n i * (Complex.exp (z_ni n i) - 1) := by
                dsimp only [w_ni]; ring
              calc ‖w_ni n i - 1‖
                  ≤ ‖Complex.exp (z_ni n i) - 1 - z_ni n i‖ +
                      ‖z_ni n i‖ * ‖Complex.exp (z_ni n i) - 1‖ := by
                    rw [hid]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
                _ ≤ ‖z_ni n i‖ ^ 2 + ‖z_ni n i‖ * (2 * ‖z_ni n i‖) :=
                    add_le_add (Complex.norm_exp_sub_one_sub_id_le hz_le1)
                      (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hz_le1)
                        (norm_nonneg _))
                _ = 3 * ‖z_ni n i‖ ^ 2 := by ring
                _ ≤ 3 * ((2 * B_rate) / (n : ℝ)) ^ 2 := by
                    gcongr; exact (le_div_iff₀' hn_pos).mpr (hzu i (Finset.mem_range.mp hi))
          _ = 3 * (2 * B_rate) ^ 2 / (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_finset_prod_sub_one_le (Finset.range n) (w_ni n)) ?_)
      have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (∑ i ∈ Finset.range n, ‖w_ni n i - 1‖) - 1)
          atTop (𝓝 (Real.exp 0 - 1)) :=
        ((Real.continuous_exp.tendsto 0).comp hw_sum0).sub tendsto_const_nhds
      rwa [Real.exp_zero, sub_self] at hexp0
    have hexp_prod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range n, Complex.exp (-z_ni n i))
        atTop (𝓝 (Complex.exp (-(L_real : ℂ)))) := by
      have h1 := (Complex.continuous_exp.tendsto (-(L_real : ℂ))).comp hz_sum.neg
      refine h1.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
      rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    have hmul := hw_prod.mul hexp_prod; rw [one_mul] at hmul
    refine hmul.congr fun n ↦ ?_; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [w_ni]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have h_rhs_id : Complex.ofReal (∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ,
      Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
      ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) =
      Complex.exp (-(L_real : ℂ)) := by
    have hfac : ∀ r : Fin s,
        (∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
          ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) =
          Real.exp (-lam r * ∫ u in Set.Ioc (0 : ℝ) 1, (1 - Real.exp (-f r u)) ∂volume) :=
      fun r ↦ by
        rw [poissonIntervalLaw_def,
          Measure.integral_exp_neg_poissonLocallyFiniteLaw (poissonIntervalMeasure (lam r)) (hf r),
          poissonIntervalMeasure_def, integral_smul_measure,
          ENNReal.toReal_ofReal (hlam_nn r), smul_eq_mul, neg_mul]
    rw [Finset.prod_congr rfl (fun r _ ↦ hfac r), ← Real.exp_sum, Complex.ofReal_exp]
    congr 1
    dsimp only [L_real]; push_cast; simp only [Finset.sum_neg_distrib, neg_mul]
  rw [h_rhs_id]
  have h_tot := h_std_char.mul hprod_1mz; rw [mul_comm] at h_tot
  refine h_tot.congr' ?_
  filter_upwards [hcf_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 1] with n hcf2 hn1
  have hcf2' : ‖charFun μ (t / Real.sqrt (n : ℝ)) - 1‖ < 1 / 2 := by
    simpa only [Metric.mem_ball, Complex.dist_eq] using hcf2
  have hcf_ne : charFun μ (t / Real.sqrt (n : ℝ)) ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hcf2'; linarith
  have h_integrand : ∀ ω : Ω,
      ((∏ r : Fin s,
        Real.exp (-∫ u, f r u ∂(levelBandProcess X a b s x n r ω : Measure ℝ)) : ℝ) : ℂ) *
        Complex.exp (↑t * ↑(partialSum X n ω / Real.sqrt (n : ℝ)) * Complex.I) =
      ∏ i ∈ Finset.range n,
        ((g_ni n i (X i ω) : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω))) :=
    fun ω ↦ by
      have h_lap_eq : (∏ r : Fin s, Real.exp (-∫ u, f r u
          ∂(levelBandProcess X a b s x n r ω : Measure ℝ))) =
          ∏ i ∈ Finset.range n, g_ni n i (X i ω) := by
        rw [← Real.exp_sum]; dsimp only [g_ni]
        have h_prod_exp : ∀ i ∈ Finset.range n,
            (∏ r : Fin s, Real.exp (-(levelBandSet a b n x r).indicator
              (fun _ ↦ f r (((i : ℝ) + 1) / (n : ℝ))) (X i ω))) =
              Real.exp (-∑ r : Fin s, (levelBandSet a b n x r).indicator
                (fun _ ↦ f r (((i : ℝ) + 1) / (n : ℝ))) (X i ω)) := fun i _ ↦ by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
        rw [Finset.prod_congr rfl h_prod_exp, ← Real.exp_sum]
        congr 1; rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coe_levelBandProcess, levelBandMeasure_def,
          integral_finset_sum_measure_mc (Finset.range n)
            (fun i ↦ (levelBandSet a b n x r).indicator (fun _ ↦ (1 : ℝ≥0∞)) (X i ω) •
              Measure.dirac (((i : ℝ) + 1) / (n : ℝ)))
            (f := fun u ↦ (f r) u)
            fun i _ ↦ Integrable.smul_measure
              ((f r).continuous.integrable_of_hasCompactSupport (f r).hasCompactSupport)
              (by rw [Set.indicator_apply]; split_ifs <;> simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_smul_measure, integral_dirac, smul_eq_mul]
        by_cases hX : X i ω ∈ levelBandSet a b n x r <;> simp [hX]
      have h_cf_eq : Complex.exp (↑t * ↑(partialSum X n ω / Real.sqrt (n : ℝ)) * Complex.I) =
          ∏ i ∈ Finset.range n,
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)) := by
        rw [partialSum_def, ← Complex.exp_sum]; congr 1; push_cast
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h_lap_eq, h_cf_eq]; push_cast; rw [Finset.prod_mul_distrib]
  simp_rw [h_integrand]
  let φ_ni : ℕ → ℝ → ℂ := fun i z ↦
    (g_ni n i z : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)
  have hφ_meas : ∀ i : ℕ, Measurable (φ_ni i) := fun i ↦
    (Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_fun_prod Finset.univ fun r _ ↦
        Real.continuous_exp.measurable.comp
          (measurable_const.indicator (measurableSet_levelBandSet a b n x r)).neg)).mul
      (by fun_prop)
  have hprod_comp : (fun ω ↦ ∏ i ∈ Finset.range n,
      ((g_ni n i (X i ω) : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑(X i ω)))) =
      fun ω ↦ ∏ i ∈ Finset.range n, (φ_ni i ∘ X i) ω := rfl
  rw [hprod_comp, integral_finset_prod_of_iIndepFun (h.indep.comp φ_ni hφ_meas)
    (fun i ↦ (hφ_meas i).comp (h.measurable i)) (Finset.range n)]
  have hfac_n : ∀ i ∈ Finset.range n, (∫ ω, (φ_ni i ∘ X i) ω ∂P) =
      charFun μ (t / Real.sqrt (n : ℝ)) * (1 - z_ni n i) := fun i _ ↦ by
    dsimp only [Function.comp_apply]
    rw [← integral_map (h.measurable i).aemeasurable (hφ_meas i).aestronglyMeasurable,
      (h.hasLaw i).map_eq]
    dsimp only [φ_ni, z_ni]
    rw [mul_one_sub, mul_div_cancel₀ _ hcf_ne, eq_sub_iff_add_eq, eq_comm]
    have h1 : ∀ z : ℝ, (1 : ℂ) = (g_ni n i z : ℂ) + ((1 - g_ni n i z : ℝ) : ℂ) := fun _ ↦ by
      push_cast; ring
    have hexp_int : Integrable (fun z : ℝ ↦
        Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) μ :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (ae_of_all _ fun z ↦ by
          rw [show Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z =
            Complex.I * ↑((t / Real.sqrt (n : ℝ)) * z) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal])
    have hg_bdd : ∀ z : ℝ, 0 ≤ g_ni n i z ∧ g_ni n i z ≤ 1 := fun z ↦ by
      have hb := finset_prod_exp_neg_bounds (Finset.univ : Finset (Fin s))
        (g := fun r ↦ (levelBandSet a b n x r).indicator
          (fun _ ↦ f r (((i : ℝ) + 1) / (n : ℝ))) z)
        fun r _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf r _) z
      exact ⟨hb.1.le, hb.2⟩
    have h_int_g : Integrable (fun z : ℝ ↦
        (g_ni n i z : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) μ :=
      Integrable.of_bound ((hφ_meas i).aestronglyMeasurable) 1 (ae_of_all _ fun z ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg_bdd z).1,
          show Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z =
            Complex.I * ↑((t / Real.sqrt (n : ℝ)) * z) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one]; exact (hg_bdd z).2)
    rw [charFun_apply_real,
      show (∫ z : ℝ, Complex.exp (↑(t / Real.sqrt (n : ℝ)) * ↑z * Complex.I) ∂μ) =
        ∫ z : ℝ, ((g_ni n i z : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) +
          ((1 - g_ni n i z : ℝ) : ℂ) *
            Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z)) ∂μ from
        integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [← add_mul, ← h1 z, one_mul]; congr 1; push_cast; ring),
      integral_add h_int_g ((hexp_int.sub h_int_g).congr (ae_of_all _ fun z ↦ by
        dsimp only [Pi.sub_apply]; push_cast; ring))]
    congr 1; simp_rw [hg_sub hn1 i]
    have hcast_ind : ∀ z : ℝ,
        ((∑ r : Fin s, (levelBandSet a b n x r).indicator (fun _ ↦ c_ni n i r) z : ℝ) : ℂ) *
          Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z) =
        ∑ r : Fin s, (levelBandSet a b n x r).indicator
          (fun z' ↦ (c_ni n i r : ℂ) * Complex.exp (Complex.I * ↑(t / Real.sqrt (n : ℝ)) * ↑z'))
          z := fun z ↦ by
      push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hz : z ∈ levelBandSet a b n x r <;> simp [hz]
    simp_rw [hcast_ind]
    rw [(integrable_and_integral_finset_sum_complex Finset.univ _ fun r _ ↦
      (hexp_int.const_mul (c_ni n i r : ℂ)).indicator (measurableSet_levelBandSet a b n x r)).2]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_indicator (measurableSet_levelBandSet a b n x r), ← integral_const_mul]
  rw [Finset.prod_congr rfl hfac_n, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    mul_comm]

private lemma tiltedMap_snd_eq_gaussianReal {α : Type*} [MeasurableSpace α]
    (ν : ProbabilityMeasure (α × ℝ))
    (w : α → ℝ) (hw_meas : Measurable w)
    (hw_nn : ∀ Δ, 0 ≤ w Δ) (hw_le1 : ∀ Δ, w Δ ≤ 1) {c : ℝ} (hc_pos : 0 < c)
    (h_tot : (∫ p : α × ℝ, w p.1 ∂(ν : Measure (α × ℝ))) = c)
    (h_cf : ∀ t : ℝ, (∫ p : α × ℝ,
      (w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I) ∂(ν : Measure (α × ℝ))) =
      (c : ℂ) * charFun (gaussianReal 0 1) t) :
    tiltedMap (ν : Measure (α × ℝ)) Prod.snd (fun p ↦ w p.1) c =
      (gaussianReal 0 1 : Measure ℝ) := by
  have hw1 : Measurable fun p : α × ℝ ↦ w p.1 := hw_meas.comp measurable_fst
  let _ : IsProbabilityMeasure
      (tiltedMap (ν : Measure (α × ℝ)) Prod.snd (fun p ↦ w p.1) c) :=
    isProbabilityMeasure_tiltedMap (ν : Measure (α × ℝ)) measurable_snd
      hw1 (fun p ↦ hw_nn p.1) (fun p ↦ hw_le1 p.1) hc_pos h_tot
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hexp_m : Measurable fun x : ℝ ↦ Complex.exp (↑t * ↑x * Complex.I) :=
    Complex.continuous_exp.measurable.comp
      ((continuous_const.mul Complex.continuous_ofReal).measurable.mul measurable_const)
  rw [charFun_apply_real,
    integral_complex_tiltedMap (ν : Measure (α × ℝ)) measurable_snd hw1
      (fun p ↦ hw_nn p.1) hc_pos hexp_m]
  have hint_eq : (∫ a : α × ℝ,
      w a.1 • Complex.exp (↑t * ↑a.2 * Complex.I) ∂(ν : Measure (α × ℝ))) =
      (c : ℂ) * charFun (gaussianReal 0 1) t := by
    simpa only [Complex.real_smul] using h_cf t
  rw [hint_eq, Complex.real_smul, ← mul_assoc]
  have hinv : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by push_cast; field_simp [hc_pos.ne']
  rw [hinv, one_mul]

private lemma setIntegral_prod_exp_neg_Iic_eq {s : ℕ} (lam : Fin s → ℝ)
    (ν : ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
    (h_joint : ∀ (f : Fin s → C_c(ℝ, ℝ)), (∀ r u, 0 ≤ f r u) → ∀ t : ℝ,
      (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((∏ r : Fin s, Real.exp (-∫ u, f r u ∂(p.1 r : Measure ℝ)) : ℝ) : ℂ) *
          Complex.exp (↑t * ↑p.2 * Complex.I)
        ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
      Complex.ofReal (∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ,
        Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
        ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) *
        charFun (gaussianReal 0 1) t)
    (y : ℝ) (f : Fin s → C_c(ℝ, ℝ)) (hf : ∀ r u, 0 ≤ f r u) :
    (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ
      in (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y,
      (∏ r : Fin s, Real.exp (-∫ u, f r u ∂(p.1 r : Measure ℝ)))
      ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
    (∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
      ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) *
      cdf (gaussianReal 0 1) y := by
  let w : (Fin s → LocallyFiniteMeasure ℝ) → ℝ := fun Δ ↦
    ∏ r : Fin s, Real.exp (-∫ u, f r u ∂(Δ r : Measure ℝ))
  let c_f : ℝ := ∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ,
    Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
    ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))
  have hw_meas : Measurable w :=
    Finset.measurable_fun_prod Finset.univ fun r _ ↦
      Real.continuous_exp.measurable.comp
        ((LocallyFiniteMeasure.continuous_integral (f r)).measurable.comp
          (measurable_pi_apply r)).neg
  have hw_bds : ∀ Δ, 0 < w Δ ∧ w Δ ≤ 1 := fun Δ ↦
    finset_prod_exp_neg_bounds Finset.univ fun r _ ↦ integral_nonneg (hf r)
  have hcf_pos : 0 < c_f := Finset.prod_pos fun r _ ↦ by
    have hint_r : Integrable (fun ξ : LocallyFiniteMeasure ℝ ↦
        Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ)))
        (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ)) :=
      Integrable.of_bound
        (LocallyFiniteMeasure.continuous_exp_neg_integral
          (f r)).measurable.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hf r))))
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint_r]
    have hsupp : Function.support (fun ξ : LocallyFiniteMeasure ℝ ↦
        Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have h_tot_w : (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
      w p.1 ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) = c_f := by
    have h0 := h_joint f hf 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, charFun_zero,
      probReal_univ, Complex.ofReal_one] at h0
    rw [integral_complex_ofReal] at h0
    exact Complex.ofReal_injective h0
  have hσ_meas : tiltedMap (ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
      Prod.snd (fun p ↦ w p.1) c_f = (gaussianReal 0 1 : Measure ℝ) :=
    tiltedMap_snd_eq_gaussianReal ν w hw_meas (fun Δ ↦ (hw_bds Δ).1.le) (fun Δ ↦ (hw_bds Δ).2)
      hcf_pos h_tot_w (h_joint f hf)
  have hIic_m : (tiltedMap (ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
      Prod.snd (fun p ↦ w p.1) c_f) (Set.Iic y) = (gaussianReal 0 1) (Set.Iic y) := by
    rw [hσ_meas]
  have hw_int : Integrable (fun p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ ↦ w p.1)
      (ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)) :=
    Integrable.of_bound (hw_meas.comp measurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hw_bds p.1).1]; exact (hw_bds p.1).2)
  have hlhs_m : (tiltedMap (ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
      Prod.snd (fun p ↦ w p.1) c_f) (Set.Iic y) =
      ENNReal.ofReal (c_f⁻¹ *
        ∫ p in (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y,
          w p.1 ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) := by
    have hpre : Prod.snd ⁻¹' Set.Iic y =
        (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y := by ext p; simp
    have h_ofi := ofReal_integral_eq_lintegral_ofReal
      (hw_int.restrict (s := (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y))
      (ae_of_all _ fun p ↦ (hw_bds p.1).1.le)
    rw [tiltedMap_def, smul_apply, Measure.map_apply measurable_snd measurableSet_Iic,
      withDensity_apply _ (measurable_snd measurableSet_Iic), hpre, smul_eq_mul,
      ← h_ofi, ← ENNReal.ofReal_inv_of_pos hcf_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hcf_pos.le)]
  have hrhs_m : (gaussianReal 0 1) (Set.Iic y) = ENNReal.ofReal (cdf (gaussianReal 0 1) y) := by
    rw [cdf_eq_real, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlhs_m, hrhs_m] at hIic_m
  have h_eq_r := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (inv_nonneg.mpr hcf_pos.le)
      (setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Iic) fun p _ ↦
        (hw_bds p.1).1.le))
    (cdf_nonneg _ _)).mp hIic_m
  rw [inv_mul_eq_iff_eq_mul₀ hcf_pos.ne'] at h_eq_r
  change (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ
      in (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y,
      w p.1 ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) = c_f * cdf (gaussianReal 0 1) y
  linarith

private lemma eq_pi_prod_gaussianReal_of_laplace_charFun {s : ℕ} (lam : Fin s → ℝ)
    (ν : ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))
    (h_joint : ∀ (f : Fin s → C_c(ℝ, ℝ)), (∀ r u, 0 ≤ f r u) → ∀ t : ℝ,
      (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((∏ r : Fin s, Real.exp (-∫ u, f r u ∂(p.1 r : Measure ℝ)) : ℝ) : ℂ) *
          Complex.exp (↑t * ↑p.2 * Complex.I)
        ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
      Complex.ofReal (∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ,
        Real.exp (-∫ u, f r u ∂(ξ : Measure ℝ))
        ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) *
        charFun (gaussianReal 0 1) t) :
    ν = ProbabilityMeasure.prod
      (⟨Measure.pi (fun r : Fin s ↦
        (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩ :
        ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ))
      (gaussianReal 0 1).toProbabilityMeasure := by
  let piLawPm : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ) :=
    ⟨Measure.pi (fun r : Fin s ↦
      (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩
  have hpi_coe : (piLawPm : Measure (Fin s → LocallyFiniteMeasure ℝ)) =
      Measure.pi (fun r : Fin s ↦
        (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) := rfl
  let phiPm : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  have hphi_coe : (phiPm : Measure ℝ) = gaussianReal 0 1 := rfl
  change ν = piLawPm.prod phiPm
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_prod]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  have h_Iic : ∀ y : ℝ, (ν : Measure _) (A ×ˢ Set.Iic y) =
      (piLawPm : Measure _) A * (phiPm : Measure ℝ) (Set.Iic y) := by
    intro y
    have hPhi_pos : 0 < cdf (gaussianReal 0 1) y :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) y
    have h_tilt_Iic := setIntegral_prod_exp_neg_Iic_eq lam ν h_joint y
    have hν_y_mass : (ν : Measure _)
        ((Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) y) := by
      have h0 := h_tilt_Iic 0 (fun _ _ ↦ le_rfl)
      simp only [Pi.zero_apply, CompactlySupportedContinuousMap.zero_apply, integral_zero, neg_zero,
        Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
        Finset.prod_const_one, one_mul] at h0
      rw [Measure.real_def, Measure.restrict_apply_univ] at h0
      rw [← h0, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    let p_y := cdf (gaussianReal 0 1) y
    let ν_y_m : Measure (Fin s → LocallyFiniteMeasure ℝ) := (ENNReal.ofReal p_y)⁻¹ •
      Measure.map Prod.fst
        ((ν : Measure _).restrict
          ((Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y))
    have hν_y_prob : IsProbabilityMeasure ν_y_m := ⟨by
      rw [smul_apply, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hν_y_mass, smul_eq_mul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hPhi_pos).ne' ENNReal.ofReal_ne_top]⟩
    let ν_y_pm : ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ) := ⟨ν_y_m, hν_y_prob⟩
    have hν_y_coe : (ν_y_pm : Measure (Fin s → LocallyFiniteMeasure ℝ)) = ν_y_m := rfl
    have hν_y_eq : ν_y_pm = piLawPm := by
      refine pi_measure_eq_of_forall_laplace_prod s _ _ fun f hf ↦ ?_
      have hg_m : Measurable (fun Δ : Fin s → LocallyFiniteMeasure ℝ ↦
          ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ))) :=
        Finset.measurable_fun_prod Finset.univ fun r _ ↦
          Real.continuous_exp.measurable.comp
            ((LocallyFiniteMeasure.continuous_integral (f r)).measurable.comp
              (measurable_pi_apply r)).neg
      have hprod_pi :
          (∫ Δ : Fin s → LocallyFiniteMeasure ℝ,
            ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(Δ r : Measure ℝ))
            ∂Measure.pi fun r ↦
              (poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ))) =
          ∏ r : Fin s, ∫ ξ : LocallyFiniteMeasure ℝ, Real.exp (-∫ t, f r t ∂(ξ : Measure ℝ))
            ∂(poissonIntervalLaw (lam r) : Measure (LocallyFiniteMeasure ℝ)) :=
        MeasureTheory.integral_fintype_prod_eq_prod
          (fun r (ξ : LocallyFiniteMeasure ℝ) ↦ Real.exp (-∫ t, f r t ∂(ξ : Measure ℝ)))
      rw [hν_y_coe, hpi_coe, hprod_pi]
      dsimp only [ν_y_m]
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hPhi_pos.le,
        smul_eq_mul, integral_map measurable_fst.aemeasurable hg_m.aestronglyMeasurable,
        ← integral_indicator (MeasurableSet.univ.prod measurableSet_Iic),
        show (∫ p, ((Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y).indicator
          (fun p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ ↦
            ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(p.1 r : Measure ℝ))) p ∂(ν : Measure _)) =
          ∫ p in (Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y,
            ∏ r : Fin s, Real.exp (-∫ t, f r t ∂(p.1 r : Measure ℝ)) ∂(ν : Measure _) from
          integral_indicator (MeasurableSet.univ.prod measurableSet_Iic),
        h_tilt_Iic f hf]
      field_simp [hPhi_pos.ne']
    have hA_eq := congrArg (fun m : ProbabilityMeasure _ ↦ (m : Measure _) A) hν_y_eq
    rw [hν_y_coe] at hA_eq
    dsimp only [ν_y_m] at hA_eq
    rw [smul_apply, Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA), smul_eq_mul,
      show (Prod.fst ⁻¹' A) ∩
          ((Set.univ : Set (Fin s → LocallyFiniteMeasure ℝ)) ×ˢ Set.Iic y) =
        A ×ˢ Set.Iic y by ext p; simp] at hA_eq
    rw [← one_mul ((ν : Measure _) (A ×ˢ Set.Iic y)),
      ← ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hPhi_pos).ne' ENNReal.ofReal_ne_top,
      mul_assoc, hA_eq, hphi_coe, cdf_eq_real, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _), mul_comm]
  have h_iic_u : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic ((n : ℝ)) := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]; exact exists_nat_ge z
  by_cases hA0 : (piLawPm : Measure _) A = 0
  · have h_univ : (ν : Measure _) (A ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [h_iic_u, Set.prod_iUnion, measure_iUnion_null_iff]
      intro n; rw [h_Iic (n : ℝ), hA0, zero_mul]
    rw [hA0, zero_mul, measure_mono_null (Set.prod_mono_right (Set.subset_univ B)) h_univ]
  · have hA_pos : 0 < ((piLawPm : Measure _) A).toReal :=
      ENNReal.toReal_pos hA0 (measure_ne_top _ _)
    let pA := ((piLawPm : Measure _) A).toReal
    have h_univ_A : (ν : Measure _) (A ×ˢ (Set.univ : Set ℝ)) = ENNReal.ofReal pA := by
      have hlim1 := tendsto_measure_iUnion_atTop
        (μ := (ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)))
        (s := fun n : ℕ ↦ A ×ˢ Set.Iic (n : ℝ))
        (fun _ _ hmn ↦ Set.prod_mono_right (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn)))
      have hlim2 := tendsto_measure_iUnion_atTop (μ := (phiPm : Measure ℝ))
        (s := fun n : ℕ ↦ Set.Iic (n : ℝ))
        (fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
      rw [← Set.prod_iUnion, ← h_iic_u] at hlim1
      rw [← h_iic_u] at hlim2
      have hlim1' : Tendsto
          (fun n : ℕ ↦ (piLawPm : Measure _) A * (phiPm : Measure ℝ) (Set.Iic (n : ℝ)))
          atTop (𝓝 ((ν : Measure _) (A ×ˢ (Set.univ : Set ℝ)))) :=
        hlim1.congr fun n ↦ h_Iic (n : ℝ)
      have hlim3 := ENNReal.Tendsto.const_mul hlim2
        (Or.inr (measure_ne_top (piLawPm : Measure (Fin s → LocallyFiniteMeasure ℝ)) A))
      rw [hphi_coe, measure_univ, mul_one] at hlim3
      have hlim1'' : Tendsto
          (fun n : ℕ ↦ (piLawPm : Measure _) A * (gaussianReal 0 1 : Measure ℝ) (Set.Iic (n : ℝ)))
          atTop (𝓝 ((ν : Measure _) (A ×ˢ (Set.univ : Set ℝ)))) := by
        simpa only [hphi_coe] using hlim1'
      rw [tendsto_nhds_unique hlim1'' hlim3,
        ENNReal.ofReal_toReal (measure_ne_top (piLawPm : Measure _) A)]
    let μ_A : Measure ℝ := (ENNReal.ofReal pA)⁻¹ •
      Measure.map Prod.snd ((ν : Measure _).restrict (A ×ˢ (Set.univ : Set ℝ)))
    have hμA_prob : IsProbabilityMeasure μ_A := ⟨by
      rw [smul_apply, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, h_univ_A, smul_eq_mul,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top]⟩
    have hμA_eq : μ_A = (phiPm : Measure ℝ) := by
      refine ext_of_generate_finite (Set.range Set.Iic) (borel_eq_generateFrom_Iic ℝ)
        (fun _ ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩ _ ↦ ⟨min y₁ y₂, by rw [← hy₁, ← hy₂, Set.Iic_inter_Iic]⟩)
        (fun _ ⟨y, hy⟩ ↦ ?_) (by simp)
      rw [← hy]; dsimp only [μ_A]
      rw [smul_apply, Measure.map_apply measurable_snd measurableSet_Iic,
        Measure.restrict_apply (measurable_snd measurableSet_Iic),
        show (Prod.snd ⁻¹' Set.Iic y) ∩ (A ×ˢ (Set.univ : Set ℝ)) = A ×ˢ Set.Iic y by
          ext p; simp [and_comm],
        h_Iic y, ← ENNReal.ofReal_toReal (measure_ne_top (piLawPm : Measure _) A),
        smul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top, one_mul]
    have hB_eq := congrArg (fun m : Measure ℝ ↦ m B) hμA_eq
    dsimp only [μ_A] at hB_eq
    rw [smul_apply, Measure.map_apply measurable_snd hB,
      Measure.restrict_apply (measurable_snd hB), smul_eq_mul,
      show (Prod.snd ⁻¹' B) ∩ (A ×ˢ (Set.univ : Set ℝ)) = A ×ˢ B by ext p; simp [and_comm]] at hB_eq
    rw [← one_mul ((ν : Measure _) (A ×ˢ B)),
      ← ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne' ENNReal.ofReal_ne_top,
      mul_assoc, hB_eq, show ENNReal.ofReal pA = (piLawPm : Measure _) A from
        ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Theorem 2.4 / Theorem 2.5 joint convergence (`main.tex`,
lines 155–188, 420–447): under `IsStandardIIDMaxDomain P X μ G a b`, for `1 ≤ s`, antitone levels
`x : Fin s → ℝ` (`x 0 ≥ x 1 ≥ ... ≥ x (s - 1)`) with `0 < cdf G (x ⟨s - 1, by omega⟩)`, the
tuple of level-band point processes `(Δ_n^{(0)}, ..., Δ_n^{(s-1)})` and normalized partial sum
`S_n / √n` converge jointly in distribution to `(Π_{r=0}^{s-1} Pois(Δλ_r)) × N(0, 1)`. -/
theorem tendsto_levelBandProcess_prod_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {s : ℕ} (hs : 1 ≤ s) {x : Fin s → ℝ}
    (hx : Antitone x) (hx_pos : 0 < cdf G (x ⟨s - 1, by omega⟩)) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩
        (fun ω ↦ (fun r : Fin s ↦ levelBandProcess X a b s x n r ω,
          partialSum X n ω / Real.sqrt (n : ℝ))))
      atTop
      (𝓝 (ProbabilityMeasure.prod
        (⟨Measure.pi (fun r : Fin s ↦
          (poissonIntervalLaw (levelIncrementIntensity G x r) :
            Measure (LocallyFiniteMeasure ℝ))), inferInstance⟩ :
          ProbabilityMeasure (Fin s → LocallyFiniteMeasure ℝ))
        (gaussianReal 0 1).toProbabilityMeasure)) := by
  classical
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_hasLaw (h.measurable 0) (h.hasLaw 0)
  let _ : IsProbabilityMeasure G := (inMaxDomainOfAttractionAlong_iff.mp h.maxDomain).2.1
  let lam := levelIncrementIntensity G x
  have hlam_nn : ∀ r : Fin s, 0 ≤ lam r := levelIncrementIntensity_nonneg hs hx hx_pos
  let Ξ : ℕ → Ω → Fin s → LocallyFiniteMeasure ℝ := fun n ω r ↦ levelBandProcess X a b s x n r ω
  let T : ℕ → Ω → ℝ := fun n ω ↦ partialSum X n ω / Real.sqrt (n : ℝ)
  have hΞ_meas : ∀ n : ℕ, Measurable (Ξ n) := fun n ↦
    Measurable.of_eval fun r ↦ measurable_levelBandProcess h.measurable a b s x n r
  have hT_meas : ∀ n : ℕ, Measurable (T n) := fun n ↦
    (Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ h.measurable i).div_const _
  let μ_n : ℕ → ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) := fun n ↦
    ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩ (fun ω ↦ (Ξ n ω, T n ω))
  let phiPm : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
  have hT_lim : Tendsto (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, h.isProbabilityMeasure⟩ (T n))
      atTop (𝓝 phiPm) := by
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum
      (⟨measurable_id.aemeasurable, Measure.map_id⟩ :
        HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
      h.integral_eq_zero h.integral_sq_eq_one h.indep
      (fun k ↦ (h.hasLaw k).identDistrib (h.hasLaw 0))
    have hclt' := hclt.tendsto
    rw [show (⟨Measure.map id (gaussianReal 0 1), _⟩ : ProbabilityMeasure ℝ) = phiPm from
      Subtype.ext Measure.map_id] at hclt'
    refine hclt'.congr fun n ↦ Subtype.ext ?_
    change (P.map (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, X k ω)) = P.map (T n)
    congr 1; ext ω; simp [T, partialSum_def, div_eq_mul_inv, mul_comm]
  have hTight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (μ_n n : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    rcases eq_top_or_lt_top ε with rfl | hε_top
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top.ne
    obtain ⟨K_T, hKT_comp, hKT_bound⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (TauCeti.isTightMeasureSet_range_of_tendsto hT_lim)) (ε / 2) (ENNReal.half_pos hε.ne')
    have h_coord_tight : ∀ r : Fin s, ∃ K_r : Set (LocallyFiniteMeasure ℝ),
        IsCompact K_r ∧ ∀ n : ℕ,
          (P.map (fun ω ↦ Ξ n ω r)) K_rᶜ ≤ ENNReal.ofReal (ε.toReal / (2 * (s : ℝ))) := by
      intro r
      have hexp := tendsto_integral_levelBandProcess_Ioc_zero_one h hs hx hx_pos r
      obtain ⟨N_r, hN_r⟩ := eventually_atTop.mp (hexp.eventually
        (Iio_mem_nhds (show lam r < lam r + 1 by linarith)))
      let C_int : ℝ := max (lam r + 1)
        (∑ n ∈ Finset.range N_r, ∫ ω, ((Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P)
      have hC_int_pos : 0 < C_int := lt_of_lt_of_le (by linarith [hlam_nn r]) (le_max_left _ _)
      have hC_bound : ∀ n : ℕ,
          (∫ ω, ((Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P) ≤ C_int := fun n ↦ by
        by_cases hn : N_r ≤ n
        · exact (hN_r n hn).le.trans (le_max_left _ _)
        · push Not at hn
          refine (Finset.single_le_sum (f := fun m ↦
            ∫ ω, ((Ξ m ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal ∂P)
            (fun _ _ ↦ integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
            (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      let M_val : ℝ := (2 * (s : ℝ) * C_int) / ε.toReal + 1
      have hM_pos : 0 < M_val := by positivity
      let K_r := closure {ν : LocallyFiniteMeasure ℝ |
        ∀ m : ℕ, (ν : Measure ℝ) (CompactExhaustion.choice ℝ m) ≤ M_val.toNNReal}
      refine ⟨K_r, LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le
        (CompactExhaustion.choice ℝ) (fun _ ↦ M_val.toNNReal), fun n ↦ ?_⟩
      rw [show (fun ω ↦ Ξ n ω r) = (fun f ↦ f r) ∘ Ξ n from rfl,
        Measure.map_apply ((measurable_pi_apply r).comp (hΞ_meas n))
          isClosed_closure.measurableSet.compl]
      have hsub : ((fun ω ↦ Ξ n ω r) ⁻¹' K_rᶜ) ⊆
          {ω | M_val ≤ ((Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal} := by
        intro ω hnot; by_contra hlt; rw [Set.mem_ofPred_eq, not_le] at hlt
        apply hnot; apply subset_closure; intro m
        have h_fin : (Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
          dsimp only [Ξ]; rw [coe_levelBandProcess]; exact measure_ne_top _ _
        calc (Ξ n ω r : Measure ℝ) (CompactExhaustion.choice ℝ m)
            ≤ (Ξ n ω r : Measure ℝ) Set.univ := measure_mono (Set.subset_univ _)
          _ = (Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1 ∪ (Set.Ioc (0 : ℝ) 1)ᶜ) := by
              rw [Set.union_compl_self]
          _ ≤ (Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) +
                (Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)ᶜ := measure_union_le _ _
          _ = (Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1) := by
              rw [levelBandProcess_supp, add_zero]
          _ = ENNReal.ofReal (((Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal) :=
              (ENNReal.ofReal_toReal h_fin).symm
          _ ≤ ENNReal.ofReal M_val := ENNReal.ofReal_le_ofReal hlt.le
          _ = M_val.toNNReal := rfl
      refine (measure_mono hsub).trans ?_
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
        (levelBandProcess_integrable_Ioc_zero_one (P := P) h.measurable a b s x n r) M_val
      have hmarkov' : P {ω | M_val ≤ ((Ξ n ω r : Measure ℝ) (Set.Ioc (0 : ℝ) 1)).toReal} ≤
          ENNReal.ofReal (C_int / M_val) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀' hM_pos]; exact hmarkov.trans (hC_bound n)
      refine hmarkov'.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [div_le_div_iff₀ hM_pos (by positivity)]; dsimp only [M_val]
      have h_id : C_int * (2 * (s : ℝ)) = ε.toReal * ((2 * (s : ℝ) * C_int) / ε.toReal) := by
        field_simp [hε_pos.ne']
      nlinarith
    choose K_r hKr_comp hKr_bound using h_coord_tight
    refine ⟨(Set.univ.pi K_r) ×ˢ K_T, (isCompact_univ_pi hKr_comp).prod hKT_comp, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (P.map (fun ω ↦ (Ξ n ω, T n ω))) ((Set.univ.pi K_r) ×ˢ K_T)ᶜ ≤ _
    rw [Measure.map_apply ((hΞ_meas n).prodMk (hT_meas n))
      (((isCompact_univ_pi hKr_comp).prod hKT_comp).measurableSet.compl)]
    have hsub : ((fun ω ↦ (Ξ n ω, T n ω)) ⁻¹' ((Set.univ.pi K_r) ×ˢ K_T)ᶜ) ⊆
        (⋃ r : Fin s, (fun ω ↦ Ξ n ω r) ⁻¹' (K_r r)ᶜ) ∪ ((T n) ⁻¹' K_Tᶜ) := by
      intro ω hmem; by_contra hunion; simp only [Set.mem_union, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_compl_iff, not_or, not_exists, not_not] at hunion
      exact hmem ⟨fun r _ ↦ hunion.1 r, hunion.2⟩
    calc P ((fun ω ↦ (Ξ n ω, T n ω)) ⁻¹' ((Set.univ.pi K_r) ×ˢ K_T)ᶜ)
        ≤ P ((⋃ r : Fin s, (fun ω ↦ Ξ n ω r) ⁻¹' (K_r r)ᶜ) ∪ ((T n) ⁻¹' K_Tᶜ)) := measure_mono hsub
      _ ≤ (∑ r : Fin s, P ((fun ω ↦ Ξ n ω r) ⁻¹' (K_r r)ᶜ)) + P ((T n) ⁻¹' K_Tᶜ) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact (measure_iUnion_le fun r : Fin s ↦ (fun ω ↦ Ξ n ω r) ⁻¹' (K_r r)ᶜ).trans_eq
            (tsum_fintype _)
      _ ≤ (∑ _ : Fin s, ENNReal.ofReal (ε.toReal / (2 * (s : ℝ)))) + ε / 2 := by
          refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) ?_
          · have hb := hKr_bound r n
            rw [show (fun ω ↦ Ξ n ω r) = (fun f ↦ f r) ∘ Ξ n from rfl,
              Measure.map_apply ((measurable_pi_apply r).comp (hΞ_meas n))
                (hKr_comp r).measurableSet.compl] at hb
            exact hb
          · have hb := hKT_bound _ ⟨n, rfl⟩
            change (P.map (T n)) K_Tᶜ ≤ _ at hb
            rwa [Measure.map_apply (hT_meas n) hKT_comp.measurableSet.compl] at hb
      _ = ε := by
          have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg s),
            show (s : ℝ) * (ε.toReal / (2 * (s : ℝ))) = ε.toReal / 2 by
              field_simp [hs_pos.ne']]
          calc ENNReal.ofReal (ε.toReal / 2) + ε / 2
              = ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
                congr 1
                rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
                  ENNReal.ofReal_toReal hε_top.ne, ENNReal.ofReal_ofNat]
            _ = ENNReal.ofReal (ε.toReal / 2 + ε.toReal / 2) :=
                (ENNReal.ofReal_add (by positivity) (by positivity)).symm
            _ = ε := by rw [add_halves, ENNReal.ofReal_toReal hε_top.ne]
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto hTight ?_
  intro φ ν hφ_mono hφ_lim
  refine eq_pi_prod_gaussianReal_of_laplace_charFun lam ν ?_
  intro f hf t
  let w : (Fin s → LocallyFiniteMeasure ℝ) → ℝ := fun Δ ↦
    ∏ r : Fin s, Real.exp (-∫ u, f r u ∂(Δ r : Measure ℝ))
  have hw_cont : Continuous w :=
    continuous_finsetProd Finset.univ fun r _ ↦
      Real.continuous_exp.comp ((LocallyFiniteMeasure.continuous_integral (f r)).comp
        (continuous_apply r)).neg
  have hw_bds : ∀ Δ, 0 < w Δ ∧ w Δ ≤ 1 := fun Δ ↦
    finset_prod_exp_neg_bounds Finset.univ fun r _ ↦ integral_nonneg (hf r)
  let F_re : BoundedContinuousFunction ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ w p.1 * Real.cos (t * p.2),
        (hw_cont.comp continuous_fst).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd))⟩
      2 fun p₁ p₂ ↦ by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        have h1 : |w p₁.1 * Real.cos (t * p₁.2)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hw_bds p₁.1).1.le]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (hw_bds p₁.1).1.le).trans (by simpa using (hw_bds p₁.1).2)
        have h2 : |w p₂.1 * Real.cos (t * p₂.2)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hw_bds p₂.1).1.le]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (hw_bds p₂.1).1.le).trans (by simpa using (hw_bds p₂.1).2)
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
  let F_im : BoundedContinuousFunction ((Fin s → LocallyFiniteMeasure ℝ) × ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun p ↦ w p.1 * Real.sin (t * p.2),
        (hw_cont.comp continuous_fst).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_snd))⟩
      2 fun p₁ p₂ ↦ by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        have h1 : |w p₁.1 * Real.sin (t * p₁.2)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hw_bds p₁.1).1.le]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (hw_bds p₁.1).1.le).trans (by simpa using (hw_bds p₁.1).2)
        have h2 : |w p₂.1 * Real.sin (t * p₂.2)| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hw_bds p₂.1).1.le]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (hw_bds p₂.1).1.le).trans (by simpa using (hw_bds p₂.1).2)
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
  have hre_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) F_re
  have him_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim) F_im
  have h_cplx_lim : Tendsto (fun k : ℕ ↦
      ∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
        ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)))
      atTop (𝓝 (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
        ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)))) := by
    have h_id : ∀ (γ : ProbabilityMeasure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)),
        (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
          ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
          ∂(γ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
        Complex.ofReal (∫ p, F_re p ∂(γ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) +
          Complex.ofReal (∫ p, F_im p ∂(γ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) *
            Complex.I := fun γ ↦ by
      have h_pt : ∀ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
          ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I)) =
          (F_re p : ℂ) + (F_im p : ℂ) * Complex.I := fun p ↦ by
        rw [show ↑t * ↑p.2 * Complex.I = ((t * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        dsimp only [F_re, F_im, BoundedContinuousFunction.mkOfBound_coe,
          ContinuousMap.coe_mk]
        push_cast; ring
      simp_rw [h_pt]
      have hre_i : Integrable (fun p ↦ (F_re p : ℂ))
          (γ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)) :=
        Integrable.of_bound (Complex.continuous_ofReal.measurable.comp
          F_re.continuous.measurable).aestronglyMeasurable
          1 (ae_of_all _ fun p ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, BoundedContinuousFunction.mkOfBound_coe]
            dsimp only [ContinuousMap.coe_mk]
            rw [abs_mul, abs_of_nonneg (hw_bds p.1).1.le]
            exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (hw_bds p.1).1.le).trans (by simpa using (hw_bds p.1).2))
      have him_i : Integrable (fun p ↦ (F_im p : ℂ))
          (γ : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ)) :=
        Integrable.of_bound (Complex.continuous_ofReal.measurable.comp
          F_im.continuous.measurable).aestronglyMeasurable
          1 (ae_of_all _ fun p ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs, BoundedContinuousFunction.mkOfBound_coe]
            dsimp only [ContinuousMap.coe_mk]
            rw [abs_mul, abs_of_nonneg (hw_bds p.1).1.le]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
              (hw_bds p.1).1.le).trans (by simpa using (hw_bds p.1).2))
      rw [integral_add hre_i (him_i.mul_const _), integral_complex_ofReal, integral_mul_const,
        integral_complex_ofReal]
    have hre_lim' : Tendsto (fun k : ℕ ↦
        Complex.ofReal (∫ p, F_re p ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))))
        atTop
        (𝓝 (Complex.ofReal (∫ p, F_re p ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))))) :=
      (Complex.continuous_ofReal.tendsto _).comp (hre_lim.congr fun _ ↦ rfl)
    have him_lim' : Tendsto (fun k : ℕ ↦
        Complex.ofReal (∫ p, F_im p ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))))
        atTop
        (𝓝 (Complex.ofReal (∫ p, F_im p ∂(ν : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))))) :=
      (Complex.continuous_ofReal.tendsto _).comp (him_lim.congr fun _ ↦ rfl)
    have h_fn : (fun k : ℕ ↦ ∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
        ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
        fun k : ℕ ↦
          Complex.ofReal (∫ p, F_re p
            ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) +
          Complex.ofReal (∫ p, F_im p
            ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) * Complex.I :=
      funext fun k ↦ h_id (μ_n (φ k))
    rw [h_id ν, h_fn]
    exact hre_lim'.add (him_lim'.mul (tendsto_const_nhds (x := Complex.I)))
  have h_map_k : ∀ k : ℕ,
      (∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
        ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
        ∂(μ_n (φ k) : Measure ((Fin s → LocallyFiniteMeasure ℝ) × ℝ))) =
      ∫ ω, ((w (Ξ (φ k) ω) : ℂ) * Complex.exp (↑t * ↑(T (φ k) ω) * Complex.I)) ∂P := fun k ↦ by
    change ∫ p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ,
      ((w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I))
      ∂(P.map (fun ω ↦ (Ξ (φ k) ω, T (φ k) ω))) = _
    have h_int_cont : Continuous (fun p : (Fin s → LocallyFiniteMeasure ℝ) × ℝ ↦
        (w p.1 : ℂ) * Complex.exp (↑t * ↑p.2 * Complex.I)) :=
      (Complex.continuous_ofReal.comp (hw_cont.comp continuous_fst)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            continuous_const))
    rw [integral_map ((hΞ_meas (φ k)).prodMk (hT_meas (φ k))).aemeasurable
      h_int_cont.aestronglyMeasurable]
  simp_rw [h_map_k] at h_cplx_lim
  exact tendsto_nhds_unique h_cplx_lim
    ((tendsto_laplace_prod_mul_charFun h hs hx hx_pos f hf t).comp hφ_mono.tendsto_atTop)

end Papers.arxiv_2312_09499
