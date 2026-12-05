module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.KestenMixing
public import PaperLib.Dynamics.Circle.DenjoyKoksma

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.GeneralisedGaussKuzmin.DiamondVaaler
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.LiminfLimsup

/-!
# Refining the Borel–Bernstein Theorem Modulo Residue Classes

Formalizes Section 3.3 ("Refining the Borel-Bernstein Theorem", `arXiv:2303.15992`, lines 740–850):
- **Lemma 3.6** (`erdosRenyi_borelCantelli`, `\label{LemBorelCantelli}`): Erdős–Rényi Borel–Cantelli
  lemma on general probability spaces.
- **Lemma 3.7 & Remark** (`kesten_convDen_mod_mixing_rpow_sqrt`, `kesten_convDen_mod_mixing`,
  `\label{LemKesten}`): Kesten–Szüsz congruence mixing of `q_{m+p}(α) mod v` with marginal fiber
  weight `m(u, v) / k(v)`, plus `not_kesten_uniform_inv_weight` refuting `1 / k(v)` at `u = 1`
  (`m(1, v) = v > 1` for `v ≥ 2`). Since `m(c, d) ≥ 1`, Lemma 3.8 holds verbatim.
- **Lemma 3.8 & Remark** (`ae_restrict_Ico_infinite_mod_cfPartQuotNat`,
  `ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le`,
  `ae_restrict_Ico_infinite_mod_cfPartQuotNat_gt`, `ae_restrict_Ico_finite_mod_cfPartQuotNat_gt`,
  `ae_restrict_Ico_infinite_iff_mod_cfPartQuotNat_gt`, `\label{LemInfiniteSets}`): refined
  Borel–Bernstein theorem with congruences on `K` and `q_{K-1}(α)` and Diamond–Vaaler prefix bound.
-/

@[expose] public section

namespace Papers.arxiv_2303_15992

open Dynamics Filter Function GenContFract MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Lemma 3.6: Erdős–Rényi Second Borel–Cantelli Lemma -/

private lemma tendsto_sum_Icc_one_atTop_of_not_summable {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hns : ¬ Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ K ∈ Finset.Icc 1 N, f K) atTop atTop := by
  have hns1 : ¬ Summable (fun k ↦ f (k + 1)) :=
    fun hs ↦ hns ((_root_.summable_nat_add_iff (f := f) 1).mp hs)
  refine ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ hf_nn (k + 1)).mp hns1).congr
    fun N ↦ Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega) (fun K hK ↦ by
        rw [Finset.mem_Icc] at hK; exact ⟨K - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)

private lemma div_sq_sum_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA_meas : ∀ n, MeasurableSet (A n)) (N : ℕ) :
    (∑ K ∈ Finset.Icc 1 N, μ.real (A K)) ^ 2 /
        (∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, μ.real (A K ∩ A L)) ≤ 1 := by
  by_cases hpos : 0 < ∑ K ∈ Finset.Icc 1 N, μ.real (A K)
  · exact (div_le_measureReal_biUnion_of_sum_pos μ (Finset.Icc 1 N) A (fun K _ ↦ hA_meas K)
      hpos).trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  · simp [le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)]

/-- **Erdős–Rényi Borel–Cantelli criterion**: if `∑ μ(A_n) = ∞` and the Paley–Zygmund ratio
`(∑_{K=1}^N μ(A_K))^2 / ∑_{K,L=1}^N μ(A_K ∩ A_L)` has `limsup = 1`, then `μ(limsup A_n) = 1`. -/
theorem erdosRenyi_borelCantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (hA_meas : ∀ n, MeasurableSet (A n))
    (hsum : ¬ Summable (fun n ↦ μ.real (A n)))
    (hlimsup : Filter.limsup (fun N : ℕ ↦ (∑ K ∈ Finset.Icc 1 N, μ.real (A K)) ^ 2 /
        ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, μ.real (A K ∩ A L)) Filter.atTop = 1) :
    μ (Filter.limsup A Filter.atTop) = 1 := by
  let S : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, μ.real (A K)
  let D : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, μ.real (A K ∩ A L)
  let r : ℕ → ℝ := fun N ↦ S N ^ 2 / D N
  have hr_cobdd : IsCoboundedUnder (· ≤ ·) atTop r := isCoboundedUnder_le_of_le atTop fun _ ↦
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      measureReal_nonneg)
  have hr_freq : ∀ δ : ℝ, 0 < δ → ∃ᶠ N in atTop, 1 - δ < r N := fun δ hδ ↦ by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    linarith [hlimsup, Filter.limsup_le_of_le hr_cobdd (hnot.mono fun _ h ↦ not_lt.mp h)]
  have hS_atTop := tendsto_sum_Icc_one_atTop_of_not_summable (fun _ ↦ measureReal_nonneg) hsum
  have htail_one : ∀ M : ℕ, 1 ≤ M → μ (⋃ K ≥ M, A K) = 1 := fun M hM ↦ by
    set U_M : Set Ω := ⋃ K ≥ M, A K
    have hU_le : μ.real U_M ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hU_ge : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) ^ 3 ≤ μ.real U_M := fun δ hδ0 hδ1 ↦ by
      let C_M : ℝ := ∑ K ∈ Finset.Icc 1 (M - 1), μ.real (A K)
      have hCM_nn : 0 ≤ C_M := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      obtain ⟨N, hrN, hMN, hSN_big⟩ := ((hr_freq δ hδ0).and_eventually
        ((eventually_ge_atTop M).and (hS_atTop.eventually_ge_atTop ((C_M + 1) / δ)))).exists
      have hSN_pos : 0 < S N := lt_of_lt_of_le (div_pos (by linarith) hδ0) hSN_big
      have hCM_le : C_M ≤ δ * S N := by linarith [(div_le_iff₀ hδ0).mp hSN_big]
      have hsplit_S : ∑ K ∈ Finset.Icc M N, μ.real (A K) = S N - C_M := by
        have hunion : Finset.Icc 1 (M - 1) ∪ Finset.Icc M N = Finset.Icc 1 N := by
          ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) :=
          Finset.disjoint_left.mpr fun K h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
        have hsum_u := Finset.sum_union hdisj (f := fun K ↦ μ.real (A K))
        rw [hunion] at hsum_u; dsimp only [S, C_M]; linarith
      have htail_pos : (1 - δ) * S N ≤ ∑ K ∈ Finset.Icc M N, μ.real (A K) := by linarith
      have htail_strict : 0 < ∑ K ∈ Finset.Icc M N, μ.real (A K) :=
        lt_of_lt_of_le (mul_pos (by linarith) hSN_pos) htail_pos
      have hsub : Finset.Icc M N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc hM le_rfl
      have hD_mono : ∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L) ≤ D N :=
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          measureReal_nonneg).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      have hD_tail_pos : 0 < ∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L) :=
        lt_of_lt_of_le htail_strict (Finset.sum_le_sum fun K hK ↦ by
          simpa only [Set.inter_self] using Finset.single_le_sum
            (f := fun L ↦ μ.real (A K ∩ A L)) (fun _ _ ↦ measureReal_nonneg) hK)
      calc (1 - δ) ^ 3 ≤ (1 - δ) ^ 2 * r N := by
            simpa [pow_succ] using mul_le_mul_of_nonneg_left hrN.le (sq_nonneg _)
        _ = ((1 - δ) * S N) ^ 2 / D N := by dsimp only [r]; ring
        _ ≤ (∑ K ∈ Finset.Icc M N, μ.real (A K)) ^ 2 / D N := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) htail_pos 2) (hD_tail_pos.trans_le hD_mono).le
        _ ≤ (∑ K ∈ Finset.Icc M N, μ.real (A K)) ^ 2 /
              (∑ K ∈ Finset.Icc M N, ∑ L ∈ Finset.Icc M N, μ.real (A K ∩ A L)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hD_tail_pos hD_mono
        _ ≤ μ.real U_M := (div_le_measureReal_biUnion_of_sum_pos μ (Finset.Icc M N) A
            (fun K _ ↦ hA_meas K) htail_strict).trans
            (measureReal_mono (iUnion₂_mono' fun K hK ↦ ⟨K, (Finset.mem_Icc.mp hK).1, Subset.rfl⟩))
    have hU_eq1 : μ.real U_M = 1 := by
      refine le_antisymm hU_le ?_; by_contra hlt; push Not at hlt
      let δ : ℝ := (1 - μ.real U_M) / 4
      have hδ0 : 0 < δ := by dsimp only [δ]; linarith
      have hδ1 : δ < 1 := by dsimp only [δ]; linarith [measureReal_nonneg (μ := μ) (s := U_M)]
      have h1 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
        have : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
        nlinarith [sq_nonneg δ]
      have h2 := hU_ge δ hδ0 hδ1; dsimp only [δ] at h1 h2; linarith
    rw [← ofReal_measureReal (h := measure_ne_top μ U_M), hU_eq1, ENNReal.ofReal_one]
  have hall_one : ∀ n : ℕ, μ (⋃ K ≥ n, A K) = 1 := fun n ↦
    le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
      ((htail_one (max 1 n) (le_max_left 1 n)).symm.le.trans
        (measure_mono (iUnion₂_mono' fun K hK ↦ ⟨K, (le_max_right 1 n).trans hK, Subset.rfl⟩)))
  have hmeas_tail : ∀ n : ℕ, MeasurableSet (⋃ K ≥ n, A K) :=
    fun n ↦ MeasurableSet.iUnion fun K ↦ MeasurableSet.iUnion fun _ ↦ hA_meas K
  have hmeas_ls : MeasurableSet (Filter.limsup A atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]; exact MeasurableSet.iInter hmeas_tail
  rw [← prob_compl_eq_zero_iff hmeas_ls, Filter.limsup_eq_iInf_iSup_of_nat]
  change μ (⋂ n : ℕ, ⋃ i ≥ n, A i)ᶜ = 0; rw [compl_iInter]
  exact measure_iUnion_null fun n ↦ (prob_compl_eq_zero_iff (hmeas_tail n)).mpr (hall_one n)

/-! ### 2. Lemma 3.7: Kesten–Szüsz Denominator Congruence Mixing & Non-Uniformity -/

private lemma isProbabilityMeasure_restrict_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor; rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

/-- **Stretched-exponential congruence mixing of convergent denominators**: for `v ≥ 2` and
`u < v`, `q_{m+p}(α) ≡ u (mod v)` mixes at rate `θ ^ √p` with exact marginal fiber weight
`m(u, v) / k(v)`. -/
theorem kesten_convDen_mod_mixing_rpow_sqrt {v u : ℕ} (hv : 2 ≤ v) (hu : u < v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        let P := volume.restrict (Set.Ico (0 : ℝ) 1)
        |P.real (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) -
          ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real F * P.real E| ≤ C * θ ^ Real.sqrt (p : ℝ) * P.real F := by
  obtain ⟨C₀, hC₀, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le_rpow_sqrt hv
  refine ⟨(v : ℝ) * C₀, by positivity, θ, hθ, fun m p F E hF hE ↦ ?_⟩
  simpa only [Nat.mod_eq_of_lt hu] using hmix m p hF hE u

/-- **Exponential congruence mixing of convergent denominators**: Szüsz exponential rate `θ ^ p`
with exact marginal fiber weight `m(u, v) / k(v)`. -/
theorem kesten_convDen_mod_mixing {v u : ℕ} (hv : 2 ≤ v) (hu : u < v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        let P := volume.restrict (Set.Ico (0 : ℝ) 1)
        |P.real (F ∩ {x : ℝ | convDen x (m + p) % v = u} ∩ E) -
          ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real F * P.real E| ≤ C * θ ^ p * P.real F := by
  obtain ⟨C₀, hC₀, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le hv
  refine ⟨(v : ℝ) * C₀, by positivity, θ, hθ, fun m p F E hF hE ↦ ?_⟩
  simpa only [Nat.mod_eq_of_lt hu] using hmix m p hF hE u

/-- **Counterexample to uniform `1 / k(v)` congruence weight**: for `v ≥ 2` at `u = 1`,
`ℙ(q_p ≡ 1 (mod v)) → v / k(v) ≠ 1 / k(v)` (`m = 0, F = univ, E = univ`). -/
theorem not_kesten_uniform_inv_weight {v : ℕ} (hv : 2 ≤ v) :
    ¬ ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        let P := volume.restrict (Set.Ico (0 : ℝ) 1)
        |P.real (F ∩ {x : ℝ | convDen x (m + p) % v = 1} ∩ E) -
          (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
          C * θ ^ Real.sqrt (p : ℝ) * P.real F := by
  rintro ⟨C, hC, θ, hθ, hbound⟩
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  have htrue : Tendsto (fun p : ℕ ↦ P.real {x : ℝ | convDen x p % v = 1}) atTop
      (𝓝 ((admissibleModFiberCard v 1 : ℝ) / (admissibleModPairCard v : ℝ))) := by
    simpa only [Nat.mod_eq_of_lt (by omega : 1 < v)] using tendsto_measureReal_convDen_mod hv 1
  have hfalse : Tendsto (fun p : ℕ ↦ P.real {x : ℝ | convDen x p % v = 1}) atTop
      (𝓝 (1 / (admissibleModPairCard v : ℝ))) := by
    have hsqrt_top : Tendsto (fun p : ℕ ↦ Real.sqrt (p : ℝ)) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨⌈max b 0 ^ 2⌉₊, fun p hp ↦
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le
          ((Nat.le_ceil _).trans (by exact_mod_cast hp)))⟩
    have hexp : Tendsto (fun p : ℕ ↦ Real.exp (Real.log θ * Real.sqrt (p : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (Real.log_neg hθ.1 hθ.2) hsqrt_top)
    have hdecay : Tendsto (fun p : ℕ ↦ C * θ ^ Real.sqrt (p : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hexp.congr fun p ↦ (Real.rpow_def_of_pos hθ.1 _).symm).const_mul C
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdecay ε hε; refine ⟨N, fun p hp ↦ ?_⟩
    have hb := hbound 0 p (MeasurableSet.univ : MeasurableSet[digitSigmaAlgebra 0] univ)
      (MeasurableSet.univ : MeasurableSet[tailSigmaAlgebra (0 + p + 1)] univ)
    simp only [zero_add, univ_inter, inter_univ, probReal_univ, mul_one] at hb
    have hlt := hN p hp
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hθ.1.le _))] at hlt
    rw [Real.dist_eq]; exact hb.trans_lt hlt
  have heq := tendsto_nhds_unique htrue hfalse
  rw [admissibleModFiberCard_one hv] at heq
  have hk_pos : (0 : ℝ) < admissibleModPairCard v :=
    Nat.cast_pos.mpr (by linarith [add_one_le_admissibleModPairCard hv])
  exact (ne_of_gt (div_lt_div_of_pos_right (by exact_mod_cast (by omega : 1 < v)) hk_pos)) heq

/-! ### 3. Sigma-Algebra, Measure-Comparison, and Divergence Helpers for Lemma 3.8 -/

private lemma measurable_cfDenSeq_digitSigmaAlgebra {m k : ℕ} (hkm : k ≤ m) :
    Measurable[digitSigmaAlgebra m] (fun x : ℝ ↦ cfDenSeq (cfDigit x) k) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | r
    · simp only [cfDenSeq_zero]; exact measurable_const
    · simp only [zero_add, cfDenSeq_one]; exact measurable_cfDigit_digitSigmaAlgebra le_rfl hkm
    · rw [funext fun x ↦ cfDenSeq_add_two (cfDigit x) r]
      have hm1 := measurable_cfDigit_digitSigmaAlgebra (by omega : 1 ≤ r + 2) hkm
      exact (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ p.1 * p.2).comp
        (hm1.prodMk (ih (r + 1) (by omega) (by omega)))) |>.add (ih r (by omega) (by omega))

private lemma measurable_cfDigit_tailSigmaAlgebra (K : ℕ) :
    Measurable[tailSigmaAlgebra K] (fun x : ℝ ↦ cfDigit x K) := by
  rw [show (fun x : ℝ ↦ cfDigit x K) = fun x ↦ cfDigit x (K + 0) by simp]
  exact Measurable.mono (measurable_iff_comap_le.mpr
    (le_iSup (fun m : ℕ ↦ MeasurableSpace.comap (fun x : ℝ ↦ cfDigit x (K + m)) inferInstance) 0))
    le_rfl le_rfl

private lemma cfDenSeq_cfDigit_eq_convDen_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    cfDenSeq (cfDigit x) k = convDen x k := by
  rw [cfDenSeq_def, convDen_def]; exact cfDen_congr fun j _ ↦ cfDigit_eq_cfPartQuotNat hx j

private lemma cfPartQuotNat_eq_cfDigit_of_mem_Ico' {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) : cfPartQuotNat x k = cfDigit x k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact (cfDigit_eq_cfPartQuotNat hx r).symm

private lemma gaussMeasure_real_inter_Ico' (S : Set ℝ) :
    gaussMeasure.real (S ∩ Set.Ico 0 1) = gaussMeasure.real S := by
  have hc0 : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ if hx1 : x = 1 then Or.inr hx1
      else Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩)
      (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
  have hsdiff0 : gaussMeasure (S \ Set.Ico 0 1) = 0 :=
    measure_mono_null (fun _ (hx : _ ∈ S \ Set.Ico 0 1) ↦ hx.2) hc0
  have hadd := measure_inter_add_sdiff S (μ := gaussMeasure)
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [hsdiff0, add_zero] at hadd; simp [measureReal_def, hadd]

private lemma restrict_Ico_gaussMeasure_bounds {S : Set ℝ} (hS : MeasurableSet S) :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).real S ≤ 2 * gaussMeasure.real S ∧
      gaussMeasure.real S ≤ 2 * (volume.restrict (Set.Ico (0 : ℝ) 1)).real S := by
  let T : Set ℝ := S ∩ Set.Ico 0 1
  have hT_meas : MeasurableSet T := hS.inter measurableSet_Ico
  have hT_sub : T ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ Ico_subset_Icc_self hx.2
  have hT_fin : volume T ≠ ⊤ := ((measure_mono hT_sub).trans_lt measure_Icc_lt_top).ne
  have hP_eq : (volume.restrict (Set.Ico (0 : ℝ) 1)).real S = volume.real T := by
    rw [measureReal_def, Measure.restrict_apply hS, measureReal_def]
  have hG_T : gaussMeasure.real T = ∫ y in T, genGaussDensity 1 y := by
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hT_meas, inter_eq_left.mpr hT_sub]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdens_lo : ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ genGaussDensity 1 y := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, le_div_iff₀ (by linarith [hy.1])]
    exact (by linarith [hy.2] : (1 / 2 : ℝ) * (1 + y) ≤ 1).trans
      ((one_le_inv₀ hlog_pos).mpr (Real.log_two_lt_d9.trans (by norm_num)).le)
  have hdens_hi : ∀ y ∈ Set.Icc (0 : ℝ) 1, genGaussDensity 1 y ≤ 2 := fun y hy ↦ by
    rw [genGaussDensity_def, genGaussNormConst_one, div_le_iff₀ (by linarith [hy.1])]
    have hinv_le : (Real.log 2)⁻¹ ≤ 2 :=
      (inv_le_iff_one_le_mul₀' hlog_pos).mpr (by linarith [Real.log_two_gt_d9])
    exact hinv_le.trans (by linarith [hy.1])
  have hm_lo := setIntegral_mono_on (integrableOn_const hT_fin)
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub) hT_meas
    fun y hy ↦ hdens_lo y (hT_sub hy)
  have hm_hi := setIntegral_mono_on
    ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set hT_sub)
    (integrableOn_const hT_fin) hT_meas fun y hy ↦ hdens_hi y (hT_sub hy)
  rw [setIntegral_const, smul_eq_mul] at hm_lo hm_hi
  have hG_eq := (gaussMeasure_real_inter_Ico' S).symm; exact ⟨by linarith, by linarith⟩

private lemma not_summable_arithProg_of_monotone {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1)))
    {b a : ℕ} (hb : 1 ≤ b) (ha : a < b) :
    (∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ K ≥ k₀, 0 < ψ K) ∧ ¬ Summable (fun m : ℕ ↦ 1 / ψ (m * b + a)) := by
  have hex_pos : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ K ≥ k₀, 0 < ψ K := by
    have hne : ¬ ∀ k : ℕ, 1 / ψ (k + 1) = 0 := fun hall ↦ hψ_div ((funext hall) ▸ summable_zero)
    push Not at hne; obtain ⟨k, hk⟩ := hne
    have hpos : 0 < ψ (k + 1) := (hψ_nonneg (k + 1)).lt_of_ne' fun h0 ↦ hk (by simp [h0])
    exact ⟨k + 1, by omega, fun K hK ↦ hpos.trans_le (hψ_mono hK)⟩
  refine ⟨hex_pos, fun hs_ap ↦ hψ_div ?_⟩; obtain ⟨k₀, _, hk₀_pos⟩ := hex_pos
  have hs_shift : Summable (fun j : ℕ ↦ 1 / ψ ((j + k₀ + 1) * b + a)) := by
    rw [show (fun j : ℕ ↦ 1 / ψ ((j + k₀ + 1) * b + a)) =
      fun j ↦ (fun m : ℕ ↦ 1 / ψ (m * b + a)) (j + (k₀ + 1)) by
        ext j; dsimp only; rw [Nat.add_assoc]]
    exact (_root_.summable_nat_add_iff (k₀ + 1)).mpr hs_ap
  let g : ℕ → ℝ := fun k ↦ 1 / ψ (k + (k₀ + 2) * b)
  let h : ℕ → ℝ := fun j ↦ 1 / ψ ((j + k₀ + 1) * b + a)
  have hg_nn : ∀ k, 0 ≤ g k := fun _ ↦ div_nonneg zero_le_one (hψ_nonneg _)
  have hstep : ∀ j r : ℕ, r < b → g (j * b + r) ≤ h j := fun j r hr ↦ by
    have hle_idx : (j + k₀ + 1) * b + a ≤ j * b + r + (k₀ + 2) * b := by
      have : (j + k₀ + 1) * b + b = j * b + (k₀ + 2) * b := by ring
      omega
    exact div_le_div_of_nonneg_left zero_le_one (hk₀_pos _ (by nlinarith)) (hψ_mono hle_idx)
  have hblock : ∀ M : ℕ, ∑ k ∈ Finset.range (M * b), g k ≤
      (b : ℝ) * ∑ j ∈ Finset.range M, h j := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ((Finset.sum_le_sum fun r hr ↦
        hstep M r (Finset.mem_range.mp hr)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg_sum : Summable g := summable_of_sum_range_le hg_nn (c := (b : ℝ) * ∑' j : ℕ, h j)
    fun n ↦ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right n hb)) fun _ _ _ ↦ hg_nn _).trans
      ((hblock n).trans (mul_le_mul_of_nonneg_left (hs_shift.sum_le_tsum (Finset.range n)
        fun _ _ ↦ div_nonneg zero_le_one (hψ_nonneg _)) (Nat.cast_nonneg b)))
  obtain ⟨m₀, hm₀⟩ := Nat.exists_eq_add_of_le' (by nlinarith : 1 ≤ (k₀ + 2) * b)
  rw [show g = fun k ↦ (fun n ↦ 1 / ψ (n + 1)) (k + m₀) by ext k; dsimp only [g]; congr 2; omega]
    at hg_sum
  exact (_root_.summable_nat_add_iff m₀).mp hg_sum

private lemma lt_cast_iff_floor_add_one_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x < (n : ℝ) ↔ ⌊x⌋₊ + 1 ≤ n := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hle)⟩
  by_contra hnot; linarith [(Nat.cast_le.mpr (by omega : n ≤ ⌊x⌋₊)).trans (Nat.floor_le hx)]

/-! ### 4. Event Constructions and Second-Moment Estimates for Lemma 3.8 -/

private def goodIdx (ψ : ℕ → ℝ) (K₀ b a K : ℕ) : Prop :=
  K₀ ≤ K ∧ K % b = a ∧ ψ K < (K : ℝ) ^ 2 / 8

private noncomputable def digitWindowSet (ψ : ℕ → ℝ) (K : ℕ) : Set ℝ :=
  {x : ℝ | ⌊ψ K⌋₊ + 1 ≤ cfDigit x K ∧ cfDigit x K < K ^ 2}

private noncomputable def modDigitEvent (ψ : ℕ → ℝ) (K₀ b a d c K : ℕ) : Set ℝ :=
  {x : ℝ | goodIdx ψ K₀ b a K ∧ cfDenSeq (cfDigit x) (K - 1) % d = c} ∩ digitWindowSet ψ K

private noncomputable def badPrefixSet (K : ℕ) : Set ℝ :=
  ⋃ i ∈ Finset.Icc 1 (K - 1),
    {x : ℝ | (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (cfDigit x i : ℝ)}

private noncomputable def refinedEvent (ψ : ℕ → ℝ) (K₀ b a d c K : ℕ) : Set ℝ :=
  modDigitEvent ψ K₀ b a d c K \ badPrefixSet K

private lemma measurableSet_digitWindowSet_tail (ψ : ℕ → ℝ) (K : ℕ) :
    MeasurableSet[tailSigmaAlgebra K] (digitWindowSet ψ K) :=
  (MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ K⌋₊ + 1 ≤ n ∧ n < K ^ 2})).preimage
    (measurable_cfDigit_tailSigmaAlgebra K)

private lemma measurableSet_modDigitEvent_digit (ψ : ℕ → ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀)
    (b a d c L : ℕ) :
    MeasurableSet[digitSigmaAlgebra L] (modDigitEvent ψ K₀ b a d c L) := by
  classical
  by_cases hL : goodIdx ψ K₀ b a L
  · simp only [modDigitEvent, hL, true_and]
    exact @MeasurableSet.inter ℝ (digitSigmaAlgebra L) _ _
      ((MeasurableSet.of_discrete (s := {q : ℕ | q % d = c})).preimage
        (measurable_cfDenSeq_digitSigmaAlgebra (Nat.sub_le L 1)))
      ((MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ L⌋₊ + 1 ≤ n ∧ n < L ^ 2})).preimage
        (measurable_cfDigit_digitSigmaAlgebra (hK₀.trans hL.1) le_rfl))
  · simp only [modDigitEvent, hL, false_and, ofPred_false, empty_inter]
    exact @MeasurableSet.empty ℝ (digitSigmaAlgebra L)

private lemma measurableSet_badPrefixSet_digit (K : ℕ) :
    MeasurableSet[digitSigmaAlgebra (K - 1)] (badPrefixSet K) :=
  @Finset.measurableSet_biUnion _ _ (digitSigmaAlgebra (K - 1)) _ (Finset.Icc 1 (K - 1))
    fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (MeasurableSet.of_discrete
        (s := {n : ℕ | (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (n : ℝ)})).preimage
        (measurable_cfDigit_digitSigmaAlgebra hi.1 hi.2)

private lemma digitWindowSet_prob_bounds {ψ : ℕ → ℝ} (hψ_nonneg : ∀ k, 0 ≤ ψ k)
    {K₀ b a K : ℕ} (hK₀_16 : 16 ≤ K₀) (hK : goodIdx ψ K₀ b a K) :
    1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ)) ≤
        (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet ψ K) ∧
      2 / ((K : ℝ) ^ 2) ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet ψ K) := by
  have hK16 : 16 ≤ K := hK₀_16.trans hK.1
  have hK1 : 1 ≤ K := by omega
  have hM1_le_K2_4 : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / 4 := by
    have hfl := Nat.floor_le (hψ_nonneg K)
    have hK_r : (16 : ℝ) ≤ K := by exact_mod_cast hK16
    have hψ_lt := hK.2.2; push_cast; nlinarith
  have hM1_le_K2 : ⌊ψ K⌋₊ + 1 ≤ K ^ 2 := by
    have hle_r : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; linarith [sq_nonneg (K : ℝ)]
    exact Nat.cast_le.mp hle_r
  let S₁ : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | ⌊ψ K⌋₊ + 1 ≤ cfDigit x K}
  let S₂ : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | K ^ 2 ≤ cfDigit x K}
  have hS₁_fin : volume S₁ ≠ ⊤ :=
    ((measure_mono (fun _ hx ↦ hx.1 : S₁ ⊆ Set.Ico 0 1)).trans_lt measure_Ico_lt_top).ne
  have hS₂_meas : MeasurableSet S₂ := measurableSet_Ico.inter
    ((MeasurableSet.of_discrete (s := {n | K ^ 2 ≤ n})).preimage (measurable_cfDigit K))
  have hS₂_sub : S₂ ⊆ S₁ := fun _ ⟨hx, hge⟩ ↦ ⟨hx, hM1_le_K2.trans hge⟩
  have hE_meas : MeasurableSet (digitWindowSet ψ K) :=
    (tailSigmaAlgebra_le K) _ (measurableSet_digitWindowSet_tail ψ K)
  have hPE_eq : (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet ψ K) =
      volume.real S₁ - volume.real S₂ := by
    have hEIco : digitWindowSet ψ K ∩ Set.Ico (0 : ℝ) 1 = S₁ \ S₂ := by
      ext x; simp only [digitWindowSet, S₁, S₂, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, hx⟩ ↦ ⟨⟨hx, h1⟩, fun ⟨_, h3⟩ ↦ by omega⟩,
        fun ⟨⟨hx, h1⟩, hn⟩ ↦ ⟨⟨h1, lt_of_not_ge fun h3 ↦ hn ⟨hx, h3⟩⟩, hx⟩⟩
    rw [measureReal_def, Measure.restrict_apply hE_meas, hEIco,
      measure_sdiff hS₂_sub hS₂_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hS₁_fin (measure_mono hS₂_sub)),
      ENNReal.toReal_sub_of_le (measure_mono hS₂_sub) hS₁_fin,
      ← measureReal_def, ← measureReal_def]
  have hlo1 : 1 / ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≤ volume.real S₁ := by
    have h := ENNReal.toReal_mono hS₁_fin (one_div_le_volume_cfDigit_ge hK1 (by omega))
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h
  have hhi2 : volume.real S₂ ≤ 2 / ((K : ℝ) ^ 2) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (volume_cfDigit_ge_le_two_div hK1 (by nlinarith : 1 ≤ K ^ 2))
    rwa [ENNReal.toReal_ofReal (by positivity), Nat.cast_pow, ← measureReal_def] at h
  have h2_le : 2 / ((K : ℝ) ^ 2) ≤ 1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hM1_ne : ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hhalf : 1 / ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ) = 2 * (1 / (2 * ((⌊ψ K⌋₊ + 1 : ℕ) : ℝ))) := by
    field_simp [hM1_ne]
  exact ⟨by linarith, by linarith⟩

private lemma not_summable_digitWindowSet_prob {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) {b a K₀ : ℕ} [DecidablePred (goodIdx ψ K₀ b a)]
    (hb : 1 ≤ b) (ha : a < b) (hK₀_16 : 16 ≤ K₀)
    (hns_ap : ¬ Summable (fun m : ℕ ↦ 1 / ψ (m * b + a))) :
    ¬ Summable (fun K : ℕ ↦ if goodIdx ψ K₀ b a K then
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real (digitWindowSet ψ K) else 0) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1); intro hsE
  have hs_sub : Summable (fun m : ℕ ↦
      if goodIdx ψ K₀ b a (m * b + a) then P.real (digitWindowSet ψ (m * b + a)) else 0) :=
    hsE.comp_injective fun _ _ h ↦ by nlinarith
  have hmod_all : ∀ m : ℕ, (m * b + a) % b = a := fun m ↦ by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  by_cases hbdd1 : ∀ m : ℕ, ψ (m * b + a) < 1
  · obtain ⟨M_z, hM_z⟩ := Metric.tendsto_atTop.mp hs_sub.tendsto_atTop_zero (1 / 8) (by norm_num)
    let m_t : ℕ := max M_z K₀
    have hm_ge : K₀ ≤ m_t * b + a :=
      (le_max_right M_z K₀).trans ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_add_right _ _))
    have hK_r : (16 : ℝ) ≤ (m_t * b + a : ℕ) := by exact_mod_cast hK₀_16.trans hm_ge
    have hgood : goodIdx ψ K₀ b a (m_t * b + a) :=
      ⟨hm_ge, hmod_all m_t, (hbdd1 m_t).trans (by nlinarith)⟩
    have hlo := (digitWindowSet_prob_bounds hψ_nonneg hK₀_16 hgood).1
    rw [Nat.floor_eq_zero.mpr (hbdd1 m_t), zero_add, Nat.cast_one, mul_one] at hlo
    have hlt := hM_z m_t (le_max_left M_z K₀)
    simp only [hgood, ↓reduceIte, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt
    linarith
  · push Not at hbdd1; obtain ⟨m₁, hm₁⟩ := hbdd1
    have hsq_sum : Summable (fun m : ℕ ↦ 8 / ((m : ℝ) ^ 2)) := by
      simpa only [div_eq_mul_inv, one_div] using
        (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 8
    refine hns_ap (Summable.of_norm_bounded_eventually ((hs_sub.mul_left 4).add hsq_sum) ?_)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max (max m₁ K₀) 1)] with m hm
    have hm_m₁ : m₁ ≤ m := (le_max_left m₁ K₀).trans ((le_max_left _ 1).trans hm)
    have hm_K₀ : K₀ ≤ m := (le_max_right m₁ K₀).trans ((le_max_left _ 1).trans hm)
    have hm_1 : 1 ≤ m := (le_max_right _ 1).trans hm
    have hψ_ge1 : 1 ≤ ψ (m * b + a) := hm₁.trans (hψ_mono (by nlinarith : m₁ * b + a ≤ m * b + a))
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (by linarith))]
    have hK_ge : K₀ ≤ m * b + a :=
      hm_K₀.trans ((Nat.le_mul_of_pos_right m hb).trans (Nat.le_add_right _ _))
    by_cases hlt8 : ψ (m * b + a) < ((m * b + a : ℕ) : ℝ) ^ 2 / 8
    · have hgood : goodIdx ψ K₀ b a (m * b + a) := ⟨hK_ge, hmod_all m, hlt8⟩
      simp only [hgood, ↓reduceIte]
      have hlo := (digitWindowSet_prob_bounds hψ_nonneg hK₀_16 hgood).1
      have hM1_le : ((⌊ψ (m * b + a)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ψ (m * b + a) := by
        have hfl := Nat.floor_le (hψ_nonneg (m * b + a)); push_cast; linarith
      have h1 : 1 / (4 * ψ (m * b + a)) ≤ 1 / (2 * ((⌊ψ (m * b + a)⌋₊ + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have h4 : 1 / ψ (m * b + a) = 4 * (1 / (4 * ψ (m * b + a))) := by
        field_simp [(by linarith : ψ (m * b + a) ≠ 0)]
      linarith [show 0 ≤ 8 / ((m : ℝ) ^ 2) by positivity]
    · push Not at hlt8
      have hm_le_K : (m : ℝ) ≤ (m * b + a : ℕ) := by exact_mod_cast (by nlinarith : m ≤ m * b + a)
      have hm2_le : (m : ℝ) ^ 2 / 8 ≤ ψ (m * b + a) := by
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_K 2]
      have h1 : 1 / ψ (m * b + a) ≤ 8 / ((m : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      have hnn_E : 0 ≤ 4 *
          (if goodIdx ψ K₀ b a (m * b + a) then P.real (digitWindowSet ψ (m * b + a)) else 0) := by
        split_ifs <;> positivity
      linarith

private lemma badPrefix_inter_digitWindow_le (ψ : ℕ → ℝ) {K : ℕ} (hK16 : 16 ≤ K) :
    let P := volume.restrict (Set.Ico (0 : ℝ) 1)
    P.real (badPrefixSet K ∩ digitWindowSet ψ K) ≤
      (416 / Real.log (K : ℝ)) * P.real (digitWindowSet ψ K) := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  let t : ℝ := (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ)
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hG_Bad : gaussMeasure.real (badPrefixSet K) ≤ 8 / Real.log (K : ℝ) := by
    have hstep : ∀ i ∈ Finset.Icc 1 (K - 1), gaussMeasure.real {x : ℝ | t ≤ (cfDigit x i : ℝ)} ≤
        8 / ((K : ℝ) * Real.log (K : ℝ)) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [← gaussMeasure_real_inter_Ico', show {x : ℝ | t ≤ (cfDigit x i : ℝ)} ∩ Set.Ico 0 1 =
        {x ∈ Set.Ico (0 : ℝ) 1 | t ≤ (cfDigit x i : ℝ)} by ext x; simp [and_comm]]
      refine (gaussMeasure_real_cfDigit_ge_le_four hi.1 ht_pos).trans_eq ?_
      change 4 / ((1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ)) = 8 / ((K : ℝ) * Real.log (K : ℝ))
      field_simp [hK_pos.ne', hlogK_pos.ne']; ring
    calc gaussMeasure.real (badPrefixSet K)
        ≤ ∑ _i ∈ Finset.Icc 1 (K - 1), (8 / ((K : ℝ) * Real.log (K : ℝ))) :=
          (measureReal_biUnion_finset_le (Finset.Icc 1 (K - 1)) _).trans (Finset.sum_le_sum hstep)
      _ = ((K - 1 : ℕ) : ℝ) * (8 / ((K : ℝ) * Real.log (K : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, show K - 1 + 1 - 1 = K - 1 by omega, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (8 / ((K : ℝ) * Real.log (K : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K 1)) (by positivity)
      _ = 8 / Real.log (K : ℝ) := by field_simp [hK_pos.ne', hlogK_pos.ne']
  let B1 : Set ℝ := {y : ℝ | ⌊ψ K⌋₊ + 1 ≤ cfDigit y 1 ∧ cfDigit y 1 < K ^ 2}
  have hB1_meas : MeasurableSet B1 :=
    (MeasurableSet.of_discrete (s := {n : ℕ | ⌊ψ K⌋₊ + 1 ≤ n ∧ n < K ^ 2})).preimage
      (measurable_cfDigit 1)
  have hE_pre : digitWindowSet ψ K = gaussMap^[(K - 1) + 0] ⁻¹' B1 := by
    ext x; have hdig : cfDigit x K = cfDigit (gaussMap^[K - 1] x) 1 := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, cfDigit_succ]
      simp [cfDigit_succ]
    simp only [digitWindowSet, B1, Nat.add_zero, mem_preimage, mem_ofPred_eq, hdig]
  have hpsi := abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le (K - 1) 0
    (measurableSet_badPrefixSet_digit K) hB1_meas
  rw [← hE_pre, pow_zero, mul_one, show gaussMeasure.real B1 =
    gaussMeasure.real (digitWindowSet ψ K) by
      rw [hE_pre, Nat.add_zero, measureReal_def, measureReal_def,
        (measurePreserving_gaussMap.iterate (K - 1)).measure_preimage hB1_meas.nullMeasurableSet]]
    at hpsi
  have hG_inter : gaussMeasure.real (badPrefixSet K ∩ digitWindowSet ψ K) ≤
      13 * gaussMeasure.real (badPrefixSet K) * gaussMeasure.real (digitWindowSet ψ K) := by
    linarith [(abs_le.mp hpsi).2]
  have hBad_m : MeasurableSet (badPrefixSet K) :=
    (digitSigmaAlgebra_le (K - 1)) _ (measurableSet_badPrefixSet_digit K)
  have hE_m : MeasurableSet (digitWindowSet ψ K) :=
    (tailSigmaAlgebra_le K) _ (measurableSet_digitWindowSet_tail ψ K)
  calc P.real (badPrefixSet K ∩ digitWindowSet ψ K)
      ≤ 2 * (13 * gaussMeasure.real (badPrefixSet K) * gaussMeasure.real (digitWindowSet ψ K)) :=
        ((restrict_Ico_gaussMeasure_bounds (hBad_m.inter hE_m)).1).trans
          (mul_le_mul_of_nonneg_left hG_inter zero_le_two)
    _ ≤ 2 * (13 * (8 / Real.log (K : ℝ)) * (2 * P.real (digitWindowSet ψ K))) := by
        have hGE := (restrict_Ico_gaussMeasure_bounds hE_m).2; gcongr
    _ = (416 / Real.log (K : ℝ)) * P.real (digitWindowSet ψ K) := by ring

private lemma tendsto_secondMoment_ratio_of_quasiDecorrelated
    {A A' : ℕ → Set ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hA'_meas : ∀ K, MeasurableSet (A' K)) (hA'_sub : ∀ K, A' K ⊆ A K)
    (hA_ns : ¬ Summable (fun K ↦ P.real (A K)))
    (hA'_ge_half : ∀ K, (1 / 2 : ℝ) * P.real (A K) ≤ P.real (A' K)) {c_bad : ℝ} (hc_bad : 0 < c_bad)
    (hA'_diff : ∀ K, P.real (A K) - P.real (A' K) ≤ (c_bad / Real.log (K : ℝ)) * P.real (A K))
    {C_pair θ : ℝ} (hC_pair : 0 ≤ C_pair) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hA_pair : ∀ L K, L < K →
      P.real (A K ∩ A L) ≤ P.real (A K) * P.real (A L) + C_pair * θ ^ (K - 1 - L) * P.real (A L)) :
    Filter.limsup (fun N : ℕ ↦ (∑ K ∈ Finset.Icc 1 N, P.real (A' K)) ^ 2 /
      ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, P.real (A' K ∩ A' L)) atTop = 1 := by
  let S_A : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, P.real (A K)
  let S_A' : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, P.real (A' K)
  let D_A' : ℕ → ℝ := fun N ↦ ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N, P.real (A' K ∩ A' L)
  have hSA_atTop := tendsto_sum_Icc_one_atTop_of_not_summable (fun _ ↦ measureReal_nonneg) hA_ns
  have hlog_top : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio_S : Tendsto (fun N : ℕ ↦ S_A' N / S_A N) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_const_nhds.div_atTop hlog_top : Tendsto (fun K : ℕ ↦ c_bad / Real.log K) atTop (𝓝 0))
      (ε / 3) (by positivity)
    let M : ℕ := max M₀ 2
    let C_pre : ℝ := ∑ K ∈ Finset.Icc 1 M, P.real (A K)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((eventually_ge_atTop M).and (hSA_atTop.eventually_ge_atTop (max 1 (3 * C_pre / ε))))
    refine ⟨N₁, fun N hN ↦ ?_⟩; obtain ⟨_, hSA_big⟩ := hN₁ N hN
    have hSA_pos : 0 < S_A N := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hSA_big)
    have hSA'_le : S_A' N ≤ S_A N := Finset.sum_le_sum fun K _ ↦ measureReal_mono (hA'_sub K)
    have hdiff_lt : S_A N - S_A' N < ε * S_A N := by
      have hunion : Finset.Icc 1 M ∪ Finset.Icc (M + 1) N = Finset.Icc 1 N := by
        ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) :=
        Finset.disjoint_left.mpr fun K h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
      rw [show S_A N - S_A' N = ∑ K ∈ Finset.Icc 1 N, (P.real (A K) - P.real (A' K)) by
        dsimp only [S_A, S_A']; rw [← Finset.sum_sub_distrib], ← hunion, Finset.sum_union hdisj]
      have hhead : ∑ K ∈ Finset.Icc 1 M, (P.real (A K) - P.real (A' K)) ≤ C_pre :=
        Finset.sum_le_sum fun K _ ↦ sub_le_self _ measureReal_nonneg
      have htail : ∑ K ∈ Finset.Icc (M + 1) N, (P.real (A K) - P.real (A' K)) ≤
          (ε / 3) * S_A N :=
        (Finset.sum_le_sum fun K hK ↦ by
          have hKM : M + 1 ≤ K := (Finset.mem_Icc.mp hK).1
          have hK2 : 2 ≤ K := (le_max_right M₀ 2).trans (by omega)
          have hlog_pos : 0 < Real.log (K : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < K))
          have hlt := hM₀ K ((le_max_left M₀ 2).trans (by omega))
          rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hc_bad hlog_pos)] at hlt
          exact (hA'_diff K).trans (mul_le_mul_of_nonneg_right hlt.le measureReal_nonneg)).trans
        ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
            fun _ _ _ ↦ measureReal_nonneg) (by positivity)))
      have hC_le : C_pre ≤ (ε / 3) * S_A N := by
        linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hSA_big)]
      linarith [mul_pos (by positivity : 0 < ε / 3) hSA_pos]
    rw [Real.dist_eq, show S_A' N / S_A N - 1 = -((S_A N - S_A' N) / S_A N) by
      field_simp [hSA_pos.ne']; ring, abs_neg,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hSA'_le) hSA_pos.le), div_lt_iff₀ hSA_pos]
    exact hdiff_lt
  let C_tot : ℝ := 1 + 2 * C_pair / (1 - θ)
  have hC_tot_pos : 0 < C_tot := by have : 0 < 1 - θ := sub_pos.mpr hθ.2; positivity
  have hDA'_bound : ∀ N : ℕ, D_A' N ≤ S_A N ^ 2 + C_tot * S_A N := fun N ↦ by
    have hgeom_sum : ∀ L ∈ Finset.Icc 1 N,
        ∑ K ∈ Finset.Icc 1 N, (if L < K then θ ^ (K - 1 - L) else 0) ≤ 1 / (1 - θ) := fun L _ ↦ by
      have hsub : Finset.Icc 1 N ⊆ Finset.range (L + 1 + N) := fun K hK ↦
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hK).2; omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
        split_ifs; exacts [pow_nonneg hθ.1.le _, le_rfl]).trans ?_
      rw [Finset.sum_range_add, Finset.sum_eq_zero fun K hK ↦ by
        rw [Finset.mem_range] at hK; simp [show ¬ L < K by omega], zero_add, one_div]
      have hgs := hasSum_geometric_of_lt_one hθ.1.le hθ.2
      have heq : ∑ x ∈ Finset.range N, (if L < L + 1 + x then θ ^ (L + 1 + x - 1 - L) else 0) =
          ∑ x ∈ Finset.range N, θ ^ x := Finset.sum_congr rfl fun x _ ↦ by
        simp [show L < L + 1 + x by omega]
      exact heq.le.trans ((hgs.summable.sum_le_tsum (Finset.range N) fun _ _ ↦
        pow_nonneg hθ.1.le _).trans_eq hgs.tsum_eq)
    have hpt : ∀ K L : ℕ, P.real (A' K ∩ A' L) ≤
        P.real (A K) * P.real (A L) + (if K = L then P.real (A K) else 0) +
          (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L) else 0) +
          (if K < L then C_pair * θ ^ (L - 1 - K) * P.real (A K) else 0) := fun K L ↦ by
      have hsub : P.real (A' K ∩ A' L) ≤ P.real (A K ∩ A L) :=
        measureReal_mono (inter_subset_inter (hA'_sub K) (hA'_sub L)) (measure_ne_top P _)
      rcases lt_trichotomy K L with hKL | rfl | hLK
      · simp only [hKL.ne, not_lt.mpr hKL.le, hKL, ↓reduceIte, add_zero]
        have hp := hA_pair K L hKL
        rw [Set.inter_comm, mul_comm (P.real (A L))] at hp; exact hsub.trans hp
      · simp only [lt_irrefl, ↓reduceIte, add_zero, Set.inter_self] at hsub ⊢
        exact hsub.trans (le_add_of_nonneg_left (mul_self_nonneg _))
      · simp only [hLK.ne', hLK, not_lt.mpr hLK.le, ↓reduceIte, add_zero]
        exact hsub.trans (hA_pair L K hLK)
    have hsum1 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        P.real (A K) * P.real (A L) = S_A N ^ 2 := by rw [sq, Finset.sum_mul_sum]
    have hsum2 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if K = L then P.real (A K) else 0) ≤ S_A N :=
      Finset.sum_le_sum fun K hK ↦ by rw [Finset.sum_ite_eq]; simp [hK]
    have hsum3 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L) else 0) ≤
        (C_pair / (1 - θ)) * S_A N := by
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun L ↦ (C_pair * P.real (A L)) * (1 / (1 - θ)))
        fun L hL ↦ ?_).trans_eq ?_
      · rw [show ∑ K ∈ Finset.Icc 1 N, (if L < K then C_pair * θ ^ (K - 1 - L) * P.real (A L)
            else 0) = (C_pair * P.real (A L)) * ∑ K ∈ Finset.Icc 1 N,
            (if L < K then θ ^ (K - 1 - L) else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
        exact mul_le_mul_of_nonneg_left (hgeom_sum L hL) (mul_nonneg hC_pair measureReal_nonneg)
      · dsimp only [S_A]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum4 : ∑ K ∈ Finset.Icc 1 N, ∑ L ∈ Finset.Icc 1 N,
        (if K < L then C_pair * θ ^ (L - 1 - K) * P.real (A K) else 0) ≤
        (C_pair / (1 - θ)) * S_A N := by rw [Finset.sum_comm]; exact hsum3
    have hle := Finset.sum_le_sum (s := Finset.Icc 1 N) fun K _ ↦
      Finset.sum_le_sum (s := Finset.Icc 1 N) fun L _ ↦ hpt K L
    simp only [Finset.sum_add_distrib] at hle
    calc D_A' N ≤ S_A N ^ 2 + S_A N + (C_pair / (1 - θ)) * S_A N +
            (C_pair / (1 - θ)) * S_A N := by linarith
      _ = S_A N ^ 2 + C_tot * S_A N := by dsimp only [C_tot]; ring
  have hratio_DA' : Tendsto (fun N : ℕ ↦ S_A' N ^ 2 / D_A' N) atTop (𝓝 1) := by
    let lo : ℕ → ℝ := fun N ↦ (S_A' N / S_A N) ^ 2 / (1 + C_tot / S_A N)
    have hlo_tend : Tendsto lo atTop (𝓝 1) := by
      have hden : Tendsto (fun N : ℕ ↦ 1 + C_tot / S_A N) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hSA_atTop)
      rw [show (1 : ℝ) = (1 : ℝ) ^ 2 / (1 + 0) by norm_num]
      exact (hratio_S.pow 2).div hden (by norm_num)
    have hev_lo : ∀ᶠ N : ℕ in atTop, lo N ≤ S_A' N ^ 2 / D_A' N := by
      filter_upwards [hSA_atTop.eventually_gt_atTop 0] with N hSA_pos
      have hSA'_pos : 0 < S_A' N := by
        have hhalf : (1 / 2 : ℝ) * S_A N ≤ S_A' N := by
          dsimp only [S_A, S_A']; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun K _ ↦ hA'_ge_half K
        linarith
      have hDA'_pos : 0 < D_A' N := lt_of_lt_of_le hSA'_pos (Finset.sum_le_sum fun K hK ↦ by
        simpa only [Set.inter_self] using Finset.single_le_sum
          (f := fun L ↦ P.real (A' K ∩ A' L)) (fun _ _ ↦ measureReal_nonneg) hK)
      have hSA_ne : S_A N ≠ 0 := hSA_pos.ne'
      have hden_eq : S_A N ^ 2 * (1 + C_tot / S_A N) = S_A N ^ 2 + C_tot * S_A N :=
        (by ring : S_A N ^ 2 * (1 + C_tot / S_A N) =
          S_A N ^ 2 + (C_tot / S_A N * S_A N) * S_A N).trans
          (by rw [div_mul_cancel₀ C_tot hSA_ne])
      rw [show lo N = S_A' N ^ 2 / (S_A N ^ 2 + C_tot * S_A N) by
        dsimp only [lo]; rw [div_pow, div_div, hden_eq]]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hDA'_pos (hDA'_bound N)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds
      hev_lo (Eventually.of_forall fun N ↦ div_sq_sum_le_one hA'_meas N)
  exact hratio_DA'.limsup_eq

private theorem ae_restrict_Ico_infinite_mod_cfPartQuotNat_aux {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 1 ≤ b) (hd : 2 ≤ d) {a c : ℕ} (ha : a < b) (hc : c < d) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a ∧ convDen α (K - 1) % d = c ∧ ψ K < (cfPartQuotNat α K : ℝ) ∧
        cfPartQuotNat α K < K ^ 2 ∧ ∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i ≤
          2 * (K : ℝ) * Real.log (K : ℝ)}.Infinite := by
  classical
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_restrict_Ico
  obtain ⟨⟨k_pos, _, _⟩, hns_ap⟩ :=
    not_summable_arithProg_of_monotone hψ_mono hψ_nonneg hψ_div hb ha
  obtain ⟨C_K, hC_K, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le hd
  let w_dc : ℝ := (admissibleModFiberCard d c : ℝ) / (admissibleModPairCard d : ℝ)
  have hw_pos : 0 < w_dc := div_pos (Nat.cast_pos.mpr (one_le_admissibleModFiberCard hd c))
    (Nat.cast_pos.mpr (by linarith [add_one_le_admissibleModPairCard hd]))
  have hexp_decay : Tendsto (fun K : ℕ ↦ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1))
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 2 ((one_lt_inv₀ hθ.1).mpr hθ.2)
    have hrew : (fun K : ℕ ↦ ((d : ℝ) * C_K / θ) * ((K : ℝ) ^ 2 / (θ⁻¹) ^ K)) =ᶠ[atTop]
        fun K : ℕ ↦ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1) := by
      filter_upwards [eventually_ge_atTop 1] with K hK1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK1
      rw [Nat.add_sub_cancel, inv_pow, div_inv_eq_mul, pow_succ]; field_simp [hθ.1.ne']; ring
    simpa only [mul_zero] using (h0.const_mul ((d : ℝ) * C_K / θ)).congr' hrew
  obtain ⟨K₁_raw, hK₁_raw⟩ := Metric.tendsto_atTop.mp hexp_decay w_dc hw_pos
  obtain ⟨K₂_raw, hK₂_raw⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1664 / w_dc))
  let K₀ : ℕ := max (max (max k_pos 16) K₁_raw) K₂_raw
  have hK₀_16 : 16 ≤ K₀ :=
    (le_max_right k_pos 16).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK₀_K₁ : K₁_raw ≤ K₀ := (le_max_right _ K₁_raw).trans (le_max_left _ _)
  have hK₀_K₂ : K₂_raw ≤ K₀ := le_max_right _ K₂_raw
  let A : ℕ → Set ℝ := modDigitEvent ψ K₀ b a d c
  let A' : ℕ → Set ℝ := refinedEvent ψ K₀ b a d c
  have hA_borel : ∀ K, MeasurableSet (A K) := fun K ↦
    (digitSigmaAlgebra_le K) _ (measurableSet_modDigitEvent_digit ψ K₀ (by omega) b a d c K)
  have hBad_borel : ∀ K, MeasurableSet (badPrefixSet K) := fun K ↦
    (digitSigmaAlgebra_le (K - 1)) _ (measurableSet_badPrefixSet_digit K)
  have hA'_borel : ∀ K, MeasurableSet (A' K) := fun K ↦ (hA_borel K).diff (hBad_borel K)
  have hF_inter_A_eq : ∀ (F : Set ℝ) (K : ℕ), goodIdx ψ K₀ b a K → P.real (F ∩ A K) =
      P.real (F ∩ {x : ℝ | convDen x (K - 1) % d = c % d} ∩ digitWindowSet ψ K) := fun F K hK ↦ by
    have hset : (F ∩ A K) ∩ Set.Ico 0 1 =
        (F ∩ {x : ℝ | convDen x (K - 1) % d = c % d} ∩ digitWindowSet ψ K) ∩ Set.Ico 0 1 := by
      ext x; simp only [A, modDigitEvent, hK, true_and, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨⟨hxF, hq, hxE⟩, hx01⟩ ↦ ⟨⟨⟨hxF, ?_⟩, hxE⟩, hx01⟩,
        fun ⟨⟨⟨hxF, hq⟩, hxE⟩, hx01⟩ ↦ ⟨⟨hxF, ?_, hxE⟩, hx01⟩⟩
      · rwa [← cfDenSeq_cfDigit_eq_convDen_of_mem_Ico hx01, Nat.mod_eq_of_lt hc]
      · rwa [cfDenSeq_cfDigit_eq_convDen_of_mem_Ico hx01, ← Nat.mod_eq_of_lt hc]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico,
      Measure.restrict_apply' measurableSet_Ico, hset]
  have hA_single : ∀ K : ℕ, goodIdx ψ K₀ b a K →
      |P.real (A K) - w_dc * P.real (digitWindowSet ψ K)| ≤ (d : ℝ) * C_K * θ ^ (K - 1) := by
    intro K hK; have hK16 : 16 ≤ K := hK₀_16.trans hK.1
    have hEK : MeasurableSet[tailSigmaAlgebra (0 + (K - 1) + 1)] (digitWindowSet ψ K) := by
      rw [show 0 + (K - 1) + 1 = K by omega]; exact measurableSet_digitWindowSet_tail ψ K
    have hm := hmix 0 (K - 1) (MeasurableSet.univ : MeasurableSet[digitSigmaAlgebra 0] univ) hEK c
    have heq := hF_inter_A_eq univ K hK; rw [univ_inter] at heq
    simpa only [zero_add, heq, probReal_univ, mul_one, mul_assoc] using hm
  have hEA_le : ∀ K : ℕ, goodIdx ψ K₀ b a K →
      P.real (digitWindowSet ψ K) ≤ (2 / w_dc) * P.real (A K) := fun K hK ↦ by
    have hd_lt := hK₁_raw K (hK₀_K₁.trans hK.1)
    have hnn : 0 ≤ (d : ℝ) * C_K * (K : ℝ) ^ 2 * θ ^ (K - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hC_K.le) (sq_nonneg _))
        (pow_nonneg hθ.1.le _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd_lt
    have hK16 : 16 ≤ K := hK₀_16.trans hK.1
    have herr_le : (d : ℝ) * C_K * θ ^ (K - 1) ≤ (w_dc / 2) * (2 / ((K : ℝ) ^ 2)) := by
      rw [show (w_dc / 2) * (2 / ((K : ℝ) ^ 2)) = w_dc / ((K : ℝ) ^ 2) by ring,
        le_div_iff₀ (by positivity)]; linarith
    have herr_E := herr_le.trans (mul_le_mul_of_nonneg_left
      (digitWindowSet_prob_bounds hψ_nonneg hK₀_16 hK).2 (by positivity))
    have hge : (w_dc / 2) * P.real (digitWindowSet ψ K) ≤ P.real (A K) := by
      linarith [(abs_le.mp (hA_single K hK)).1]
    calc P.real (digitWindowSet ψ K)
        = (2 / w_dc) * ((w_dc / 2) * P.real (digitWindowSet ψ K)) := by field_simp [hw_pos.ne']
      _ ≤ (2 / w_dc) * P.real (A K) := mul_le_mul_of_nonneg_left hge (by positivity)
  have hA_pair : ∀ L K : ℕ, L < K → P.real (A K ∩ A L) ≤
      P.real (A K) * P.real (A L) + 2 * (d : ℝ) * C_K * θ ^ (K - 1 - L) * P.real (A L) := by
    intro L K hLK; by_cases hK : goodIdx ψ K₀ b a K
    · by_cases hL : goodIdx ψ K₀ b a L
      · have hEK : MeasurableSet[tailSigmaAlgebra (L + (K - 1 - L) + 1)] (digitWindowSet ψ K) := by
          rw [show L + (K - 1 - L) + 1 = K by omega]; exact measurableSet_digitWindowSet_tail ψ K
        have hm := hmix L (K - 1 - L)
          (measurableSet_modDigitEvent_digit ψ K₀ (by omega) b a d c L) hEK c
        rw [show L + (K - 1 - L) = K - 1 by omega] at hm
        rw [Set.inter_comm (A K) (A L), hF_inter_A_eq (A L) K hK]
        have h1 := (abs_le.mp hm).2
        have hpow : θ ^ (K - 1) ≤ θ ^ (K - 1 - L) :=
          pow_le_pow_of_le_one hθ.1.le hθ.2.le (Nat.sub_le (K - 1) L)
        have hdC_nn : 0 ≤ (d : ℝ) * C_K := mul_nonneg (Nat.cast_nonneg d) hC_K.le
        have h2 : w_dc * P.real (digitWindowSet ψ K) ≤
            P.real (A K) + (d : ℝ) * C_K * θ ^ (K - 1 - L) := by
          linarith [(abs_le.mp (hA_single K hK)).1, mul_le_mul_of_nonneg_left hpow hdC_nn]
        have h3 := mul_le_mul_of_nonneg_left h2 (measureReal_nonneg (μ := P) (s := A L))
        linarith
      · simp [A, modDigitEvent, hL]
    · have hnn : 0 ≤ 2 * (d : ℝ) * C_K * θ ^ (K - 1 - L) * P.real (A L) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hC_K.le)
          (pow_nonneg hθ.1.le _)) measureReal_nonneg
      simpa [A, modDigitEvent, hK] using hnn
  have hA'_diff_eq : ∀ K : ℕ, P.real (A' K) = P.real (A K) - P.real (A K ∩ badPrefixSet K) :=
    fun K ↦ by
      have hsub : A K ∩ badPrefixSet K ⊆ A K := inter_subset_left
      have hm_i : MeasurableSet (A K ∩ badPrefixSet K) := (hA_borel K).inter (hBad_borel K)
      rw [show A' K = A K \ (A K ∩ badPrefixSet K) by
          ext x; simp only [A', refinedEvent, Set.mem_sdiff, mem_inter_iff]; tauto,
        measureReal_def, measure_sdiff hsub hm_i.nullMeasurableSet (measure_ne_top P _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top P _),
        ← measureReal_def, ← measureReal_def]
  have hBad_inter_le : ∀ K : ℕ,
      P.real (A K) - P.real (A' K) ≤ ((832 / w_dc) / Real.log (K : ℝ)) * P.real (A K) := fun K ↦ by
    rw [show P.real (A K) - P.real (A' K) = P.real (A K ∩ badPrefixSet K) by
      linarith [hA'_diff_eq K]]
    by_cases hK : goodIdx ψ K₀ b a K
    · have hK16 : 16 ≤ K := hK₀_16.trans hK.1
      have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
      have hsub_E : A K ∩ badPrefixSet K ⊆ badPrefixSet K ∩ digitWindowSet ψ K := by
        rintro x ⟨hxA, hxB⟩; exact ⟨hxB, hxA.2⟩
      calc P.real (A K ∩ badPrefixSet K)
          ≤ (416 / Real.log (K : ℝ)) * P.real (digitWindowSet ψ K) :=
            (measureReal_mono hsub_E).trans (badPrefix_inter_digitWindow_le ψ hK16)
        _ ≤ (416 / Real.log (K : ℝ)) * ((2 / w_dc) * P.real (A K)) :=
            mul_le_mul_of_nonneg_left (hEA_le K hK) (by positivity)
        _ = ((832 / w_dc) / Real.log (K : ℝ)) * P.real (A K) := by
            field_simp [hw_pos.ne', hlogK_pos.ne']; ring
    · simp [A, modDigitEvent, hK]
  have hA'_ge_half : ∀ K : ℕ, (1 / 2 : ℝ) * P.real (A K) ≤ P.real (A' K) := fun K ↦ by
    by_cases hK : goodIdx ψ K₀ b a K
    · have hlog_ge : 1664 / w_dc ≤ Real.log (K : ℝ) := hK₂_raw K (hK₀_K₂.trans hK.1)
      have hlog_pos : 0 < Real.log (K : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
      have hcoef : (832 / w_dc) / Real.log (K : ℝ) ≤ 1 / 2 := by
        have h2w : 1664 / w_dc = 2 * (832 / w_dc) := by ring
        rw [div_le_iff₀ hlog_pos]; linarith
      linarith [(hBad_inter_le K).trans (mul_le_mul_of_nonneg_right hcoef measureReal_nonneg)]
    · simp [A, A', refinedEvent, modDigitEvent, hK]
  have hE_ns := not_summable_digitWindowSet_prob hψ_mono hψ_nonneg hb ha hK₀_16 hns_ap
  have hA_ns : ¬ Summable (fun K ↦ P.real (A K)) := fun hsA ↦
    hE_ns (Summable.of_nonneg_of_le
      (fun _ ↦ by split_ifs; exacts [measureReal_nonneg, le_rfl])
      (fun K ↦ by
        split_ifs with hK
        · exact hEA_le K hK
        · exact mul_nonneg (by positivity) measureReal_nonneg)
      (hsA.mul_left (2 / w_dc)))
  have hA'_ns : ¬ Summable (fun K ↦ P.real (A' K)) := fun hsA' ↦
    hA_ns (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun K ↦ by linarith [hA'_ge_half K]) (hsA'.mul_left 2))
  have hP_limsup : P (Filter.limsup A' atTop) = 1 := erdosRenyi_borelCantelli hA'_borel hA'_ns
    (tendsto_secondMoment_ratio_of_quasiDecorrelated hA'_borel (fun _ ↦ sdiff_subset) hA_ns
      hA'_ge_half (by positivity) hBad_inter_le (by positivity) hθ hA_pair)
  have hae_A' : ∀ᵐ α ∂P, ∃ᶠ K in atTop, α ∈ A' K := by
    have hmeas_ls : MeasurableSet (Filter.limsup A' atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun K ↦ MeasurableSet.iUnion fun _ ↦ hA'_borel K
    have hae_mem : ∀ᵐ α ∂P, α ∈ Filter.limsup A' atTop :=
      ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_ls).mpr hP_limsup)
    refine hae_mem.mono fun α hα ↦ ?_; rw [Filter.limsup_eq_iInf_iSup_of_nat] at hα
    change α ∈ ⋂ n : ℕ, ⋃ i ≥ n, A' i at hα
    exact frequently_atTop.mpr fun n ↦ by
      simpa only [mem_iInter, mem_iUnion, exists_prop] using mem_iInter.mp hα n
  filter_upwards [ae_restrict_mem measurableSet_Ico, hae_A',
    ae_restrict_Ico_tendsto_trimmedPartQuotSum_div] with α hα01 hfreq hdv
  have hlog2_32 : (1 : ℝ) < (3 / 2) * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hev_dv : ∀ᶠ m : ℕ in atTop,
      (trimmedPartQuotSum α m : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
    filter_upwards [hdv.eventually (gt_mem_nhds hlog2_32), eventually_ge_atTop 2] with m hm hm2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden_pos : 0 < (m : ℝ) * Real.log (m : ℝ) / Real.log 2 :=
      div_pos (mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hm2))) hlog2_pos
    have h1 := (div_lt_iff₀ hden_pos).mp hm
    have h2 : (3 / 2 : ℝ) * Real.log 2 * ((m : ℝ) * Real.log (m : ℝ) / Real.log 2) =
        (3 / 2 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by field_simp [hlog2_pos.ne']
    linarith
  obtain ⟨M_dv, hM_dv⟩ := eventually_atTop.mp hev_dv; rw [← Nat.frequently_atTop_iff_infinite]
  refine (hfreq.and_eventually (eventually_ge_atTop (M_dv + 3))).mono ?_
  rintro K ⟨⟨⟨⟨hK_good, hq_mod⟩, hdig_lo, hdig_hi⟩, hαnB⟩, hK_dv⟩
  have hK16 : 16 ≤ K := hK₀_16.trans hK_good.1
  have hK1 : 1 ≤ K := by omega
  have hq_conv : convDen α (K - 1) % d = c := by
    rwa [← cfDenSeq_cfDigit_eq_convDen_of_mem_Ico hα01]
  have haK_eq := cfPartQuotNat_eq_cfDigit_of_mem_Ico' hα01 hK1
  have hψ_lt_aK : ψ K < (cfPartQuotNat α K : ℝ) := by
    rw [haK_eq]; exact (lt_cast_iff_floor_add_one_le (hψ_nonneg K) (cfDigit α K)).mpr hdig_lo
  have hsum_le : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) ≤
      2 * (K : ℝ) * Real.log (K : ℝ) := by
    have hKm1_pos : 1 ≤ K - 1 := by omega
    obtain ⟨i₀, hi₀, _, htrim_eq⟩ := exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α hKm1_pos
    have hsum_split : ((∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i : ℕ) : ℝ) =
        (trimmedPartQuotSum α (K - 1) : ℝ) + (cfPartQuotNat α i₀ : ℝ) := by
      have hnat := (Finset.sum_erase_add (Finset.Icc 1 (K - 1)) (cfPartQuotNat α) hi₀).symm
      rw [← htrim_eq] at hnat; exact_mod_cast hnat
    have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K 1)
    have htrim_K : (trimmedPartQuotSum α (K - 1) : ℝ) ≤
        (3 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by
      have h1 := hM_dv (K - 1) (by omega)
      have h2 : ((K - 1 : ℕ) : ℝ) * Real.log ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) :=
        mul_le_mul hKm1_le (Real.log_le_log (Nat.cast_pos.mpr hKm1_pos) hKm1_le)
          (Real.log_nonneg (by exact_mod_cast hKm1_pos)) (Nat.cast_nonneg K)
      linarith
    have hi₀_bound : (cfPartQuotNat α i₀ : ℝ) < (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) := by
      have hnot_mem : α ∉ {x : ℝ |
          (1 / 2 : ℝ) * (K : ℝ) * Real.log (K : ℝ) ≤ (cfDigit x i₀ : ℝ)} :=
        fun hm ↦ hαnB (mem_iUnion₂.mpr ⟨i₀, hi₀, hm⟩)
      rw [mem_ofPred_eq, not_le] at hnot_mem
      rwa [cfPartQuotNat_eq_cfDigit_of_mem_Ico' hα01 (Finset.mem_Icc.mp hi₀).1]
    linarith
  exact ⟨hK1, hK_good.2.1, hq_conv, hψ_lt_aK, haK_eq ▸ hdig_hi, hsum_le⟩

/-! ### 5. Lemma 3.8 and Strengthened Borel–Bernstein Dichotomy -/

/-- Refined Borel–Bernstein divergence for arbitrary positive moduli `1 ≤ b` and `1 ≤ d`,
including quadratic single-digit control and `2 K log K` prefix-sum control. -/
theorem ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 1 ≤ b) (hd : 1 ≤ d) {a c : ℕ} (ha : a < b) (hc : c < d) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a ∧ convDen α (K - 1) % d = c ∧ ψ K < (cfPartQuotNat α K : ℝ) ∧
        cfPartQuotNat α K < K ^ 2 ∧ ∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i ≤
          2 * (K : ℝ) * Real.log (K : ℝ)}.Infinite := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hc0 : c = 0 := by omega
    subst hc0
    refine (ae_restrict_Ico_infinite_mod_cfPartQuotNat_aux hψ_mono hψ_nonneg hψ_div hb
      (le_refl 2) ha (by omega : 1 < 2)).mono fun α hinf ↦ hinf.mono fun K hK ↦ ?_
    exact ⟨hK.1, hK.2.1, Nat.mod_one _, hK.2.2.2.1, hK.2.2.2.2.1, hK.2.2.2.2.2⟩
  · exact ae_restrict_Ico_infinite_mod_cfPartQuotNat_aux hψ_mono hψ_nonneg hψ_div hb hd2 ha hc

/-- **Refined Borel–Bernstein divergence with simultaneous congruences**: for `2 ≤ b` and `2 ≤ d`,
divergence `∑ 1 / ψ(k + 1) = ∞` yields a.e. infinitely many indices `K` with `K ≡ a (mod b)`,
`q_{K-1}(α) ≡ c (mod d)`, `ψ(K) < a_K(α) < K^2`, and `∑_{i=1}^{K-1} a_i(α) ≤ 2 K log K`. -/
theorem ae_restrict_Ico_infinite_mod_cfPartQuotNat {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 2 ≤ b) (hd : 2 ≤ d) {a c : ℕ} (ha : a < b) (hc : c < d) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a ∧ convDen α (K - 1) % d = c ∧ ψ K < (cfPartQuotNat α K : ℝ) ∧
        cfPartQuotNat α K < K ^ 2 ∧ ∑ i ∈ Finset.Icc 1 (K - 1), cfPartQuotNat α i ≤
          2 * (K : ℝ) * Real.log (K : ℝ)}.Infinite :=
  ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le hψ_mono hψ_nonneg hψ_div
    (by omega) (by omega) ha hc

/-- **Divergent half of the congruence Borel–Bernstein law**: divergence `∑ 1 / ψ(k + 1) = ∞`
yields infinitely many exceedances `ψ(K) < a_K(α)` in every residue class `K ≡ a (mod b)`,
`q_{K-1}(α) ≡ c (mod d)`. -/
theorem ae_restrict_Ico_infinite_mod_cfPartQuotNat_gt {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_nonneg : ∀ k, 0 ≤ ψ k) (hψ_div : ¬ Summable (fun k ↦ 1 / ψ (k + 1))) {b d : ℕ}
    (hb : 1 ≤ b) (hd : 1 ≤ d) (a c : ℕ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a % b ∧ convDen α (K - 1) % d = c % d ∧
        ψ K < (cfPartQuotNat α K : ℝ)}.Infinite := by
  refine (ae_restrict_Ico_infinite_mod_cfPartQuotNat_of_one_le hψ_mono hψ_nonneg hψ_div hb hd
    (Nat.mod_lt a hb) (Nat.mod_lt c hd)).mono fun α hinf ↦ hinf.mono fun K hK ↦ ?_
  exact ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1⟩

/-- **Convergent half of the congruence Borel–Bernstein law**: convergence `∑ 1 / ψ(k + 1) < ∞`
yields a.e. finitely many exceedances along residue classes. -/
theorem ae_restrict_Ico_finite_mod_cfPartQuotNat_gt {ψ : ℕ → ℝ}
    (hψ_pos : ∀ k, 1 ≤ k → 0 < ψ k) (hψ_sum : Summable (fun k ↦ 1 / ψ (k + 1))) (b d a c : ℕ) :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a % b ∧ convDen α (K - 1) % d = c % d ∧
        ψ K < (cfPartQuotNat α K : ℝ)}.Finite := by
  have hs0 : Summable (fun n : ℕ ↦ 1 / ψ n) := (_root_.summable_nat_add_iff 1).mp hψ_sum
  filter_upwards [ae_restrict_mem measurableSet_Ico,
    ae_eventually_cfDigit_lt_of_summable hψ_pos hs0] with α hα01 ⟨_, hev⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine (Set.finite_Iio (max N₀ 1)).subset fun K hK ↦ ?_
  rw [mem_Iio]; by_contra hge
  have hlt := hN₀ K ((le_max_left N₀ 1).trans (not_lt.mp hge))
  rw [← cfPartQuotNat_eq_cfDigit_of_mem_Ico' hα01 hK.1] at hlt; linarith [hK.2.2.2]

/-- **Congruence Borel–Bernstein zero–one dichotomy**: for monotone `ψ > 0` on `K ≥ 1`, the
residue-class exceedance set is a.e. infinite iff `∑ 1 / ψ(k + 1) = ∞`. -/
theorem ae_restrict_Ico_infinite_iff_mod_cfPartQuotNat_gt {ψ : ℕ → ℝ} (hψ_mono : Monotone ψ)
    (hψ_pos : ∀ k, 1 ≤ k → 0 < ψ k) {b d : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (a c : ℕ) :
    (∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
      {K : ℕ | 1 ≤ K ∧ K % b = a % b ∧ convDen α (K - 1) % d = c % d ∧
        ψ K < (cfPartQuotNat α K : ℝ)}.Infinite) ↔
      ¬ Summable (fun k ↦ 1 / ψ (k + 1)) := by
  let ψ' : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ψ k
  have hψ'_mono : Monotone ψ' := fun i j hij ↦ by
    rcases i with _ | i <;> rcases j with _ | j
    · simp [ψ']
    · simp [ψ', (hψ_pos (j + 1) (by omega)).le]
    · omega
    · simp [ψ', hψ_mono hij]
  have hψ'_nn : ∀ k, 0 ≤ ψ' k := fun k ↦ by
    rcases k with _ | k
    · simp [ψ']
    · simpa [ψ'] using (hψ_pos (k + 1) (by omega)).le
  refine ⟨fun hae hs ↦ ?_, fun hns ↦ ?_⟩
  · have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      isProbabilityMeasure_restrict_Ico
    obtain ⟨α, hinf, hfin⟩ :=
      (hae.and (ae_restrict_Ico_finite_mod_cfPartQuotNat_gt hψ_pos hs b d a c)).exists
    exact hfin.not_infinite hinf
  · rw [show (fun k ↦ 1 / ψ (k + 1)) = fun k ↦ 1 / ψ' (k + 1) by ext k; simp [ψ']] at hns
    refine (ae_restrict_Ico_infinite_mod_cfPartQuotNat_gt hψ'_mono hψ'_nn hns hb hd a c).mono
      fun α hinf ↦ hinf.mono fun K hK ↦ ?_
    have hK0 : K ≠ 0 := by have := hK.1; omega
    exact ⟨hK.1, hK.2.1, hK.2.2.1, by simpa only [ψ', hK0, ↓reduceIte] using hK.2.2.2⟩

end Papers.arxiv_2303_15992
