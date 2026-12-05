module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_07264.Distributions
public import Papers.arxiv_2309_07264.Thresholds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Achievability Analysis of Tropical DD (`arXiv:2309.07264v2`, Section 6)

Formalization of the finite-sample and asymptotic achievability analysis of the Tropical DD
algorithm from Section 6 of *Small Error Algorithms for Tropical Group Testing* by Paligadu,
Johnson, and Aldridge (`arXiv:2309.07264v2`, `revised.tex`,
lines 686–707 and 797–923), together with the Section 2 scaling specialization (`revised.tex`,
lines 171–172).

## Main declarations

- **`\label{lem:PerrDDubfull}` erratum disproof & joint repair**:
  `exists_not_cond_ddWitnessCount_eq_zero_le_exp`,
  `bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_intruding_le`.
- **Expected intruding non-defectives & tail bound**:
  `integral_intrudingNondefCount_eq`, `integral_intrudingNondefCount_le`,
  `bernoulliDesignMeasure_real_intruding_gt_le`.
- **Finite-sample and asymptotic DD achievability**:
  `dd_decoderErrorProb_le_of_thresholds`, `tendsto_dd_decoderErrorProb`,
  `dd_decoderErrorProb_section2_scaling`.
- **Uniform defectivity and optimal `\nu`**:
  `uniform_ddTLevel_le_top`, `uniform_ddTAchieve_eq_top`,
  `uniform_ddTAchieve_section2_eventually_eq_top`, `dd_opt_nu_le`, `dd_opt_nu_eq_iff`,
  `tendsto_uniform_dd_opt_coeff`, `tendsto_uniform_ddTLevel_top_div`.
- **Non-vacuity benchmark witness**: `ddAchievability_benchmark_witness`.

## Source correspondence

- `revised.tex` lines 797–820:
  `exists_not_cond_ddWitnessCount_eq_zero_le_exp`,
  `bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_intruding_le`.
- `revised.tex` lines 856–885:
  `integral_intrudingNondefCount_eq`, `integral_intrudingNondefCount_le`,
  `bernoulliDesignMeasure_real_intruding_gt_le`.
- `revised.tex` lines 686–696, 891–923:
  `dd_decoderErrorProb_le_of_thresholds`, `tendsto_dd_decoderErrorProb`,
  `dd_decoderErrorProb_section2_scaling`.
- `revised.tex` lines 698–707:
  `uniform_ddTLevel_le_top`, `uniform_ddTAchieve_eq_top`,
  `uniform_ddTAchieve_section2_eventually_eq_top`, `dd_opt_nu_le`, `dd_opt_nu_eq_iff`,
  `tendsto_uniform_dd_opt_coeff`, `tendsto_uniform_ddTLevel_top_div`.

## Formalization Notes

- **`revised.tex` lines 729–733, 797–820**: The proof of
  `lem:PerrDDubfull` at line 811 writes
  `\mathbb{P}(L_{r,s} = 0 \mid G_r = g_r) = \sum_{m=0}^T \mathbb{P}(M_{r,s} = m)`
  `\mathbb{P}(L_{r,s} = 0 \mid G_r = g_r, M_{r,s} = m)`,
  implicitly treating `M_{r,s}` and `G_r` as independent. In fact, `M_{r,s}` and `G_r` are
  negatively correlated because sole-defective tests at level `r` prevent higher-level outcomes
  that would eliminate intruding non-defectives. At `d = 1, T = 1, N = 2, K = ![1]`,
  `u₀ = ![0, ⊤], p = 1/2, gStar = 0`, `{G_0 ≤ 0}` forces the single test to have outcome `⊤`, so
  `M_{0,0} = 0` and `\mathbb{P}(L_{0,0} = 0 \mid G_0 ≤ 0) = 1 > \exp(-1/2)`
  (`exists_not_cond_ddWitnessCount_eq_zero_le_exp`). Replacing the conditional bound in
  `\eqref{eq:firstpart}` by the joint bound
  `\mathbb{P}(L_{r,s} = 0 \wedge G_r \le g_r^*) \le \exp(-q_{r,1}(1 - p g_r^*) T)`
  (`bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_intruding_le`) avoids conditioning on
  `G_r \le g_r^*` and restores `thm:DDachievability` completely.
-/

open MeasureTheory ProbabilityTheory Filter Real PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_07264

@[expose] public section

/-! ### `\label{lem:PerrDDubfull}` erratum disproof and joint repair -/

/-- Counterexample showing negative dependence between `M_{r,s}` and `G_r`:
for `d = 1, T = 1, N = 2, K = ![1], u₀ = ![0, ⊤], p = 1/2, gStar = 0`, the conditioning event
`{G_0 ≤ 0}` has positive probability `1/2`, yet
`\mathbb{P}(L_{0,0} = 0 \mid G_0 ≤ 0) = 1 > exp(-1/2)`. -/
theorem exists_not_cond_ddWitnessCount_eq_zero_le_exp :
    let K : Fin 1 → ℕ := ![1]
    let u₀ : Fin 2 → DefectivityLevel 1 := ![(0 : DefectivityLevel 1), ⊤]
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let gStar : ℝ := 0
    u₀ ∈ defectiveVectors 1 2 K ∧ u₀ 0 = ((0 : Fin 1) : DefectivityLevel 1) ∧
      bernoulliDesignMeasure 1 2 p {x : TestMatrix 1 2 |
        (intrudingNondefCount x u₀ (0 : DefectivityLevel 1) : ℝ) ≤ gStar} ≠ 0 ∧
      Real.exp (-(soleDefectiveProb K (p : ℝ) 0 * (1 - (p : ℝ) * gStar) * (1 : ℕ))) <
        ((bernoulliDesignMeasure 1 2 p)[| {x : TestMatrix 1 2 |
          (intrudingNondefCount x u₀ (0 : DefectivityLevel 1) : ℝ) ≤ gStar}]).real
          {x : TestMatrix 1 2 | ddWitnessCount x u₀ 0 = 0} := by
  intro K u₀ p gStar
  have hu₀ : u₀ ∈ defectiveVectors 1 2 K := by decide
  have hir : u₀ 0 = ((0 : Fin 1) : DefectivityLevel 1) := rfl
  let A : Set (TestMatrix 1 2) :=
    {x | (intrudingNondefCount x u₀ (0 : DefectivityLevel 1) : ℝ) ≤ gStar}
  let B : Set (TestMatrix 1 2) := {x | ddWitnessCount x u₀ 0 = 0}
  have hsub : A ⊆ B := by
    intro x hx
    simp only [Set.mem_ofPred_eq, gStar, A, B] at hx ⊢
    have hx_nat : intrudingNondefCount x u₀ (0 : DefectivityLevel 1) ≤ 0 := by exact_mod_cast hx
    rcases h00 : x 0 0 with _ | _ <;> rcases h01 : x 0 1 with _ | _ <;>
      (have hxeq : x = ![![x 0 0, x 0 1]] := by
        ext t i; fin_cases t; fin_cases i <;> simp) <;>
      rw [hxeq, h00, h01] at hx_nat ⊢ <;> revert hx_nat <;> decide
  have hPA_pos : 0 < (bernoulliDesignMeasure 1 2 p).real A := by
    let x₀ : TestMatrix 1 2 := ![![false, true]]
    have hx₀ : x₀ ∈ A := by
      simp only [Set.mem_ofPred_eq, gStar, A]
      exact_mod_cast (by decide : intrudingNondefCount x₀ u₀ (0 : DefectivityLevel 1) ≤ 0)
    have hpt : 0 < (bernoulliDesignMeasure 1 2 p).real {x₀} := by
      rw [bernoulliDesignMeasure_real_singleton]
      norm_num [Fin.prod_univ_one, Fin.prod_univ_two, x₀, p]
    exact hpt.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hx₀))
  have hPA_ne : bernoulliDesignMeasure 1 2 p A ≠ 0 := by
    intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hPA_pos; exact lt_irrefl 0 hPA_pos
  have hcond_eq : ((bernoulliDesignMeasure 1 2 p)[| A]).real B = 1 := by
    rw [measureReal_def, cond_apply MeasurableSet.of_discrete, Set.inter_eq_left.mpr hsub,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
      inv_mul_cancel₀ hPA_pos.ne']
  have hexp_lt :
      Real.exp (-(soleDefectiveProb K (p : ℝ) 0 * (1 - (p : ℝ) * gStar) * (1 : ℕ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hq : soleDefectiveProb K (p : ℝ) 0 = 1 / 2 := by
      rw [soleDefectiveProb_eq_of_pos (p : ℝ) (by decide : 1 ≤ K 0)]
      norm_num [K, p]
    simp [hq, gStar]
  exact ⟨hu₀, hir, hPA_ne, hcond_eq ▸ hexp_lt⟩

/-- Unconditional joint upper bound on `{L_{r,s} = 0 ∧ G_r ≤ gStar}`:
for any `u₀ ∈ defectiveVectors d N K`, defective item `i` at level `r`, and real threshold `gStar`,
`\mathbb{P}(L_{r,s} = 0 \wedge G_r \le g_r^*) \le \exp(-q_{r,1} (1 - p g_r^*) T)`. -/
theorem bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_intruding_le {T N d : ℕ} [NeZero d]
    {K : Fin d → ℕ} {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K)
    (p : unitInterval) {i : Fin N} {r : Fin d} (hir : u₀ i = (r : DefectivityLevel d))
    (gStar : ℝ) :
    (bernoulliDesignMeasure T N p).real
        {x | ddWitnessCount x u₀ i = 0 ∧
          (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} ≤
      Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (T : ℝ))) := by
  by_cases hg0 : gStar < 0
  · have hemp : {x : TestMatrix T N | ddWitnessCount x u₀ i = 0 ∧
        (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; linarith [Nat.cast_nonneg (α := ℝ)
        (intrudingNondefCount x u₀ (r : DefectivityLevel d))]
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  push Not at hg0
  by_cases hpg : 1 ≤ (p : ℝ) * gStar
  · have hexp_ge : 1 ≤
        Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (T : ℝ))) := by
      rw [Real.one_le_exp_iff]
      have hq : 0 ≤ soleDefectiveProb K (p : ℝ) r := soleDefectiveProb_nonneg K p.2.1 p.2.2 r
      have hnonneg : 0 ≤ soleDefectiveProb K (p : ℝ) r * ((p : ℝ) * gStar - 1) * (T : ℝ) :=
        mul_nonneg (mul_nonneg hq (by linarith)) (Nat.cast_nonneg T)
      linarith [show -(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (T : ℝ)) =
        soleDefectiveProb K (p : ℝ) r * ((p : ℝ) * gStar - 1) * (T : ℝ) by ring]
    have hprob_le : (bernoulliDesignMeasure T N p).real
        {x | ddWitnessCount x u₀ i = 0 ∧
          (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact hprob_le.trans hexp_ge
  push Not at hpg
  let P := bernoulliDesignMeasure T N p
  have hP_fin : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let M : TestMatrix T N → ℕ := fun x ↦ soleDefectiveTestCount x u₀ i
  let G : TestMatrix T N → ℕ := fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)
  let L : TestMatrix T N → ℕ := fun x ↦ ddWitnessCount x u₀ i
  let Gset : Finset ℕ := (Finset.Iic (N - ∑ s, K s)).filter fun g ↦ (g : ℝ) ≤ gStar
  have hpart : {x : TestMatrix T N | L x = 0 ∧ (G x : ℝ) ≤ gStar} =
      ⋃ m ∈ Finset.Iic T, ⋃ g ∈ Gset, {x | M x = m ∧ G x = g ∧ L x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Iic, Finset.mem_filter, Gset]
    refine ⟨fun ⟨hL, hG⟩ ↦ ?_, fun ⟨m, _, g, ⟨_, hg⟩, hM, hG, hL⟩ ↦ ⟨hL, hG ▸ hg⟩⟩
    have hM_le : M x ≤ T := by
      rw [show M x = soleDefectiveTestCount x u₀ i from rfl, soleDefectiveTestCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    have hG_le : G x ≤ N - ∑ s, K s := by
      rw [show G x = intrudingNondefCount x u₀ (r : DefectivityLevel d) from rfl,
        ← card_nondefectiveSet_of_mem_defectiveVectors hu₀]
      exact intrudingNondefCount_le_card_nondefective x u₀ _
    exact ⟨M x, hM_le, G x, ⟨hG_le, hG⟩, rfl, rfl, hL⟩
  have hdisjM : (Finset.Iic T : Set ℕ).PairwiseDisjoint fun m ↦
      ⋃ g ∈ Gset, {x : TestMatrix T N | M x = m ∧ G x = g ∧ L x = 0} := by
    intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_iUnion] at hx1 hx2
    obtain ⟨g₁, _, h1⟩ := hx1; obtain ⟨g₂, _, h2⟩ := hx2
    exact hne (h1.1.symm.trans h2.1)
  have hdisjG : ∀ m, (Gset : Set ℕ).PairwiseDisjoint fun g ↦
      {x : TestMatrix T N | M x = m ∧ G x = g ∧ L x = 0} := fun m g₁ _ g₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
    exact hne (hx1.2.1.symm.trans hx2.2.1)
  have hsum_eq : P.real {x | L x = 0 ∧ (G x : ℝ) ≤ gStar} =
      ∑ m ∈ Finset.Iic T, ∑ g ∈ Gset,
        (1 - (1 - (p : ℝ)) ^ g) ^ m * P.real {x | M x = m ∧ G x = g} := by
    rw [hpart, measureReal_biUnion_finset hdisjM
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top P _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [measureReal_biUnion_finset (hdisjG m)
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top P _)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_soleDefective_and_intruding
      u₀ p hir m g
  have hterm_le : ∀ m ∈ Finset.Iic T, ∀ g ∈ Gset,
      (1 - (1 - (p : ℝ)) ^ g) ^ m * P.real {x | M x = m ∧ G x = g} ≤
        ((p : ℝ) * gStar) ^ m * P.real {x | M x = m ∧ G x = g} := fun m _ g hg ↦ by
    have hg_le : (g : ℝ) ≤ gStar := (Finset.mem_filter.mp hg).2
    have hbern : 1 - (g : ℝ) * (p : ℝ) ≤ (1 - (p : ℝ)) ^ g := by
      have h1 := one_add_mul_le_pow (a := -(p : ℝ)) (by linarith [p.2.2]) g
      linarith [show (1 + -(p : ℝ)) ^ g = (1 - (p : ℝ)) ^ g by ring_nf,
        show 1 + (g : ℝ) * -(p : ℝ) = 1 - (g : ℝ) * (p : ℝ) by ring]
    have hbase0 : 0 ≤ 1 - (1 - (p : ℝ)) ^ g :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))
    have hbase_le : 1 - (1 - (p : ℝ)) ^ g ≤ (p : ℝ) * gStar := by
      nlinarith [p.2.1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase_le m) measureReal_nonneg
  have hdrop_G : ∀ m ∈ Finset.Iic T,
      ∑ g ∈ Gset, P.real {x | M x = m ∧ G x = g} ≤ P.real {x | M x = m} := fun m _ ↦ by
    rw [← measureReal_biUnion_finset (fun g₁ _ g₂ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2; exact hne (hx1.2.symm.trans hx2.2))
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top P _)]
    refine measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_iUnion] at hx; obtain ⟨_, _, h⟩ := hx; exact h.1
  have hlawM := hasLaw_soleDefectiveTestCount (T := T) hu₀ p hir
  have hM_prob : ∀ m : ℕ, P.real {x | M x = m} =
      (T.choose m : ℝ) * (soleDefectiveProb K (p : ℝ) r) ^ m *
        (1 - soleDefectiveProb K (p : ℝ) r) ^ (T - m) := fun m ↦ by
    have h1 : P.real {x | M x = m} = Bin(T, soleDefectiveProbI K p r).real {m} := by
      rw [show {x : TestMatrix T N | M x = m} = M ⁻¹' {m} from rfl,
        ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m), hlawM.map_eq]
    rw [h1, binomial_real_singleton, coe_soleDefectiveProbI]
  let q := soleDefectiveProb K (p : ℝ) r
  have hbinom : ∑ m ∈ Finset.Iic T,
      ((p : ℝ) * gStar) ^ m * ((T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m)) =
      (1 - q * (1 - (p : ℝ) * gStar)) ^ T := by
    rw [← Nat.range_succ_eq_Iic,
      show 1 - q * (1 - (p : ℝ) * gStar) = ((p : ℝ) * gStar * q) + (1 - q) by ring, add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_pow]; ring
  have hsum_bound : P.real {x | L x = 0 ∧ (G x : ℝ) ≤ gStar} ≤
      (1 - q * (1 - (p : ℝ) * gStar)) ^ T := by
    calc P.real {x | L x = 0 ∧ (G x : ℝ) ≤ gStar}
        = ∑ m ∈ Finset.Iic T, ∑ g ∈ Gset,
            (1 - (1 - (p : ℝ)) ^ g) ^ m * P.real {x | M x = m ∧ G x = g} := hsum_eq
      _ ≤ ∑ m ∈ Finset.Iic T, ∑ g ∈ Gset,
            ((p : ℝ) * gStar) ^ m * P.real {x | M x = m ∧ G x = g} :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun g hg ↦ hterm_le m hm g hg
      _ = ∑ m ∈ Finset.Iic T,
            ((p : ℝ) * gStar) ^ m * ∑ g ∈ Gset, P.real {x | M x = m ∧ G x = g} :=
          Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m ∈ Finset.Iic T, ((p : ℝ) * gStar) ^ m * P.real {x | M x = m} :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
            (hdrop_G m hm) (pow_nonneg (mul_nonneg p.2.1 hg0) m)
      _ = ∑ m ∈ Finset.Iic T,
            ((p : ℝ) * gStar) ^ m * ((T.choose m : ℝ) * q ^ m * (1 - q) ^ (T - m)) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hM_prob m]
      _ = (1 - q * (1 - (p : ℝ) * gStar)) ^ T := hbinom
  have hq0 : 0 ≤ q := soleDefectiveProb_nonneg K p.2.1 p.2.2 r
  have hq1 : q ≤ 1 := soleDefectiveProb_le_one K p.2.1 p.2.2 r
  have hbase_nonneg : 0 ≤ 1 - q * (1 - (p : ℝ) * gStar) := by
    nlinarith [mul_nonneg p.2.1 hg0]
  have hexp1 : 1 - q * (1 - (p : ℝ) * gStar) ≤ Real.exp (-(q * (1 - (p : ℝ) * gStar))) := by
    linarith [Real.add_one_le_exp (-(q * (1 - (p : ℝ) * gStar)))]
  calc P.real {x | L x = 0 ∧ (G x : ℝ) ≤ gStar}
      ≤ (1 - q * (1 - (p : ℝ) * gStar)) ^ T := hsum_bound
    _ ≤ (Real.exp (-(q * (1 - (p : ℝ) * gStar)))) ^ T :=
        pow_le_pow_left₀ hbase_nonneg hexp1 T
    _ = Real.exp (-(q * (1 - (p : ℝ) * gStar) * (T : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-! ### Expected intruding non-defectives and Markov tail -/

/-- Exact expectation of `intrudingNondefCount`: `\mathbb{E}[G_r] = (N - K) (1 - p \psi_r)^T`. -/
theorem integral_intrudingNondefCount_eq {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    (∫ x : TestMatrix T N, (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)
      ∂bernoulliDesignMeasure T N p) =
      ((N - ∑ s, K s : ℕ) : ℝ) * (1 - (p : ℝ) * levelTailAvoidProb K (p : ℝ) r) ^ T := by
  let P := bernoulliDesignMeasure T N p
  have hP_fin : IsFiniteMeasure P := by dsimp [P]; infer_instance
  let A : TestMatrix T N → ℕ := fun x ↦ aboveLevelTestCount x u₀ r
  let G : TestMatrix T N → ℕ := fun x ↦ intrudingNondefCount x u₀ (r : DefectivityLevel d)
  let Knondef : ℕ := N - ∑ s, K s
  have hpart : (Finset.univ : Finset (TestMatrix T N)) =
      (Finset.Iic T).biUnion fun a ↦ Finset.univ.filter fun x : TestMatrix T N ↦ A x = a := by
    ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter,
      true_and, true_iff]
    refine ⟨A x, ?_, rfl⟩
    rw [show A x = aboveLevelTestCount x u₀ r from rfl, aboveLevelTestCount_def]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hdisj : (Finset.Iic T : Set ℕ).PairwiseDisjoint
      fun a ↦ Finset.univ.filter fun x : TestMatrix T N ↦ A x = a := fun a₁ _ a₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hint_sum : (∫ x : TestMatrix T N, (G x : ℝ) ∂P) =
      ∑ a ∈ Finset.Iic T, ∑ g ∈ Finset.Iic Knondef,
        (g : ℝ) * P.real ({x | A x = a} ∩ G ⁻¹' {g}) := by
    rw [integral_fintype (Integrable.of_finite), hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hpartG : (Finset.univ.filter fun x : TestMatrix T N ↦ A x = a) =
        (Finset.Iic Knondef).biUnion fun g ↦
          Finset.univ.filter fun x : TestMatrix T N ↦ A x = a ∧ G x = g := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Iic]
      refine ⟨fun ha ↦ ⟨G x, ?_, ha, rfl⟩, fun ⟨_, _, ha, _⟩ ↦ ha⟩
      dsimp only [Knondef]
      rw [show G x = intrudingNondefCount x u₀ (r : DefectivityLevel d) from rfl,
        ← card_nondefectiveSet_of_mem_defectiveVectors hu₀]
      exact intrudingNondefCount_le_card_nondefective x u₀ _
    have hdisjG : (Finset.Iic Knondef : Set ℕ).PairwiseDisjoint
        fun g ↦ Finset.univ.filter fun x : TestMatrix T N ↦ A x = a ∧ G x = g :=
      fun g₁ _ g₂ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)
    rw [hpartG, Finset.sum_biUnion hdisjG]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun x : TestMatrix T N ↦ A x = a ∧ G x = g),
        P.real {x} • (G x : ℝ) =
        ∑ x ∈ Finset.univ.filter (fun x : TestMatrix T N ↦ A x = a ∧ G x = g),
          (g : ℝ) * P.real {x} :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [smul_eq_mul, mul_comm, (Finset.mem_filter.mp hx).2.2]
    rw [hconst, ← Finset.mul_sum]
    congr 1
    have hset : ({x : TestMatrix T N | A x = a} ∩ G ⁻¹' {g}) =
        ⋃ x ∈ Finset.univ.filter (fun x : TestMatrix T N ↦ A x = a ∧ G x = g), {x} := by
      ext x; simp
    rw [hset, measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.of_discrete) (fun _ _ ↦ measure_ne_top P _)]
  have hinner : ∀ a ∈ Finset.Iic T,
      ∑ g ∈ Finset.Iic Knondef, (g : ℝ) * P.real ({x | A x = a} ∩ G ⁻¹' {g}) =
        (Knondef : ℝ) * (1 - (p : ℝ)) ^ a * P.real {x | A x = a} := fun a _ ↦ by
    have hbin_mean : ∑ g ∈ Finset.Iic Knondef,
        (g : ℝ) * Bin(Knondef, (unitInterval.symm p) ^ a).real {g} =
        ((unitInterval.symm p) ^ a : ℝ) * (Knondef : ℝ) := by
      have hlaw_id : HasLaw (Nat.cast : ℕ → ℝ)
          Bin(ℝ, Knondef, (unitInterval.symm p) ^ a)
          Bin(Knondef, (unitInterval.symm p) ^ a) :=
        ⟨Measurable.of_discrete.aemeasurable, rfl⟩
      have hm := integral_of_hasLaw_binomial hlaw_id
      rw [integral_binomial] at hm
      simpa [smul_eq_mul, mul_comm, binomial_real_singleton] using hm
    calc ∑ g ∈ Finset.Iic Knondef, (g : ℝ) * P.real ({x | A x = a} ∩ G ⁻¹' {g})
        = ∑ g ∈ Finset.Iic Knondef,
            (g : ℝ) * (Bin(Knondef, (unitInterval.symm p) ^ a).real {g} *
              P.real {x | A x = a}) :=
          Finset.sum_congr rfl fun g _ ↦ by
            rw [bernoulliDesignMeasure_real_intruding_and_aboveLevel hu₀ p r a g]
      _ = (∑ g ∈ Finset.Iic Knondef,
            (g : ℝ) * Bin(Knondef, (unitInterval.symm p) ^ a).real {g}) *
            P.real {x | A x = a} := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ ↦ by ring
      _ = ((unitInterval.symm p) ^ a : ℝ) * (Knondef : ℝ) * P.real {x | A x = a} := by
          rw [hbin_mean]
      _ = (Knondef : ℝ) * (1 - (p : ℝ)) ^ a * P.real {x | A x = a} := by
          rw [unitInterval.coe_symm_eq]; ring
  have hlawA := hasLaw_aboveLevelTestCount (T := T) hu₀ p r
  have hA_prob : ∀ a : ℕ, P.real {x | A x = a} =
      (T.choose a : ℝ) * (levelTailAvoidProb K (p : ℝ) r) ^ a *
        (1 - levelTailAvoidProb K (p : ℝ) r) ^ (T - a) := fun a ↦ by
    have h1 : P.real {x | A x = a} = Bin(T, levelTailAvoidProbI K p r).real {a} := by
      rw [show {x : TestMatrix T N | A x = a} = A ⁻¹' {a} from rfl,
        ← map_measureReal_apply Measurable.of_discrete (measurableSet_singleton a), hlawA.map_eq]
    rw [h1, binomial_real_singleton, coe_levelTailAvoidProbI]
  let ψ := levelTailAvoidProb K (p : ℝ) r
  have hbinom : ∑ a ∈ Finset.Iic T,
      (1 - (p : ℝ)) ^ a * ((T.choose a : ℝ) * ψ ^ a * (1 - ψ) ^ (T - a)) =
      (1 - (p : ℝ) * ψ) ^ T := by
    rw [← Nat.range_succ_eq_Iic,
      show 1 - (p : ℝ) * ψ = ((1 - (p : ℝ)) * ψ) + (1 - ψ) by ring, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [mul_pow]; ring
  calc (∫ x : TestMatrix T N, (G x : ℝ) ∂P)
      = ∑ a ∈ Finset.Iic T, ∑ g ∈ Finset.Iic Knondef,
          (g : ℝ) * P.real ({x | A x = a} ∩ G ⁻¹' {g}) := hint_sum
    _ = ∑ a ∈ Finset.Iic T, (Knondef : ℝ) * (1 - (p : ℝ)) ^ a * P.real {x | A x = a} :=
        Finset.sum_congr rfl hinner
    _ = (Knondef : ℝ) * ∑ a ∈ Finset.Iic T,
          (1 - (p : ℝ)) ^ a * ((T.choose a : ℝ) * ψ ^ a * (1 - ψ) ^ (T - a)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by rw [hA_prob a]; ring
    _ = (Knondef : ℝ) * (1 - (p : ℝ) * ψ) ^ T := by rw [hbinom]

/-- Exponential upper bound on `\mathbb{E}[G_r]`:
`\mathbb{E}[G_r] \le (N - K) \exp(-p \psi_r T)`. -/
theorem integral_intrudingNondefCount_le {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) :
    (∫ x : TestMatrix T N, (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)
      ∂bernoulliDesignMeasure T N p) ≤
      ((N - ∑ s, K s : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ)) := by
  rw [integral_intrudingNondefCount_eq hu₀ p r]
  let ψ := levelTailAvoidProb K (p : ℝ) r
  have hψ0 : 0 ≤ ψ := levelTailAvoidProb_nonneg K p.2.2 r
  have hψ1 : ψ ≤ 1 := levelTailAvoidProb_le_one K p.2.1 p.2.2 r
  have hbase0 : 0 ≤ 1 - (p : ℝ) * ψ := by nlinarith [p.2.1, p.2.2]
  have hexp : 1 - (p : ℝ) * ψ ≤ Real.exp (-((p : ℝ) * ψ)) := by
    linarith [Real.add_one_le_exp (-((p : ℝ) * ψ))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc (1 - (p : ℝ) * ψ) ^ T
      ≤ (Real.exp (-((p : ℝ) * ψ))) ^ T := pow_le_pow_left₀ hbase0 hexp T
    _ = Real.exp (-(p : ℝ) * ψ * (T : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Markov upper-tail bound on `G_r`: for `g_r^* = (N - K) \exp(-p \psi_r T (1 - \varepsilon))`,
`\mathbb{P}(G_r > g_r^*) \le \exp(-p \psi_r T \varepsilon)`. -/
theorem bernoulliDesignMeasure_real_intruding_gt_le {T N d : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (p : unitInterval)
    (r : Fin d) (ε : ℝ) :
    let gStar : ℝ := ((N - ∑ s, K s : ℕ) : ℝ) *
      Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * (1 - ε))
    (bernoulliDesignMeasure T N p).real
        {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} ≤
      Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * ε) := by
  intro gStar
  by_cases hN_eq : N - ∑ s, K s = 0
  · have hemp : {x : TestMatrix T N |
        gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hG0 : intrudingNondefCount x u₀ (r : DefectivityLevel d) = 0 := by
        have hle := intrudingNondefCount_le_card_nondefective x u₀ (r : DefectivityLevel d)
        rw [card_nondefectiveSet_of_mem_defectiveVectors hu₀, hN_eq] at hle
        exact Nat.eq_zero_of_le_zero hle
      simp [gStar, hN_eq, hG0]
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  have hgStar_pos : 0 < gStar :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_eq)) (Real.exp_pos _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := bernoulliDesignMeasure T N p)
    (f := fun x : TestMatrix T N ↦ (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ))
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) Integrable.of_finite gStar
  have hmono : (bernoulliDesignMeasure T N p).real
      {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} ≤
      (bernoulliDesignMeasure T N p).real
        {x | gStar ≤ (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} :=
    measureReal_mono fun x hx ↦
      show gStar ≤ (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) from le_of_lt hx
  have hle_int : gStar * (bernoulliDesignMeasure T N p).real
      {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} ≤
      ((N - ∑ s, K s : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ)) :=
    (mul_le_mul_of_nonneg_left hmono hgStar_pos.le).trans
      (hmarkov.trans (integral_intrudingNondefCount_le hu₀ p r))
  rw [← le_div_iff₀' hgStar_pos] at hle_int
  refine hle_int.trans_eq ?_
  dsimp only [gStar]
  have hKpos : ((N - ∑ s, K s : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_eq)).ne'
  rw [mul_div_mul_left _ _ hKpos, ← Real.exp_sub]
  congr 1; ring

/-! ### Finite-sample and asymptotic Tropical DD achievability -/

/-- Finite-sample exponential upper bound on the Tropical DD error probability above
`(1 + δ) * ddTAchieve N K ν`. -/
theorem dd_decoderErrorProb_le_of_thresholds {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (ε : ℝ) :
    decoderErrorProb (T := T) hK p ddEstimate ≤
      ∑ r : Fin d, if K r = 0 then 0 else
        let gStar : ℝ := ((N - ∑ s, K s : ℕ) : ℝ) *
          Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * (1 - ε))
        (K r : ℝ) * Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (T : ℝ))) +
          Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * ε) := by
  obtain ⟨u₀, hu₀⟩ := defectiveVectors_nonempty_iff.mpr hK
  refine (decoderErrorProb_ddEstimate_le (T := T) hK p hu₀).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  by_cases hKr : K r = 0
  · simp only [hKr, ↓reduceIte]
    have hemp : {x : TestMatrix T N |
        ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ ddWitnessCount x u₀ i = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i hir _
      have hpos : 0 < levelCount u₀ r :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩⟩
      rw [mem_defectiveVectors.mp hu₀ r, hKr] at hpos
      exact Nat.lt_irrefl 0 hpos
    rw [hemp, measureReal_empty]
  simp only [hKr, ↓reduceIte]
  have hKr_pos : 0 < K r := Nat.pos_of_ne_zero hKr
  have hIr_card : (Finset.univ.filter fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)).card = K r :=
    by simpa [levelCount_def] using mem_defectiveVectors.mp hu₀ r
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp (hIr_card ▸ hKr_pos)
  have hi₀ : u₀ i₀ = (r : DefectivityLevel d) := (Finset.mem_filter.mp hi₀_mem).2
  let gStar : ℝ := ((N - ∑ s, K s : ℕ) : ℝ) *
    Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * (1 - ε))
  have hsplit_union : {x : TestMatrix T N |
      ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ ddWitnessCount x u₀ i = 0} ⊆
      (⋃ i ∈ Finset.univ.filter (fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)),
        {x | ddWitnessCount x u₀ i = 0 ∧
          (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar}) ∪
      {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx ⊢
    rcases le_or_gt (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) gStar with hle | hgt
    · obtain ⟨i, hir, hL0⟩ := hx
      exact Or.inl ⟨i, hir, hL0, hle⟩
    · exact Or.inr hgt
  have hsum_same : (bernoulliDesignMeasure T N p).real
      (⋃ i ∈ Finset.univ.filter (fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)),
        {x | ddWitnessCount x u₀ i = 0 ∧
          (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar}) ≤
      (K r : ℝ) * (bernoulliDesignMeasure T N p).real
        {x | ddWitnessCount x u₀ i₀ = 0 ∧
          (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)),
        (bernoulliDesignMeasure T N p).real
          {x | ddWitnessCount x u₀ i = 0 ∧
            (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} =
          (bernoulliDesignMeasure T N p).real
            {x | ddWitnessCount x u₀ i₀ = 0 ∧
              (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar} := fun i hi ↦ by
      have hir : u₀ i = (r : DefectivityLevel d) := (Finset.mem_filter.mp hi).2
      exact bernoulliDesignMeasure_real_ddWitnessCount_intrudingNondefCount_eq
        (T := T) p (hir.trans hi₀.symm) (r : DefectivityLevel d)
        ({0} ×ˢ {g : ℕ | (g : ℝ) ≤ gStar})
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hIr_card, nsmul_eq_mul]
  have hjoint :=
    bernoulliDesignMeasure_real_ddWitnessCount_eq_zero_and_intruding_le (T := T) hu₀ p hi₀ gStar
  have htail := bernoulliDesignMeasure_real_intruding_gt_le (T := T) hu₀ p r ε
  dsimp only [gStar] at hsplit_union hsum_same hjoint htail ⊢
  calc (bernoulliDesignMeasure T N p).real
        {x | ∃ i : Fin N, u₀ i = (r : DefectivityLevel d) ∧ ddWitnessCount x u₀ i = 0}
      ≤ (bernoulliDesignMeasure T N p).real
          ((⋃ i ∈ Finset.univ.filter (fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)),
            {x | ddWitnessCount x u₀ i = 0 ∧
              (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar}) ∪
          {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)}) :=
        measureReal_mono hsplit_union
    _ ≤ (bernoulliDesignMeasure T N p).real
          (⋃ i ∈ Finset.univ.filter (fun i : Fin N ↦ u₀ i = (r : DefectivityLevel d)),
            {x | ddWitnessCount x u₀ i = 0 ∧
              (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ) ≤ gStar}) +
        (bernoulliDesignMeasure T N p).real
          {x | gStar < (intrudingNondefCount x u₀ (r : DefectivityLevel d) : ℝ)} :=
        measureReal_union_le _ _
    _ ≤ (K r : ℝ) *
          Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (T : ℝ))) +
          Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (T : ℝ) * ε) :=
        add_le_add (hsum_same.trans (mul_le_mul_of_nonneg_left hjoint (Nat.cast_nonneg _))) htail

private lemma dd_level_summand_eventually_le_rpow {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    {p : ℕ → unitInterval} (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ s, K n s : ℕ))
    (hNK : Tendsto (fun n ↦ (N n : ℝ) / (∑ s, K n s : ℕ)) atTop atTop)
    (hK_lim : Tendsto (fun n ↦ ∑ s, K n s) atTop atTop)
    (hT : ∀ᶠ n in atTop, (1 + δ) * ddTAchieve (N n) (K n) ν ≤ T n) (r : Fin d) :
    let ε : ℝ := δ / (2 * (1 + δ))
    ∀ᶠ n in atTop,
      (if K n r = 0 then (0 : ℝ) else
        let gStar : ℝ := ((N n - ∑ s, K n s : ℕ) : ℝ) *
          Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε))
        (K n r : ℝ) *
            Real.exp (-(soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) *
              (T n : ℝ))) +
          Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε)) ≤
      2 * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) := by
  intro ε
  have h1δ : 0 < 1 + δ := by linarith
  have hε0 : 0 < ε := div_pos hδ (by linarith)
  have hε1 : 0 < 1 - ε := by
    dsimp only [ε]; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hKtot_r : Tendsto (fun n ↦ ((∑ s, K n s : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK_lim
  have hpg_lim : Tendsto
      (fun n ↦ ν * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2))) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := ν)).mul ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hNK)
    simpa using ht
  have hev_pg : ∀ᶠ n in atTop,
      ν * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) ≤ ε :=
    hpg_lim.eventually (Iic_mem_nhds hε0)
  filter_upwards [hp, hT, hK_lim.eventually_gt_atTop 0, hKtot_r.eventually_gt_atTop ν,
    hNK.eventually_ge_atTop 1, hev_pg] with n hpn hTn hKpos hνK hNK1 hpgn
  set Ktot : ℕ := ∑ s, K n s
  have hKtot_pos : (0 : ℝ) < Ktot := Nat.cast_pos.mpr hKpos
  have hNK_pos : 0 < (N n : ℝ) / (Ktot : ℝ) := zero_lt_one.trans_le hNK1
  by_cases hKr : K n r = 0
  · simp only [hKr, ↓reduceIte]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hNK_pos.le _)
  simp only [hKr, ↓reduceIte]
  have hKr_ge1 : 1 ≤ K n r := Nat.one_le_iff_ne_zero.mpr hKr
  have hlog_NK_nonneg : 0 ≤ Real.log ((N n : ℝ) / (Ktot : ℝ)) := Real.log_nonneg hNK1
  have hpsi_eq : levelTailAvoidProb (K n) (p n : ℝ) r = ddPsi (K n) ν r := by
    rw [ddPsi_def, hpn]
  have hpsi_pos : 0 < ddPsi (K n) ν r := ddPsi_pos (K n) hKpos hνK r
  have hpsi_top_le : ddPsi (K n) ν ⊤ ≤ ddPsi (K n) ν r := ddPsi_top_le (K n) hν.le hνK.le r
  have hT_inf : (1 + δ) * ddTInf (N n) (K n) ν ≤ T n :=
    (mul_le_mul_of_nonneg_left (ddTInf_le_ddTAchieve (N n) (K n) ν) h1δ.le).trans hTn
  have hT_lvl : (1 + δ) * ddTLevel (K n) ν r ≤ T n :=
    (mul_le_mul_of_nonneg_left (ddTLevel_le_ddTAchieve (N n) (K n) ν r) h1δ.le).trans hTn
  have hpψ_ge_inf : (1 + δ) * Real.log ((N n : ℝ) / (Ktot : ℝ)) ≤
      (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) := by
    rw [hpsi_eq, hpn]
    have h1 : (1 + δ) * Real.log ((N n : ℝ) / (Ktot : ℝ)) =
        (ν / (Ktot : ℝ)) * ddPsi (K n) ν ⊤ * ((1 + δ) * ddTInf (N n) (K n) ν) := by
      have hc := ddPsi_top_mul_ddTInf (N := N n) hν.ne' hKpos hνK
      calc (1 + δ) * Real.log ((N n : ℝ) / (Ktot : ℝ))
          = (1 + δ) / (Ktot : ℝ) * ((Ktot : ℝ) * Real.log ((N n : ℝ) / (Ktot : ℝ))) := by
            field_simp [hKtot_pos.ne']
        _ = (1 + δ) / (Ktot : ℝ) * (ν * ddPsi (K n) ν ⊤ * ddTInf (N n) (K n) ν) := by rw [hc]
        _ = (ν / (Ktot : ℝ)) * ddPsi (K n) ν ⊤ * ((1 + δ) * ddTInf (N n) (K n) ν) := by ring
    rw [h1]
    have h2 : (ν / (Ktot : ℝ)) * ddPsi (K n) ν ⊤ * ((1 + δ) * ddTInf (N n) (K n) ν) ≤
        (ν / (Ktot : ℝ)) * ddPsi (K n) ν r * ((1 + δ) * ddTInf (N n) (K n) ν) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpsi_top_le (div_nonneg hν.le hKtot_pos.le))
        (mul_nonneg h1δ.le (ddTInf_def (N n) (K n) ν ▸
          mul_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_nonneg hν.le
            (ddPsi_nonneg (K n) hνK.le ⊤))) (Nat.cast_nonneg _)) hlog_NK_nonneg))
    exact h2.trans (mul_le_mul_of_nonneg_left hT_inf
      (mul_nonneg (div_nonneg hν.le hKtot_pos.le) hpsi_pos.le))
  have hpψ_ge_lvl : (1 + δ) * Real.log (K n r) ≤
      (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) := by
    rw [hpsi_eq, hpn]
    have h1 : (1 + δ) * Real.log (K n r) =
        (ν / (Ktot : ℝ)) * ddPsi (K n) ν r * ((1 + δ) * ddTLevel (K n) ν r) := by
      have hc := ddPsi_mul_ddTLevel hν.ne' hKpos hνK r
      calc (1 + δ) * Real.log (K n r)
          = (1 + δ) / (Ktot : ℝ) * ((Ktot : ℝ) * Real.log (K n r)) := by
            field_simp [hKtot_pos.ne']
        _ = (1 + δ) / (Ktot : ℝ) * (ν * ddPsi (K n) ν r * ddTLevel (K n) ν r) := by rw [hc]
        _ = (ν / (Ktot : ℝ)) * ddPsi (K n) ν r * ((1 + δ) * ddTLevel (K n) ν r) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hT_lvl
      (mul_nonneg (div_nonneg hν.le hKtot_pos.le) hpsi_pos.le)
  have h1δ_ε : (1 + δ) * (1 - ε) = 1 + δ / 2 := by
    dsimp only [ε]; field_simp [h1δ.ne']; ring
  let gStar : ℝ := ((N n - Ktot : ℕ) : ℝ) *
    Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε))
  have hpg_le : (p n : ℝ) * gStar ≤ ε := by
    have hNsub : ((N n - Ktot : ℕ) : ℝ) ≤ (N n : ℝ) := by exact_mod_cast Nat.sub_le (N n) Ktot
    have hexp_le : Real.exp
        (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε)) ≤
        ((N n : ℝ) / (Ktot : ℝ)) ^ (-(1 + δ / 2)) := by
      rw [Real.rpow_def_of_pos hNK_pos]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hpψ_ge_inf hε1.le
      rw [mul_right_comm, h1δ_ε] at hm
      linarith [show -(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε) =
        -((p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε)) by ring,
        show Real.log ((N n : ℝ) / (Ktot : ℝ)) * -(1 + δ / 2) =
        -((1 + δ / 2) * Real.log ((N n : ℝ) / (Ktot : ℝ))) by ring]
    have hrpow_id : ((N n : ℝ) / (Ktot : ℝ)) * ((N n : ℝ) / (Ktot : ℝ)) ^ (-(1 + δ / 2)) =
        ((N n : ℝ) / (Ktot : ℝ)) ^ (-(δ / 2)) := by
      conv_lhs => lhs; rw [← Real.rpow_one ((N n : ℝ) / (Ktot : ℝ))]
      rw [← Real.rpow_add hNK_pos]; congr 1; ring
    calc (p n : ℝ) * gStar
        = (ν / (Ktot : ℝ)) * (((N n - Ktot : ℕ) : ℝ) * Real.exp
            (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε))) := by
          dsimp only [gStar]; rw [hpn]
      _ ≤ (ν / (Ktot : ℝ)) * ((N n : ℝ) * ((N n : ℝ) / (Ktot : ℝ)) ^ (-(1 + δ / 2))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hNsub hexp_le (Real.exp_pos _).le (Nat.cast_nonneg _))
            (div_nonneg hν.le hKtot_pos.le)
      _ = ν * (((N n : ℝ) / (Ktot : ℝ)) * ((N n : ℝ) / (Ktot : ℝ)) ^ (-(1 + δ / 2))) := by ring
      _ = ν * ((N n : ℝ) / (Ktot : ℝ)) ^ (-(δ / 2)) := by rw [hrpow_id]
      _ ≤ ε := hpgn
  have h1_pg : 1 / (1 + δ) + ε = 1 - ε := by
    dsimp only [ε]; field_simp [h1δ.ne']; ring
  have h1_pg_ge : 1 / (1 + δ) + ε ≤ 1 - (p n : ℝ) * gStar := by linarith
  have hq_ge_pψ : (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r ≤
      soleDefectiveProb (K n) (p n : ℝ) r := by
    rw [← one_sub_mul_soleDefectiveProb_eq (p n : ℝ) hKr_ge1]
    exact mul_le_of_le_one_left (soleDefectiveProb_nonneg (K n) (p n).2.1 (p n).2.2 r)
      (sub_le_self 1 (p n).2.1)
  have hε_eq : (1 + δ) * ε = δ / 2 := by
    dsimp only [ε]; field_simp [h1δ.ne']
  have h3 : (δ / 2) * Real.log ((N n : ℝ) / (Ktot : ℝ)) ≤
      (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε := by
    have hm := mul_le_mul_of_nonneg_right hpψ_ge_inf hε0.le
    rw [mul_right_comm, hε_eq] at hm
    exact hm
  have hterm1 : (K n r : ℝ) *
      Real.exp (-(soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ))) ≤
      ((N n : ℝ) / (Ktot : ℝ)) ^ (-(δ / 2)) := by
    have hexp_ge : Real.log (K n r) + (δ / 2) * Real.log ((N n : ℝ) / (Ktot : ℝ)) ≤
        soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ) := by
      have h1 : (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) *
          (1 / (1 + δ) + ε) ≤
          soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ) := by
        calc (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 / (1 + δ) + ε)
            ≤ (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) *
                (1 - (p n : ℝ) * gStar) :=
              mul_le_mul_of_nonneg_left h1_pg_ge
                (mul_nonneg (mul_nonneg (p n).2.1 (levelTailAvoidProb_nonneg (K n) (p n).2.2 r))
                  (Nat.cast_nonneg _))
          _ ≤ soleDefectiveProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - (p n : ℝ) * gStar) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hq_ge_pψ (Nat.cast_nonneg _)) (by linarith)
          _ = soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ) := by ring
      have h2 : Real.log (K n r) ≤
          (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 / (1 + δ)) := by
        have hm := mul_le_mul_of_nonneg_right hpψ_ge_lvl (one_div_nonneg.mpr h1δ.le)
        have hlhs : (1 + δ) * Real.log (K n r) * (1 / (1 + δ)) = Real.log (K n r) := by
          field_simp [h1δ.ne']
        rw [hlhs] at hm
        exact hm
      have hdist : (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) *
          (1 / (1 + δ) + ε) =
          (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 / (1 + δ)) +
            (p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε := by ring
      linarith
    calc (K n r : ℝ) *
          Real.exp (-(soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ)))
        = Real.exp (Real.log (K n r) -
            soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) * (T n : ℝ)) := by
          rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.mpr hKr_ge1), div_eq_mul_inv, Real.exp_neg]
      _ ≤ Real.exp (-((δ / 2) * Real.log ((N n : ℝ) / (Ktot : ℝ)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ((N n : ℝ) / (Ktot : ℝ)) ^ (-(δ / 2)) := by
          rw [Real.rpow_def_of_pos hNK_pos]; congr 1; ring
  have hterm2 : Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε) ≤
      ((N n : ℝ) / (Ktot : ℝ)) ^ (-(δ / 2)) := by
    rw [Real.rpow_def_of_pos hNK_pos]
    apply Real.exp_le_exp.mpr
    linarith [show -(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε =
      -((p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε) by ring,
      show Real.log ((N n : ℝ) / (Ktot : ℝ)) * -(δ / 2) =
      -((δ / 2) * Real.log ((N n : ℝ) / (Ktot : ℝ))) by ring]
  linarith

/-- **Tropical DD asymptotic achievability theorem**: for `0 < ν`, `0 < δ`, `p n = ν / K`,
`N / K → ∞`, `K → ∞`, and `T n ≥ (1 + δ) * ddTAchieve (N n) (K n) ν`,
`decoderErrorProb (T := T n) (hK n) (p n) ddEstimate → 0`. -/
theorem tendsto_dd_decoderErrorProb {d : ℕ} [NeZero d] {N T : ℕ → ℕ} {K : ℕ → Fin d → ℕ}
    (hK : ∀ n, ∑ r, K n r ≤ N n) {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ))
    (hNK : Tendsto (fun n ↦ (N n : ℝ) / (∑ r, K n r : ℕ)) atTop atTop)
    (hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop)
    (hT : ∀ᶠ n in atTop, (1 + δ) * ddTAchieve (N n) (K n) ν ≤ T n) :
    Tendsto (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) ddEstimate) atTop (𝓝 0) := by
  let ε : ℝ := δ / (2 * (1 + δ))
  have hall : ∀ᶠ n in atTop, ∀ r : Fin d,
      (if K n r = 0 then (0 : ℝ) else
        let gStar : ℝ := ((N n - ∑ s, K n s : ℕ) : ℝ) *
          Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε))
        (K n r : ℝ) *
            Real.exp (-(soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) *
              (T n : ℝ))) +
          Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε)) ≤
      2 * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) :=
    eventually_all.mpr fun r ↦
      dd_level_summand_eventually_le_rpow hν hδ hp hNK hK_lim hT r
  have hupper : ∀ᶠ n in atTop,
      decoderErrorProb (T := T n) (hK n) (p n) ddEstimate ≤
        (2 * (d : ℝ)) * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) := by
    filter_upwards [hall] with n hn
    refine (dd_decoderErrorProb_le_of_thresholds (T := T n) (hK n) (p n) ε).trans ?_
    calc ∑ r : Fin d, (if K n r = 0 then (0 : ℝ) else
          let gStar : ℝ := ((N n - ∑ s, K n s : ℕ) : ℝ) *
            Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * (1 - ε))
          (K n r : ℝ) *
              Real.exp (-(soleDefectiveProb (K n) (p n : ℝ) r * (1 - (p n : ℝ) * gStar) *
                (T n : ℝ))) +
            Real.exp (-(p n : ℝ) * levelTailAvoidProb (K n) (p n : ℝ) r * (T n : ℝ) * ε))
        ≤ ∑ _r : Fin d, 2 * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) :=
          Finset.sum_le_sum fun r _ ↦ hn r
      _ = (2 * (d : ℝ)) * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlim_rhs : Tendsto
      (fun n ↦ (2 * (d : ℝ)) * ((N n : ℝ) / (∑ s, K n s : ℕ)) ^ (-(δ / 2))) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := 2 * (d : ℝ))).mul
      ((tendsto_rpow_neg_atTop (half_pos hδ)).comp hNK)
    simpa using ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ by rw [decoderErrorProb_def]; exact measureReal_nonneg) hupper

/-- Power-law sparsity corollary for Tropical DD: when `0 < α < 1`,
`K n / (N n : ℝ) ^ α → c > 0`, `N n → ∞`, and `T n ≥ (1 + δ) * ddTAchieve (N n) (K n) ν`,
the Tropical DD error probability vanishes as `n → ∞`. -/
theorem dd_decoderErrorProb_section2_scaling {d : ℕ} [NeZero d] {N T : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hK : ∀ n, ∑ r, K n r ≤ N n) {α c ν δ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hc : 0 < c) (hν : 0 < ν) (hδ : 0 < δ) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n in atTop, (p n : ℝ) = ν / (∑ r, K n r : ℕ)) (hN : Tendsto N atTop atTop)
    (hK_asymp : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) ^ α) atTop (𝓝 c))
    (hT : ∀ᶠ n in atTop, (1 + δ) * ddTAchieve (N n) (K n) ν ≤ T n) :
    Tendsto (fun n ↦ decoderErrorProb (T := T n) (hK n) (p n) ddEstimate) atTop (𝓝 0) := by
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNα : Tendsto (fun n ↦ (N n : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα0).comp hNr
  have hK_r : Tendsto (fun n ↦ ((∑ r, K n r : ℕ) : ℝ)) atTop atTop := by
    refine (hK_asymp.pos_mul_atTop hc hNα).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have hK_lim : Tendsto (fun n ↦ ∑ r, K n r) atTop atTop := tendsto_natCast_atTop_iff.mp hK_r
  have hNK : Tendsto (fun n ↦ (N n : ℝ) / (∑ r, K n r : ℕ)) atTop atTop := by
    have hN1α : Tendsto (fun n ↦ (N n : ℝ) ^ (1 - α)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hα1)).comp hNr
    have hinv : Tendsto (fun n ↦ (((∑ r, K n r : ℕ) : ℝ) / (N n : ℝ) ^ α)⁻¹) atTop (𝓝 c⁻¹) :=
      hK_asymp.inv₀ hc.ne'
    refine (hN1α.atTop_mul_pos (inv_pos.mpr hc) hinv).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    rw [Real.rpow_sub hNpos, Real.rpow_one, inv_div, div_mul_div_cancel₀
      (Real.rpow_pos_of_pos hNpos α).ne']
  exact tendsto_dd_decoderErrorProb hK hν hδ hp hNK hK_lim hT

/-! ### Uniform defectivity and optimal `\nu` -/

/-- In the uniform-level case `∀ r, K r = K₀` with `0 ≤ ν ≤ d * K₀`, `ddTLevel K ν` attains its
maximum at the top finite level `⊤`, i.e., `ddTLevel K ν r ≤ ddTLevel K ν ⊤` for all `r : Fin d`. -/
theorem uniform_ddTLevel_le_top {d K₀ : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hu : ∀ r : Fin d, K r = K₀) {ν : ℝ} (hν0 : 0 ≤ ν) (hνK : ν ≤ (d * K₀ : ℝ)) (r : Fin d) :
    ddTLevel K ν r ≤ ddTLevel K ν ⊤ := by
  have hsum_eq : ((∑ t : Fin d, K t : ℕ) : ℝ) = (d * K₀ : ℝ) := by
    have hs : ∑ t : Fin d, K t = d * K₀ := by
      rw [Finset.sum_congr rfl (fun t _ ↦ hu t), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hs
  have hνK' : ν ≤ ((∑ t : Fin d, K t : ℕ) : ℝ) := hsum_eq ▸ hνK
  rcases eq_or_lt_of_le hν0 with rfl | hν_pos
  · simp [ddTLevel_def]
  rcases eq_or_lt_of_le hνK' with rfl | hν_lt
  · have hKtot_pos : 0 < ∑ t : Fin d, K t := by
      have : (0 : ℝ) < ((∑ t : Fin d, K t : ℕ) : ℝ) := hν_pos
      exact Nat.cast_pos.mp this
    have hpsi_zero : ∀ s : Fin d, ddPsi K ((∑ t : Fin d, K t : ℕ) : ℝ) s = 0 := fun s ↦ by
      rw [ddPsi_eq_pow, div_self (Nat.cast_pos.mpr hKtot_pos).ne', sub_self, zero_pow]
      have hKs_pos : 0 < K s := by
        have hpos_d : 0 < d * K₀ := by
          have : ∑ t : Fin d, K t = d * K₀ := by exact_mod_cast hsum_eq
          omega
        rw [hu s]; exact Nat.pos_of_mul_pos_left hpos_d
      exact (hKs_pos.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Iic.mpr le_rfl))).ne'
    push_cast at hpsi_zero
    simp [ddTLevel_def, hpsi_zero]
  have hKtot_pos : 0 < ∑ t : Fin d, K t :=
    Nat.cast_pos.mp (hν_pos.trans hν_lt)
  have hpsi_top_pos : 0 < ddPsi K ν ⊤ := ddPsi_pos K hKtot_pos hν_lt ⊤
  have hpsi_r_pos : 0 < ddPsi K ν r := ddPsi_pos K hKtot_pos hν_lt r
  have hpsi_le : ddPsi K ν ⊤ ≤ ddPsi K ν r := ddPsi_top_le K hν0 hνK' r
  rw [ddTLevel_def, ddTLevel_def, hu r, hu ⊤]
  have hinv : 1 / (ν * ddPsi K ν r) ≤ 1 / (ν * ddPsi K ν ⊤) :=
    one_div_le_one_div_of_le (mul_pos hν_pos hpsi_top_pos)
      (mul_le_mul_of_nonneg_left hpsi_le hν0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg _))
    (Real.log_natCast_nonneg _)

/-- Dominant threshold in the uniform-level case: when `∀ r, K r = K₀`, `0 ≤ ν ≤ d * K₀`, and
`(N : ℝ) / (d * K₀ : ℝ) ≤ (K₀ : ℝ)`, `ddTAchieve N K ν = ddTLevel K ν ⊤`. -/
theorem uniform_ddTAchieve_eq_top {d N K₀ : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hu : ∀ r : Fin d, K r = K₀) {ν : ℝ} (hν0 : 0 ≤ ν) (hνK : ν ≤ (d * K₀ : ℝ))
    (hNK : (N : ℝ) / (d * K₀ : ℝ) ≤ (K₀ : ℝ)) :
    ddTAchieve N K ν = ddTLevel K ν ⊤ := by
  have hfin : ddTFin K ν = ddTLevel K ν ⊤ :=
    le_antisymm (Finset.sup'_le _ _ fun r _ ↦ uniform_ddTLevel_le_top hu hν0 hνK r)
      (ddTLevel_le_ddTFin K ν ⊤)
  have hsum_eq : ((∑ t : Fin d, K t : ℕ) : ℝ) = (d * K₀ : ℝ) := by
    have hs : ∑ t : Fin d, K t = d * K₀ := by
      rw [Finset.sum_congr rfl (fun t _ ↦ hu t), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hs
  have hinf_le : ddTInf N K ν ≤ ddTLevel K ν ⊤ := by
    rw [ddTInf_def, ddTLevel_def, hsum_eq, hu ⊤]
    have hcoeff : 0 ≤ (1 / (ν * ddPsi K ν ⊤)) * (d * K₀ : ℝ) :=
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg hν0 (ddPsi_nonneg K (hsum_eq ▸ hνK) ⊤)))
        (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [CharP.cast_eq_zero, zero_div, Real.log_zero]
      exact Real.log_natCast_nonneg K₀
    · rcases Nat.eq_zero_or_pos K₀ with rfl | hK₀pos
      · simp
      · refine Real.log_le_log (div_pos (Nat.cast_pos.mpr hNpos) ?_) hNK
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
        have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀pos
        positivity
  rw [ddTAchieve_def, hfin, max_eq_right hinf_le]

/-- Dense power-law uniform regime: when `∀ n r, K n r = K₀ n`, `1 / 2 < α`,
`(d * K₀ n : ℝ) / (N n : ℝ) ^ α → c > 0`, and `N n → ∞`, eventually
`ddTAchieve (N n) (K n) ν = ddTLevel (K n) ν ⊤`. -/
theorem uniform_ddTAchieve_section2_eventually_eq_top {d : ℕ} [NeZero d] {N K₀ : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hu : ∀ n r, K n r = K₀ n) {α c ν : ℝ} (hα : 1 / 2 < α) (hc : 0 < c)
    (hν0 : 0 ≤ ν) (hN : Tendsto N atTop atTop)
    (hK_asymp : Tendsto (fun n ↦ (d * K₀ n : ℝ) / (N n : ℝ) ^ α) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, ddTAchieve (N n) (K n) ν = ddTLevel (K n) ν ⊤ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hα0 : 0 < α := by linarith
  have hNα : Tendsto (fun n ↦ (N n : ℝ) ^ α) atTop atTop := (tendsto_rpow_atTop hα0).comp hNr
  have hdK_lim : Tendsto (fun n ↦ (d * K₀ n : ℝ)) atTop atTop := by
    refine (hK_asymp.pos_mul_atTop hc hNα).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne'
  have hratio_lim : Tendsto (fun n ↦ (N n : ℝ) / ((d * K₀ n : ℝ) * K₀ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ (N n : ℝ) ^ (1 - 2 * α)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * α - 1)).comp hNr
      exact ht.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
    have hsq : Tendsto (fun n ↦ (((d * K₀ n : ℝ) / (N n : ℝ) ^ α) ^ 2)⁻¹) atTop (𝓝 (c ^ 2)⁻¹) :=
      (hK_asymp.pow 2).inv₀ (pow_ne_zero 2 hc.ne')
    have hprod : Tendsto (fun n ↦
        (d : ℝ) * ((N n : ℝ) ^ (1 - 2 * α) * (((d * K₀ n : ℝ) / (N n : ℝ) ^ α) ^ 2)⁻¹))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (d : ℝ))).mul (hpow.mul hsq)
    refine hprod.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0, hdK_lim.eventually_gt_atTop 0] with n hn hdKn
    have hNpos : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
    have hK₀pos : (0 : ℝ) < K₀ n := by nlinarith
    have hNα_ne : ((N n : ℝ) ^ α) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hNpos α).ne'
    have hrpow_id : (N n : ℝ) ^ (1 - 2 * α) = (N n : ℝ) / ((N n : ℝ) ^ α) ^ 2 := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, show 2 * α = α * 2 by ring,
        Real.rpow_mul hNpos.le, Real.rpow_two]
    rw [hrpow_id]
    field_simp [hd_pos.ne', hK₀pos.ne', hNα_ne]
  filter_upwards [hdK_lim.eventually_ge_atTop ν,
    hratio_lim.eventually (Iic_mem_nhds zero_lt_one)] with n hνK hrat
  refine uniform_ddTAchieve_eq_top (hu n) hν0 hνK ?_
  have hK₀_nonneg : (0 : ℝ) ≤ K₀ n := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hK₀_nonneg with h0 | hK₀_pos
  · simp [← h0]
  · rw [div_le_iff₀ (mul_pos hd_pos hK₀_pos)]
    have hle := (div_le_one (mul_pos (mul_pos hd_pos hK₀_pos) hK₀_pos)).mp hrat
    linarith

/-- Finite-sample optimal `\nu` upper bound: for `0 < K` and `0 ≤ ν ≤ K`,
`\nu (1 - \nu / K)^K` is maximized at `\nu_0 = K / (K + 1)`. -/
theorem dd_opt_nu_le {K : ℕ} (hK : 0 < K) {ν : ℝ} (hν0 : 0 ≤ ν) (hνK : ν ≤ K) :
    let ν₀ : ℝ := (K : ℝ) / ((K : ℝ) + 1)
    ν * (1 - ν / K) ^ K ≤ ν₀ * (1 - ν₀ / K) ^ K := by
  intro ν₀
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hν₀_pos : 0 < ν₀ := div_pos hKr hK1
  have h1ν₀ : 1 - ν₀ / K = ν₀ := by
    dsimp only [ν₀]; field_simp [hKr.ne', hK1.ne']; ring
  have h1ν₀_pos : 0 < 1 - ν₀ / K := h1ν₀.symm ▸ hν₀_pos
  have hrhs_pos : 0 < ν₀ * (1 - ν₀ / K) ^ K := mul_pos hν₀_pos (pow_pos h1ν₀_pos K)
  rcases eq_or_lt_of_le hν0 with rfl | hν_pos
  · simp [hrhs_pos.le]
  rcases eq_or_lt_of_le hνK with rfl | hν_lt
  · rw [div_self hKr.ne', sub_self, zero_pow hK.ne', mul_zero]
    exact hrhs_pos.le
  have h1ν_pos : 0 < 1 - ν / K := sub_pos.mpr ((div_lt_one hKr).mpr hν_lt)
  have hlhs_pos : 0 < ν * (1 - ν / K) ^ K := mul_pos hν_pos (pow_pos h1ν_pos K)
  let r₁ : ℝ := ν / ν₀
  let r₂ : ℝ := (1 - ν / K) / (1 - ν₀ / K)
  have hr₁_pos : 0 < r₁ := div_pos hν_pos hν₀_pos
  have hr₂_pos : 0 < r₂ := div_pos h1ν_pos h1ν₀_pos
  have hconv : r₁ / ((K : ℝ) + 1) + (K : ℝ) * r₂ / ((K : ℝ) + 1) = 1 := by
    dsimp only [r₁, r₂]; rw [h1ν₀]; dsimp only [ν₀]
    field_simp [hKr.ne', hK1.ne']; ring
  have hlog1 : Real.log r₁ ≤ r₁ - 1 := Real.log_le_sub_one_of_pos hr₁_pos
  have hlog2 : Real.log r₂ ≤ r₂ - 1 := Real.log_le_sub_one_of_pos hr₂_pos
  have hlog_ratio : Real.log ((ν * (1 - ν / K) ^ K) / (ν₀ * (1 - ν₀ / K) ^ K)) ≤ 0 := by
    have hsplit : (ν * (1 - ν / K) ^ K) / (ν₀ * (1 - ν₀ / K) ^ K) = r₁ * r₂ ^ K := by
      dsimp only [r₁, r₂]; rw [div_pow]; ring
    rw [hsplit, Real.log_mul hr₁_pos.ne' (pow_pos hr₂_pos K).ne', Real.log_pow]
    have hlin : Real.log r₁ + (K : ℝ) * Real.log r₂ ≤ (r₁ - 1) + (K : ℝ) * (r₂ - 1) := by
      nlinarith
    have hzero : (r₁ - 1) + (K : ℝ) * (r₂ - 1) = 0 := by
      have hm := congrArg (fun x : ℝ ↦ x * ((K : ℝ) + 1)) hconv
      have hlhs_m : (r₁ / ((K : ℝ) + 1) + (K : ℝ) * r₂ / ((K : ℝ) + 1)) * ((K : ℝ) + 1) =
          r₁ + (K : ℝ) * r₂ := by field_simp [hK1.ne']
      rw [hlhs_m, one_mul] at hm
      linarith
    linarith
  have hratio_le : (ν * (1 - ν / K) ^ K) / (ν₀ * (1 - ν₀ / K) ^ K) ≤ 1 := by
    rw [← Real.exp_log (div_pos hlhs_pos hrhs_pos)]
    exact (Real.exp_le_exp.mpr hlog_ratio).trans_eq Real.exp_zero
  exact (div_le_one hrhs_pos).mp hratio_le

/-- Unique maximizer characterization: for `0 < K` and `0 ≤ ν ≤ K`,
`\nu (1 - \nu / K)^K = \nu_0 (1 - \nu_0 / K)^K` iff `\nu = K / (K + 1)`. -/
theorem dd_opt_nu_eq_iff {K : ℕ} (hK : 0 < K) {ν : ℝ} (hν0 : 0 ≤ ν) (hνK : ν ≤ K) :
    let ν₀ : ℝ := (K : ℝ) / ((K : ℝ) + 1)
    ν * (1 - ν / K) ^ K = ν₀ * (1 - ν₀ / K) ^ K ↔ ν = ν₀ := by
  intro ν₀
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hν₀_pos : 0 < ν₀ := div_pos hKr hK1
  have h1ν₀ : 1 - ν₀ / K = ν₀ := by
    dsimp only [ν₀]; field_simp [hKr.ne', hK1.ne']; ring
  have h1ν₀_pos : 0 < 1 - ν₀ / K := h1ν₀.symm ▸ hν₀_pos
  have hrhs_pos : 0 < ν₀ * (1 - ν₀ / K) ^ K := mul_pos hν₀_pos (pow_pos h1ν₀_pos K)
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν0 with rfl | hpos
    · rw [zero_mul] at heq; exact absurd heq hrhs_pos.ne
    · exact hpos
  have hν_lt : ν < K := by
    rcases eq_or_lt_of_le hνK with rfl | hlt
    · rw [div_self hKr.ne', sub_self, zero_pow hK.ne', mul_zero] at heq
      exact absurd heq hrhs_pos.ne
    · exact hlt
  have h1ν_pos : 0 < 1 - ν / K := sub_pos.mpr ((div_lt_one hKr).mpr hν_lt)
  by_contra hne
  let r₁ : ℝ := ν / ν₀
  let r₂ : ℝ := (1 - ν / K) / (1 - ν₀ / K)
  have hr₁_pos : 0 < r₁ := div_pos hν_pos hν₀_pos
  have hr₂_pos : 0 < r₂ := div_pos h1ν_pos h1ν₀_pos
  have hr₁_ne : r₁ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hν₀_pos.ne').mp h1)
  have hconv : r₁ / ((K : ℝ) + 1) + (K : ℝ) * r₂ / ((K : ℝ) + 1) = 1 := by
    dsimp only [r₁, r₂]; rw [h1ν₀]; dsimp only [ν₀]
    field_simp [hKr.ne', hK1.ne']; ring
  have hlog1 : Real.log r₁ < r₁ - 1 := Real.log_lt_sub_one_of_pos hr₁_pos hr₁_ne
  have hlog2 : Real.log r₂ ≤ r₂ - 1 := Real.log_le_sub_one_of_pos hr₂_pos
  have hlog_ratio : Real.log ((ν * (1 - ν / K) ^ K) / (ν₀ * (1 - ν₀ / K) ^ K)) < 0 := by
    have hsplit : (ν * (1 - ν / K) ^ K) / (ν₀ * (1 - ν₀ / K) ^ K) = r₁ * r₂ ^ K := by
      dsimp only [r₁, r₂]; rw [div_pow]; ring
    rw [hsplit, Real.log_mul hr₁_pos.ne' (pow_pos hr₂_pos K).ne', Real.log_pow]
    have hlin : Real.log r₁ + (K : ℝ) * Real.log r₂ < (r₁ - 1) + (K : ℝ) * (r₂ - 1) := by
      nlinarith
    have hzero : (r₁ - 1) + (K : ℝ) * (r₂ - 1) = 0 := by
      have hm := congrArg (fun x : ℝ ↦ x * ((K : ℝ) + 1)) hconv
      have hlhs_m : (r₁ / ((K : ℝ) + 1) + (K : ℝ) * r₂ / ((K : ℝ) + 1)) * ((K : ℝ) + 1) =
          r₁ + (K : ℝ) * r₂ := by field_simp [hK1.ne']
      rw [hlhs_m, one_mul] at hm
      linarith
    linarith
  rw [heq, div_self hrhs_pos.ne', Real.log_one] at hlog_ratio
  exact lt_irrefl 0 hlog_ratio

/-- Asymptotic optimal-coefficient limit: for `\nu_0(K) = K / (K + 1)`,
`(\nu_0(K) (1 - \nu_0(K) / K)^K)^{-1} \to e` as `K \to \infty`. -/
theorem tendsto_uniform_dd_opt_coeff {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    let ν₀ : ℕ → ℝ := fun n ↦ (K n : ℝ) / ((K n : ℝ) + 1)
    Tendsto (fun n ↦ (ν₀ n * (1 - ν₀ n / (K n : ℝ)) ^ (K n))⁻¹) atTop (𝓝 (Real.exp 1)) := by
  intro ν₀
  have hKr : Tendsto (fun n ↦ (K n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hinv_ν : Tendsto (fun n ↦ (ν₀ n)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) + 1 / (K n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hKr)
    refine h1.congr' ?_
    filter_upwards [hKr.eventually_gt_atTop 0] with n hn
    dsimp only [ν₀]; rw [inv_div]; field_simp [hn.ne']
  have hpow_inv : Tendsto (fun n ↦ ((1 - ν₀ n / (K n : ℝ)) ^ (K n))⁻¹) atTop (𝓝 (Real.exp 1)) := by
    have h1 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (K n : ℝ)) ^ (K n)) atTop (𝓝 (Real.exp 1)) :=
      (Real.tendsto_one_add_div_pow_exp 1).comp hK
    refine h1.congr' ?_
    filter_upwards [hKr.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply, ν₀]
    have hK1_pos : (0 : ℝ) < (K n : ℝ) + 1 := by linarith
    have hbase : 1 - ((K n : ℝ) / ((K n : ℝ) + 1)) / (K n : ℝ) = (1 + 1 / (K n : ℝ))⁻¹ := by
      field_simp [hn.ne', hK1_pos.ne']; ring
    rw [hbase, inv_pow, inv_inv]
  have hmul : Tendsto (fun n ↦ (ν₀ n)⁻¹ * ((1 - ν₀ n / (K n : ℝ)) ^ (K n))⁻¹)
      atTop (𝓝 (1 * Real.exp 1)) := hinv_ν.mul hpow_inv
  rw [one_mul] at hmul
  exact hmul.congr fun n ↦ by rw [mul_inv, mul_comm]

/-- Asymptotic test-count scaling in the uniform-level case: when `∀ n r, K n r = K₀ n`,
`K₀ n → ∞`, and `\nu_0(n) = (d K₀(n)) / (d K₀(n) + 1)`,
`ddTLevel (K n) (\nu_0 n) ⊤ / ((d K₀(n)) \ln K₀(n)) → e`. -/
theorem tendsto_uniform_ddTLevel_top_div {d : ℕ} [NeZero d] {K₀ : ℕ → ℕ}
    {K : ℕ → Fin d → ℕ} (hu : ∀ n r, K n r = K₀ n) (hK₀ : Tendsto K₀ atTop atTop) :
    let Ktot : ℕ → ℕ := fun n ↦ d * K₀ n
    let ν₀ : ℕ → ℝ := fun n ↦ (Ktot n : ℝ) / ((Ktot n : ℝ) + 1)
    Tendsto (fun n ↦ ddTLevel (K n) (ν₀ n) ⊤ / ((Ktot n : ℝ) * Real.log (K₀ n)))
      atTop (𝓝 (Real.exp 1)) := by
  intro Ktot ν₀
  have hd_pos : 0 < d := NeZero.pos d
  have hK₀r : Tendsto (fun n ↦ (K₀ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK₀
  have hKtot_r : Tendsto (fun n ↦ (Ktot n : ℝ)) atTop atTop := by
    have ht := (tendsto_const_nhds (x := (d : ℝ))).pos_mul_atTop (Nat.cast_pos.mpr hd_pos) hK₀r
    exact ht.congr fun n ↦ by dsimp only [Ktot]; push_cast; rfl
  have hKtot : Tendsto Ktot atTop atTop := tendsto_natCast_atTop_iff.mp hKtot_r
  have hcoeff := tendsto_uniform_dd_opt_coeff hKtot
  refine hcoeff.congr' ?_
  filter_upwards [hK₀.eventually_gt_atTop 1] with n hK₀1
  have hK₀_pos : (0 : ℝ) < K₀ n := Nat.cast_pos.mpr (zero_lt_one.trans hK₀1)
  have hlog_pos : 0 < Real.log (K₀ n) := Real.log_pos (by exact_mod_cast hK₀1)
  have hKtot_pos : (0 : ℝ) < Ktot n := by
    dsimp only [Ktot]; push_cast; exact mul_pos (Nat.cast_pos.mpr hd_pos) hK₀_pos
  have hsum : ∑ t : Fin d, K n t = Ktot n := by
    rw [Finset.sum_congr rfl (fun t _ ↦ hu n t), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [ddTLevel_def, ddPsi_top_eq_pow, hsum, hu n ⊤]
  dsimp only [Ktot, ν₀] at hKtot_pos ⊢
  field_simp [hKtot_pos.ne', hlog_pos.ne']

/-! ### Non-vacuity benchmark witness -/

/-- Concrete joint non-vacuity witness on `d = 2`, `N = 5`, `K = ![1, 2]`, `T = 162`, `p = 1 / 3`,
`ε = 1 / 2`: all hypotheses of `dd_decoderErrorProb_le_of_thresholds` hold, and
`0 < decoderErrorProb (T := 162) hK p ddEstimate < 1`, while the finite-sample DD upper bound is
strictly less than `1`. -/
theorem ddAchievability_benchmark_witness :
    let K : Fin 2 → ℕ := ![1, 2]
    let hK : ∑ r, K r ≤ 5 := by decide
    let p : unitInterval := ⟨1 / 3, by norm_num⟩
    (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) ∧
      0 < decoderErrorProb (T := 162) hK p ddEstimate ∧
      decoderErrorProb (T := 162) hK p ddEstimate ≤
        (∑ r : Fin 2, if K r = 0 then (0 : ℝ) else
          let gStar : ℝ := ((5 - ∑ s, K s : ℕ) : ℝ) *
            Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 - 1 / 2))
          (K r : ℝ) *
              Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (162 : ℕ))) +
            Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 / 2))) ∧
      (∑ r : Fin 2, if K r = 0 then (0 : ℝ) else
        let gStar : ℝ := ((5 - ∑ s, K s : ℕ) : ℝ) *
          Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 - 1 / 2))
        (K r : ℝ) *
            Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (162 : ℕ))) +
          Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 / 2))) < 1 := by
  intro K hK p
  have hKsum : ∑ r, K r = 3 := by decide
  have hp_eq : (p : ℝ) = (1 : ℝ) / (∑ r, K r : ℕ) := by simp [p, hKsum]
  have hpos_err : 0 < decoderErrorProb (T := 162) hK p ddEstimate := by
    let u₀ : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2), ⊤, ⊤]
    let x₀ : TestMatrix 162 5 := fun _ _ ↦ false
    have hne : ddEstimate x₀ (testOutcome x₀ u₀) ≠ u₀ := fun heq ↦ by
      have h0 := congrFun heq 0
      have hno : ¬ ∃ t : Fin 162, IsSolePDInTest x₀ (testOutcome x₀ u₀) t 0 := by
        rintro ⟨t, _, hti, _⟩; simp [x₀] at hti
      rw [ddEstimate_def, ite_eq_right_iff.mpr fun h ↦ absurd h hno] at h0
      exact absurd h0 (by decide)
    have hpt_pos : 0 < (jointTestMeasure 162 hK p).real {(u₀, x₀)} := by
      rw [measureReal_def, jointTestMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        combinatorialPriorMeasure_real_singleton_of_mem hK (by decide),
        bernoulliDesignMeasure_real_singleton]
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.deficientMultinomial_pos_of_le hK))) ?_
      exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ by simp [x₀, p]; norm_num
    rw [decoderErrorProb_def]
    exact hpt_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hne))
  have hexp_lt : Real.exp (-(100 / 27 : ℝ)) < 1 / 20 := by
    rw [Real.exp_neg]
    have hgt : (20 : ℝ) < Real.exp (100 / 27 : ℝ) := by
      have hpow : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
        rw [show (3 : ℝ) = (3 : ℕ) • (1 : ℝ) by norm_num, Real.exp_nsmul]
        exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
          (by norm_num) (by norm_num)
      have h3_le : (3 : ℝ) ≤ 100 / 27 := by norm_num
      linarith [Real.exp_le_exp.mpr h3_le, show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hbd_lt : (∑ r : Fin 2, if K r = 0 then (0 : ℝ) else
      let gStar : ℝ := ((5 - ∑ s, K s : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 - 1 / 2))
      (K r : ℝ) *
          Real.exp (-(soleDefectiveProb K (p : ℝ) r * (1 - (p : ℝ) * gStar) * (162 : ℕ))) +
        Real.exp (-(p : ℝ) * levelTailAvoidProb K (p : ℝ) r * (162 : ℕ) * (1 / 2))) < 1 := by
    rw [Fin.sum_univ_two, hKsum]
    have hK0 : K 0 = 1 := rfl
    have hK1 : K 1 = 2 := rfl
    have hIic0 : ∑ x ∈ Finset.Iic (0 : Fin 2), K x = 1 := by decide
    have hIic1 : ∑ x ∈ Finset.Iic (1 : Fin 2), K x = 3 := by decide
    have hpsi0 : levelTailAvoidProb K (p : ℝ) 0 = 2 / 3 := by
      rw [levelTailAvoidProb_eq_pow, hIic0]; norm_num [p]
    have hpsi1 : levelTailAvoidProb K (p : ℝ) 1 = 8 / 27 := by
      rw [levelTailAvoidProb_eq_pow, hIic1]; norm_num [p]
    have hq0 : soleDefectiveProb K (p : ℝ) 0 = 1 / 3 := by
      rw [soleDefectiveProb_eq_of_pos (p : ℝ) (by decide : 1 ≤ K 0), hIic0]; norm_num [p]
    have hq1 : soleDefectiveProb K (p : ℝ) 1 = 4 / 27 := by
      rw [soleDefectiveProb_eq_of_pos (p : ℝ) (by decide : 1 ≤ K 1), hIic1]; norm_num [p]
    simp only [hK0, hK1, hpsi0, hpsi1, hq0, hq1, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat]
    have hg0 : (1 : ℝ) - (p : ℝ) * (((5 - 3 : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 - 1 / 2))) ≥ 29 / 30 := by
      have hex0 : Real.exp (-(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 - 1 / 2)) < 1 / 20 := by
        have heq : -(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 - 1 / 2) = -18 := by norm_num [p]
        rw [heq]; exact (Real.exp_le_exp.mpr (by norm_num)).trans_lt hexp_lt
      norm_num [p]; linarith
    have hg1 : (1 : ℝ) - (p : ℝ) * (((5 - 3 : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 - 1 / 2))) ≥ 29 / 30 := by
      have hex1 : Real.exp (-(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 - 1 / 2)) < 1 / 20 := by
        have heq : -(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 - 1 / 2) = -8 := by norm_num [p]
        rw [heq]; exact (Real.exp_le_exp.mpr (by norm_num)).trans_lt hexp_lt
      norm_num [p]; linarith
    have he1 : Real.exp (-((1 / 3 : ℝ) * (1 - (p : ℝ) * (((5 - 3 : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 - 1 / 2)))) * (162 : ℕ))) < 1 / 20 := by
      refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_lt
      nlinarith
    have he2 : Real.exp (-(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 / 2)) < 1 / 20 := by
      have heq : -(p : ℝ) * (2 / 3) * (162 : ℕ) * (1 / 2) = -18 := by norm_num [p]
      rw [heq]; exact (Real.exp_le_exp.mpr (by norm_num)).trans_lt hexp_lt
    have he3 : Real.exp (-((4 / 27 : ℝ) * (1 - (p : ℝ) * (((5 - 3 : ℕ) : ℝ) *
        Real.exp (-(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 - 1 / 2)))) * (162 : ℕ))) < 1 / 20 := by
      refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_lt
      nlinarith
    have he4 : Real.exp (-(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 / 2)) < 1 / 20 := by
      have heq : -(p : ℝ) * (8 / 27) * (162 : ℕ) * (1 / 2) = -8 := by norm_num [p]
      rw [heq]; exact (Real.exp_le_exp.mpr (by norm_num)).trans_lt hexp_lt
    linarith
  exact ⟨hp_eq, hpos_err, dd_decoderErrorProb_le_of_thresholds (T := 162) hK p (1 / 2), hbd_lt⟩

end

end Papers.arxiv_2309_07264
