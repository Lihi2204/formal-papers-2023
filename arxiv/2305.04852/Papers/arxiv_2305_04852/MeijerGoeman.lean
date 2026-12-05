module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.MeijerGoemanConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Sample Suboptimality of the Meijer–Goeman Procedure

This module formalizes Section 4.1 and Appendix C.2.4 of Müller, Reeve, Cannings, and Samworth
(`arXiv:2305.04852v1`), proved under standard Lean axioms:

1. The `m`-observation upper-hull minimax lower bound `Ω(m^{-1/d})` over
   `upperHullControlSets n m hm τ α (classMon d σ ∩ classReg d τ γ lam θ)` (`prop_lowerBound_m`).
2. The finite-sample worst-case regret lower bound
   `Ω(n^{-1/(2γ+d+1)} (log_+ n)^{-2/d})` for the Meijer–Goeman selection set `mgSelectionSet` over
   both the all-parent (`ω = 0`) and any-parent (`ω = 1`) variants and all `m ∈ [n]` and positive
   leaf weights `v ∈ (0, ∞)^m` (`prop_negative_res_MG_finite_sample`).

## Main declarations

* `Papers.«arxiv-2305.04852».prop_lowerBound_m`:
  minimax lower bound `c / m^{1/d}` over `upperHullControlSets`.
* `Papers.«arxiv-2305.04852».prop_negative_res_MG_finite_sample`:
  finite-sample lower bound `c / (n^{1/(2γ+d+1)} (log_+ n)^{2/d})` for `mgSelectionSet`.

## Source correspondence

* Appendix C.2, Section 4 (`ISS.tex` lines 2750–2840) and Section 4.1 (`ISS.tex` lines 740–762):
  `\label{prop:lowerBound_m}` (`prop_lowerBound_m`),
  `\label{prop:negative_res_MG_finite_sample}` (`prop_negative_res_MG_finite_sample`).

## Formalization notes

* In the proof of `\label{prop:negative_res_MG_finite_sample}` (`ISS.tex` line 2824,
  `arXiv:2305.04852v1`), the union bound sets `\delta = 1/2`, whereas Lemma 29
  (`\label{lemma:negativeMG_grid_pvalues}`) requires `\delta \in (0, 1/2)`. Setting `\delta = 1/4`
  satisfies all four high-probability events simultaneously with total failure probability at most
  `3 \delta / 4 < 1/2`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 4: Upper-Hull Lower Bound and Proposition 25 -/

private lemma mg_expectedRegret_mem_Icc {d n : ℕ} {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ : ℝ) (Â : Sample d n → Set (Fin d → ℝ)) :
    (∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) ∈
      Set.Icc (0 : ℝ) 1 := by
  let _ := ((isJointProbLaw_def P).mp hP).1
  let _ := hP.isProbabilityMeasure_sampleMeasure n
  by_cases hint : Integrable (fun 𝒟 ↦ P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟))
      (P.sampleMeasure n)
  · exact ⟨integral_nonneg fun _ ↦ measureReal_nonneg, (integral_mono hint (integrable_const 1)
      fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans_eq (by simp)⟩
  · rw [integral_undef hint]
    exact ⟨le_rfl, zero_le_one⟩

private lemma mg_emptySelectionRule_mem_upperHullControlSets {d n m : ℕ} (hm : m ≤ n) (τ : ℝ)
    {α : ℝ} (hα : 0 ≤ α) {Fam : Set (CovariateResponseLaw d)}
    (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    (fun _ : Sample d n ↦ (∅ : Set (Fin d → ℝ))) ∈ upperHullControlSets n m hm τ α Fam := by
  rw [mem_upperHullControlSets_iff]
  refine ⟨mem_typeIControlSets_iff.mpr ⟨?_, fun P hP ↦ ?_⟩,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ ⟨∅, by simp⟩⟩
  · rw [isBorelSelectionRule_def]
    refine ⟨fun _ ↦ .empty, ?_, fun _ _ ↦ ?_⟩
    · simp
    · simp
  · let _ := (hFam P hP).isProbabilityMeasure_sampleMeasure n
    rw [show {𝒟 : Sample d n | (∅ : Set (Fin d → ℝ)) ⊆ superLevelSet τ P.regFun} = Set.univ by
      ext 𝒟; simp, probReal_univ]
    linarith

private lemma mg_bddBelow_regret_upperHull {d n m : ℕ} (hm : m ≤ n) {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (τ α : ℝ) (Fam : Set (CovariateResponseLaw d)) :
    BddBelow (Set.range fun Â : ↑(upperHullControlSets n m hm τ α Fam) ↦
      ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â.1 𝒟) ∂(P.sampleMeasure n)) :=
  ⟨0, by rintro _ ⟨Â, rfl⟩; exact (mg_expectedRegret_mem_Icc hP τ Â.1).1⟩

private lemma mg_bddAbove_iInf_upperHull {d n m : ℕ} (hm : m ≤ n) (τ : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    BddAbove (Set.range fun P : ↑Fam ↦ ⨅ Â : ↑(upperHullControlSets n m hm τ α Fam),
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, rfl⟩
  let Â₀ : ↑(upperHullControlSets n m hm τ α Fam) :=
    ⟨fun _ ↦ ∅, mg_emptySelectionRule_mem_upperHullControlSets hm τ hα hFam⟩
  exact (ciInf_le (mg_bddBelow_regret_upperHull hm (hFam P.1 P.2) τ α Fam) Â₀).trans
    (mg_expectedRegret_mem_Icc (hFam P.1 P.2) τ Â₀.1).2

private lemma mg_bddAbove_regret_fam {d n : ℕ} (τ : ℝ) {Fam : Set (CovariateResponseLaw d)}
    (hFam : ∀ P ∈ Fam, IsJointProbLaw P) (Â : Sample d n → Set (Fin d → ℝ)) :
    BddAbove (Set.range fun P : ↑Fam ↦
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â 𝒟) ∂(P.1.sampleMeasure n)) :=
  ⟨1, by rintro _ ⟨P, rfl⟩; exact (mg_expectedRegret_mem_Icc (hFam P.1 P.2) τ Â).2⟩

private lemma mg_bddBelow_regret_weight {d n m : ℕ} (hm : m ≤ n) {P : CovariateResponseLaw d}
    (hP : IsJointProbLaw P) (ω : Fin 2) (σ τ α : ℝ) :
    BddBelow (Set.range fun v : {v : Fin m → ℝ // ∀ i, 0 < v i} ↦
      ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v.1 𝒟)
        ∂(P.sampleMeasure n)) :=
  ⟨0, by rintro _ ⟨v, rfl⟩; exact (mg_expectedRegret_mem_Icc hP τ _).1⟩

private lemma mg_bddAbove_iInf_weight {d n m : ℕ} (hm : m ≤ n) (ω : Fin 2) (σ τ α : ℝ)
    {Fam : Set (CovariateResponseLaw d)} (hFam : ∀ P ∈ Fam, IsJointProbLaw P) :
    BddAbove (Set.range fun P : ↑Fam ↦ ⨅ v : {v : Fin m → ℝ // ∀ i, 0 < v i},
      ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ mgSelectionSet ω σ τ α hm v.1 𝒟)
        ∂(P.1.sampleMeasure n)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨P, rfl⟩
  let v₀ : {v : Fin m → ℝ // ∀ i, 0 < v i} := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  exact (ciInf_le (mg_bddBelow_regret_weight hm (hFam P.1 P.2) ω σ τ α) v₀).trans
    (mg_expectedRegret_mem_Icc (hFam P.1 P.2) τ _).2

private lemma mg_sum_gridCell_disjoint_le {d q : ℕ} {τ γ lam : ℝ}
    {W : Finset (Fin d → Fin q)} (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (A : Set (Fin d → ℝ)) :
    ((W.filter (fun j ↦ A ∩ gridCell d q j = ∅)).card : ℝ) * (1 / (q : ℝ) ^ d) ≤
      (unitCubeUnif d).real (superLevelSet τ (antichainRegFun τ γ lam W W) \ A) := by
  classical
  let Smiss := W.filter fun j ↦ A ∩ gridCell d q j = ∅
  rw [← show (unitCubeUnif d).real (⋃ j ∈ Smiss, gridCell d q j) =
      (Smiss.card : ℝ) * (1 / (q : ℝ) ^ d) by
    rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ pairwiseDisjoint_gridCell d q hne)
        fun j _ ↦ measurableSet_gridCell d q j,
      Finset.sum_congr rfl fun j _ ↦ unitCubeUnif_real_gridCell hq j, Finset.sum_const,
      nsmul_eq_mul]]
  refine measureReal_mono fun x hx ↦ ?_
  obtain ⟨j, hj_m, hxj⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hjW, hdisj⟩ := Finset.mem_filter.mp hj_m
  rw [superLevelSet_antichainRegFun hq hlam hW (Finset.Subset.refl W)]
  exact ⟨Or.inl (Set.mem_biUnion hjW hxj),
    fun hxA ↦ Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxA, hxj⟩⟩

private lemma mg_measurableSet_antichain_regFun_superLevelSet {d q : ℕ} (τ γ lam : ℝ)
    (W : Finset (Fin d → Fin q)) (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) :
    MeasurableSet (superLevelSet τ (antichainRegFun τ γ lam W W)) := by
  rw [superLevelSet_antichainRegFun hq hlam hW (Finset.Subset.refl W)]
  exact (W.measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j).union
    (measurableSet_upperGridRegion d q W)

private lemma mg_one_sub_div_pow_ge_half {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ha_ge : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by
    have h1 : 1 / (2 * (m : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    linarith
  have hbern := one_add_mul_le_pow ha_ge m
  rw [show (1 : ℝ) + -(1 / (2 * (m : ℝ))) = 1 - 1 / (2 * (m : ℝ)) by ring,
    show (1 : ℝ) + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne']; ring]
    at hbern
  exact hbern

/-- Minimax lower bound of order `m^{-1/d}` on the worst-case expected regret over all selection
rules in `upperHullControlSets n m hm τ α (classMon d σ ∩ classReg d τ γ lam θ)`. -/
theorem prop_lowerBound_m {d n m : ℕ} {α τ σ γ lam θ : ℝ}
    (hd : 1 ≤ d) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n)
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ) :
    let Fam := classMon d σ ∩ classReg d τ γ lam θ
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, c = 1 / (80 * (2 : ℝ) ^ (1 / (d : ℝ)) * (d : ℝ)) ∧
      (∃ P ∈ Fam, ∀ Â ∈ upperHullControlSets n m hm τ α Fam,
        c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤
          ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ Â 𝒟) ∂(P.sampleMeasure n)) ∧
      (c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤
        ⨆ (P : ↑Fam), ⨅ (Â : ↑(upperHullControlSets n m hm τ α Fam)),
          ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)) ∧
      (c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤
        ⨅ (Â : ↑(upperHullControlSets n m hm τ α Fam)), ⨆ (P : ↑Fam),
          ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \ Â.1 𝒟) ∂(P.1.sampleMeasure n)) := by
  classical
  intro Fam
  let _ := hn
  let _ := hσ
  have hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P := fun P hP ↦ (mem_classMon_iff.mp hP.1).1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let c : ℝ := 1 / (80 * (2 : ℝ) ^ (1 / (d : ℝ)) * (d : ℝ))
  have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := by
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hden_ge : 80 ≤ 80 * (2 : ℝ) ^ (1 / (d : ℝ)) * (d : ℝ) := by nlinarith
    exact ⟨by dsimp [c]; positivity, by dsimp [c]; rw [div_lt_one (by positivity)]; linarith⟩
  let rQ : ℝ := (2 * (m : ℝ)) ^ (1 / (d : ℝ))
  have hrQ_ge1 : 1 ≤ rQ := Real.one_le_rpow (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm1])
    (by positivity)
  let q : ℕ := ⌈rQ⌉₊
  have hq : 1 ≤ q := Nat.ceil_pos.mpr (zero_lt_one.trans_le hrQ_ge1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_le_2rQ : (q : ℝ) ≤ 2 * rQ :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hrQ_ge1)).le.trans (by linarith)
  have hrQ_le_q : rQ ≤ (q : ℝ) := Nat.le_ceil rQ
  have h2m_le_qd : 2 * (m : ℝ) ≤ (q : ℝ) ^ d := by
    have h1 := Real.rpow_le_rpow (zero_le_one.trans hrQ_ge1) hrQ_le_q hd_pos.le
    rw [show rQ ^ (d : ℝ) = 2 * (m : ℝ) by
        dsimp [rQ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne',
          Real.rpow_one],
      Real.rpow_natCast] at h1
    exact h1
  obtain ⟨W, hW, hW_pos, hW_card⟩ := exists_antichain_grid_card_ge (q := q) hd hq
  have hW_pos_r : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hW_pos
  let P_star := antichainLaw d q σ τ γ lam W W
  have hP_mem : P_star ∈ Fam :=
    antichainLaw_mem_classMon_inter_classReg σ τ hd hq hγ hlam hθ hW (Finset.Subset.refl W)
  have hP_prob : IsJointProbLaw P_star := isJointProbLaw_antichainLaw d q σ τ γ lam W W
  let μ := P_star.sampleMeasure n
  let _ : IsProbabilityMeasure μ := hP_prob.isProbabilityMeasure_sampleMeasure n
  let Stilde : Sample d n → Finset (Fin d → Fin q) := fun 𝒟 ↦
    W.filter fun j : Fin d → Fin q ↦ ∃ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∈ gridCell d q j
  let MissRatio : Sample d n → ℝ := fun 𝒟 ↦ ((W \ Stilde 𝒟).card : ℝ) / (W.card : ℝ)
  have hMiss_meas : Measurable MissRatio := by
    have hcard_eq : (fun 𝒟 : Sample d n ↦ ((W \ Stilde 𝒟).card : ℝ)) = fun 𝒟 ↦
        ∑ j ∈ W, ({𝒟' : Sample d n |
          ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j}).indicator 1 𝒟 := by
      ext 𝒟
      have hsub : W \ Stilde 𝒟 = W.filter fun j : Fin d → Fin q ↦
          ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j := by
        ext j; simp only [Stilde, Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [hsub, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j
      · rw [ite_eq_left hj, Set.indicator_of_mem hj, Pi.one_apply]; norm_num
      · rw [ite_eq_right hj, Set.indicator_of_notMem hj]; norm_num
    refine Measurable.div_const (hcard_eq ▸ Finset.measurable_sum W fun j _ ↦ ?_) _
    have hE_j : MeasurableSet {𝒟' : Sample d n |
        ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} := by
      have heq : {𝒟' : Sample d n |
          ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} =
          ⋂ i : Fin m, {𝒟' : Sample d n | (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} := by
        ext 𝒟'; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurableSet_gridCell d q j).compl.preimage
          (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i)))
    exact measurable_const.indicator hE_j
  have hMiss_int : Integrable MissRatio μ :=
    Integrable.of_mem_Icc 0 1 hMiss_meas.aemeasurable (Eventually.of_forall fun 𝒟 ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hW_pos_r.le,
        (div_le_one hW_pos_r).mpr (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)⟩)
  have hmiss_prob_j : ∀ j : Fin d → Fin q,
      μ.real {𝒟 : Sample d n | ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j} =
        (1 - 1 / (q : ℝ) ^ d) ^ m := fun j ↦ by
    let B : Set (Fin d → ℝ) := (gridCell d q j)ᶜ
    have hB_meas : MeasurableSet B := (measurableSet_gridCell d q j).compl
    have hP_joint : IsProbabilityMeasure P_star.jointMeasure :=
      hP_prob.isProbabilityMeasure_jointMeasure
    have hfst : P_star.jointMeasure.map Prod.fst = unitCubeUnif d := by
      rw [CovariateResponseLaw.jointMeasure_def]
      change (P_star.marginal ⊗ₘ P_star.cond).fst = unitCubeUnif d
      let _ := ((isJointProbLaw_def P_star).mp hP_prob).1
      let _ := ((isJointProbLaw_def P_star).mp hP_prob).2
      rw [Measure.fst_compProd, antichainLaw_marginal]
    have hB_single : P_star.jointMeasure.real (Prod.fst ⁻¹' B) = 1 - 1 / (q : ℝ) ^ d := by
      rw [← map_measureReal_apply measurable_fst hB_meas, hfst,
        probReal_compl_eq_one_sub (measurableSet_gridCell d q j), unitCubeUnif_real_gridCell hq j]
    let S : Set (Sample d n) :=
      ⋂ i : Fin m, (fun 𝒟 : Sample d n ↦ 𝒟 (Fin.castLE hm i)) ⁻¹' (Prod.fst ⁻¹' B)
    have hS_eq : {𝒟 : Sample d n | ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j} = S := by
      ext 𝒟; simp [S, B]
    rw [hS_eq]
    have hev : S = Set.pi Set.univ (fun r : Fin n ↦
        if _ : ∃ i : Fin m, Fin.castLE hm i = r then Prod.fst ⁻¹' B else Set.univ) := by
      ext 𝒟; simp only [S, Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      constructor
      · intro h r; split_ifs with hex
        · obtain ⟨i, rfl⟩ := hex; exact h i
        · exact Set.mem_univ _
      · intro h i; have hi := h (Fin.castLE hm i)
        have hex : ∃ i' : Fin m, Fin.castLE hm i' = Fin.castLE hm i := ⟨i, rfl⟩
        have hi' : 𝒟 (Fin.castLE hm i) ∈ Prod.fst ⁻¹' B := by
          simpa only [hex, ↓reduceDIte] using hi
        exact hi'
    rw [hev, show μ = Measure.pi fun _ : Fin n ↦ P_star.jointMeasure from
      P_star.sampleMeasure_def n, Measure.real, Measure.pi_pi]
    have hprod_fin : (∏ r : Fin n, P_star.jointMeasure
          (if _ : ∃ i : Fin m, Fin.castLE hm i = r then Prod.fst ⁻¹' B else Set.univ)) =
        ∏ r : Fin n, if r.val < m then P_star.jointMeasure (Prod.fst ⁻¹' B) else 1 := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hrm : r.val < m
      · have hex : ∃ i : Fin m, Fin.castLE hm i = r := ⟨⟨r.val, hrm⟩, Fin.ext rfl⟩
        simp only [hex, ↓reduceDIte, ite_eq_left hrm]
      · have hnot : ¬∃ i : Fin m, Fin.castLE hm i = r := fun ⟨i, hi⟩ ↦ hrm (hi ▸ i.isLt)
        simp only [hnot, ↓reduceDIte, ite_eq_right hrm, measure_univ]
    rw [hprod_fin, ENNReal.toReal_prod]
    have htoR : (∏ r : Fin n,
          (if r.val < m then P_star.jointMeasure (Prod.fst ⁻¹' B) else 1).toReal) =
        ∏ r : Fin n, if r.val < m then (P_star.jointMeasure (Prod.fst ⁻¹' B)).toReal else 1 :=
      Finset.prod_congr rfl fun r _ ↦ by
        by_cases hrm : r.val < m
        · rw [ite_eq_left hrm, ite_eq_left hrm]
        · rw [ite_eq_right hrm, ite_eq_right hrm, ENNReal.toReal_one]
    rw [htoR]
    have hsplit_prod := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
      (fun r : Fin n ↦ r.val < m)
      (fun r : Fin n ↦ if r.val < m then (P_star.jointMeasure (Prod.fst ⁻¹' B)).toReal else 1)
    have hfilt_card : (Finset.univ.filter fun r : Fin n ↦ r.val < m).card = m := by
      have heq : Finset.univ.filter (fun r : Fin n ↦ r.val < m) =
          (Finset.univ : Finset (Fin m)).image (Fin.castLE hm) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨⟨r.val, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
    have hprod1 : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < m),
        (if r.val < m then (P_star.jointMeasure (Prod.fst ⁻¹' B)).toReal else 1) =
        (1 - 1 / (q : ℝ) ^ d) ^ m := by
      calc ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < m),
            (if r.val < m then (P_star.jointMeasure (Prod.fst ⁻¹' B)).toReal else 1)
          = ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ r.val < m),
              P_star.jointMeasure.real (Prod.fst ⁻¹' B) :=
            Finset.prod_congr rfl fun r hr ↦ by
              rw [ite_eq_left (Finset.mem_filter.mp hr).2]; rfl
        _ = (1 - 1 / (q : ℝ) ^ d) ^ m := by
            rw [Finset.prod_const, hfilt_card, hB_single]
    have hprod2 : ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬(r.val < m)),
        (if r.val < m then (P_star.jointMeasure (Prod.fst ⁻¹' B)).toReal else 1) = 1 :=
      Finset.prod_eq_one fun r hr ↦ ite_eq_right (Finset.mem_filter.mp hr).2
    rw [← hsplit_prod, hprod1, hprod2, mul_one]
  have hEZ_ge : (1 / 2 : ℝ) ≤ ∫ 𝒟, MissRatio 𝒟 ∂μ := by
    have hsum_int : (∫ 𝒟, ((W \ Stilde 𝒟).card : ℝ) ∂μ) =
        (W.card : ℝ) * (1 - 1 / (q : ℝ) ^ d) ^ m := by
      let f : (Fin d → Fin q) → Sample d n → ℝ := fun j 𝒟 ↦
        ({𝒟' : Sample d n |
          ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j}).indicator 1 𝒟
      have hf_meas : ∀ j, MeasurableSet {𝒟' : Sample d n |
          ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} := fun j ↦ by
        rw [show {𝒟' : Sample d n |
              ∀ i : Fin m, (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} =
            ⋂ i : Fin m, {𝒟' : Sample d n | (𝒟' (Fin.castLE hm i)).1 ∉ gridCell d q j} by
          ext 𝒟'; simp]
        exact MeasurableSet.iInter fun i ↦ (measurableSet_gridCell d q j).compl.preimage
          (measurable_fst.comp (measurable_pi_apply (Fin.castLE hm i)))
      have hcard_eq : (fun 𝒟 ↦ ((W \ Stilde 𝒟).card : ℝ)) = fun 𝒟 ↦ ∑ j ∈ W, f j 𝒟 := by
        ext 𝒟
        have hsub : W \ Stilde 𝒟 = W.filter fun j : Fin d → Fin q ↦
            ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j := by
          ext j; simp only [Stilde, Finset.mem_sdiff, Finset.mem_filter]; tauto
        rw [hsub, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [f]
        by_cases hj : ∀ i : Fin m, (𝒟 (Fin.castLE hm i)).1 ∉ gridCell d q j
        · rw [ite_eq_left hj, Set.indicator_of_mem hj, Pi.one_apply]; norm_num
        · rw [ite_eq_right hj, Set.indicator_of_notMem hj]; norm_num
      have hint_sum : ∀ s : Finset (Fin d → Fin q),
          Integrable (fun 𝒟 ↦ ∑ j ∈ s, f j 𝒟) μ ∧
            (∫ 𝒟, (∑ j ∈ s, f j 𝒟) ∂μ) = ∑ j ∈ s, ∫ 𝒟, f j 𝒟 ∂μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          have ha_i : Integrable (f a) μ := (integrable_const (1 : ℝ)).indicator (hf_meas a)
          rw [show (fun 𝒟 ↦ ∑ j ∈ insert a t, f j 𝒟) = fun 𝒟 ↦ f a 𝒟 + ∑ j ∈ t, f j 𝒟 from
            funext fun _ ↦ Finset.sum_insert ha]
          exact ⟨ha_i.add ih.1, by rw [integral_add ha_i ih.1, ih.2, Finset.sum_insert ha]⟩
      rw [hcard_eq, (hint_sum W).2]
      simp_rw [show ∀ j, ∫ 𝒟, f j 𝒟 ∂μ = (1 - 1 / (q : ℝ) ^ d) ^ m from fun j ↦ by
        dsimp [f]; rw [integral_indicator_one (hf_meas j), hmiss_prob_j j]]
      simp
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (q : ℝ) ^ d) ^ m := by
      have hqd_ge : 2 * (m : ℝ) ≤ (q : ℝ) ^ d := h2m_le_qd
      have hle : 1 / (q : ℝ) ^ d ≤ 1 / (2 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hqd_ge
      have hnn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hdiv : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
        linarith
      exact (mg_one_sub_div_pow_ge_half hm1).trans (pow_le_pow_left₀ hnn (by linarith) m)
    dsimp [MissRatio]
    rw [integral_div, le_div_iff₀ hW_pos_r, hsum_int]
    nlinarith
  let E_miss : Set (Sample d n) := {𝒟 | (1 / 5 : ℝ) ≤ MissRatio 𝒟}
  have hE_miss_m : MeasurableSet E_miss := measurableSet_le measurable_const hMiss_meas
  have hPE_miss : (3 / 8 : ℝ) ≤ μ.real E_miss := by
    have hZ_le1 : ∀ 𝒟, MissRatio 𝒟 ≤ 1 := fun 𝒟 ↦
      (div_le_one hW_pos_r).mpr (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset)
    have hint_ind : Integrable (fun 𝒟 : Sample d n ↦ (4 / 5 : ℝ) * E_miss.indicator 1 𝒟) μ :=
      ((integrable_const 1).indicator hE_miss_m).const_mul _
    have hle_int := integral_mono hMiss_int (hint_ind.add (integrable_const (1 / 5 : ℝ)))
      fun 𝒟 ↦ by
        simp only [Pi.add_apply]
        by_cases h : 𝒟 ∈ E_miss
        · rw [Set.indicator_of_mem h, Pi.one_apply]; linarith [hZ_le1 𝒟]
        · rw [Set.indicator_of_notMem h]
          linarith [not_le.mp (show ¬(1 / 5 : ℝ) ≤ MissRatio 𝒟 from h)]
    change ∫ 𝒟, MissRatio 𝒟 ∂μ ≤ ∫ 𝒟, ((4 / 5 : ℝ) * E_miss.indicator 1 𝒟 + 1 / 5) ∂μ at hle_int
    rw [integral_add hint_ind (integrable_const (1 / 5 : ℝ)), integral_const_mul,
      integral_indicator_one hE_miss_m] at hle_int
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle_int
    linarith
  have hreg_all : ∀ Â ∈ upperHullControlSets n m hm τ α Fam,
      c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤
        ∫ 𝒟, P_star.marginal.real (superLevelSet τ P_star.regFun \ Â 𝒟) ∂μ := by
    intro Â hÂ_mem
    obtain ⟨hÂ_typeI, hÂ_hull⟩ := mem_upperHullControlSets_iff.mp hÂ_mem
    obtain ⟨hÂ_borel, hÂ_ctrl⟩ := mem_typeIControlSets_iff.mp hÂ_typeI
    let E_typeI : Set (Sample d n) := {𝒟 | Â 𝒟 ⊆ superLevelSet τ P_star.regFun}
    have hS_meas : MeasurableSet (superLevelSet τ P_star.regFun) := by
      rw [antichainLaw_regFun]
      exact mg_measurableSet_antichain_regFun_superLevelSet τ γ lam W hq hlam hW
    obtain ⟨hZ_meas, hZ_int⟩ := measurable_regret_of_isBorelSelectionRule hÂ_borel hP_prob hS_meas
    let t : ℝ := (1 / 5 : ℝ) * (W.card : ℝ) * (1 / (q : ℝ) ^ d)
    let E_good : Set (Sample d n) :=
      {𝒟 | t ≤ P_star.marginal.real (superLevelSet τ P_star.regFun \ Â 𝒟)}
    have hE_good_m : MeasurableSet E_good := measurableSet_le measurable_const hZ_meas
    let E_hull : Set (Sample d n) :=
      {𝒟 | ∃ S : Finset (Fin m), Â 𝒟 = {x | ∃ i ∈ S, (𝒟 (Fin.castLE hm i)).1 ≤ x}}
    have hμ_hull : μ.real E_hullᶜ = 0 := by
      have h0 : μ E_hullᶜ = 0 := mem_ae_iff.mp (hÂ_hull P_star hP_mem)
      simp [Measure.real, h0]
    have hsub : E_typeI ⊆ (E_good ∪ E_missᶜ) ∪ E_hullᶜ := by
      intro 𝒟 h𝒟_typeI
      by_cases h𝒟_miss : 𝒟 ∈ E_miss
      · by_cases h𝒟_hull : 𝒟 ∈ E_hull
        · refine Or.inl (Or.inl ?_)
          obtain ⟨S, hS_eq⟩ := h𝒟_hull
          have hsdiff_sub : W \ Stilde 𝒟 ⊆ W.filter (fun j ↦ Â 𝒟 ∩ gridCell d q j = ∅) := by
            intro j hj
            obtain ⟨hjW, hj_not⟩ := Finset.mem_sdiff.mp hj
            refine Finset.mem_filter.mpr ⟨hjW, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
            obtain ⟨hxA, hxj⟩ := hx
            rw [hS_eq] at hxA
            obtain ⟨i, hiS, hzi_le_x⟩ := hxA
            let z_i := (𝒟 (Fin.castLE hm i)).1
            have hzi_A : z_i ∈ Â 𝒟 := by rw [hS_eq]; exact ⟨i, hiS, le_rfl⟩
            have hzi_sup := h𝒟_typeI hzi_A
            rw [antichainLaw_regFun,
              superLevelSet_antichainRegFun hq hlam hW (Finset.Subset.refl W)] at hzi_sup
            rcases hzi_sup with hzi_cells | hzi_upp
            · obtain ⟨j', hj'W, hzij'⟩ := Set.mem_iUnion₂.mp hzi_cells
              by_cases hjj' : j' = j
              · subst hjj'
                exact hj_not (Finset.mem_filter.mpr ⟨hjW, i, hzij'⟩)
              · have hx_not_j' : x ∉ gridCell d q j' :=
                  Set.disjoint_left.mp (pairwiseDisjoint_gridCell d q (Ne.symm hjj')) hxj
                have hx_upp : x ∈ upperGridRegion d q W :=
                  mem_upperGridRegion_iff.mpr ⟨j', hj'W, hx_not_j', z_i, hzij', hzi_le_x⟩
                exact Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW hjW) hxj hx_upp
            · have hx_upp : x ∈ upperGridRegion d q W :=
                isUpperSet_upperGridRegion W hzi_le_x hzi_upp
              exact Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW hjW) hxj hx_upp
          have hcard_le : ((W \ Stilde 𝒟).card : ℝ) ≤
              ((W.filter (fun j ↦ Â 𝒟 ∩ gridCell d q j = ∅)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsdiff_sub
          have hmiss_ge : (1 / 5 : ℝ) * (W.card : ℝ) ≤ ((W \ Stilde 𝒟).card : ℝ) :=
            (le_div_iff₀ hW_pos_r).mp h𝒟_miss
          change t ≤ P_star.marginal.real (superLevelSet τ P_star.regFun \ Â 𝒟)
          rw [antichainLaw_marginal, antichainLaw_regFun]
          exact (mul_le_mul_of_nonneg_right (hmiss_ge.trans hcard_le) (by positivity)).trans
            (mg_sum_gridCell_disjoint_le hq hlam hW (Â 𝒟))
        · exact Or.inr h𝒟_hull
      · exact Or.inl (Or.inr h𝒟_miss)
    have hPE_good : (1 / 8 : ℝ) ≤ μ.real E_good := by
      have htypeI_ge : (3 / 4 : ℝ) ≤ μ.real E_typeI := by
        linarith [hÂ_ctrl P_star hP_mem, hα.2]
      have hu0 : μ.real E_typeI ≤ μ.real ((E_good ∪ E_missᶜ) ∪ E_hullᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
      have hu1 := measureReal_union_le (μ := μ) (E_good ∪ E_missᶜ) E_hullᶜ
      have hu2 := measureReal_union_le (μ := μ) E_good E_missᶜ
      have hmiss_compl : μ.real E_missᶜ ≤ 5 / 8 := by
        rw [probReal_compl_eq_one_sub hE_miss_m]; linarith [hPE_miss]
      linarith
    have ht_nn : 0 ≤ t := by dsimp [t]; positivity
    have hint_ge : (1 / 8 : ℝ) * t ≤
        ∫ 𝒟, P_star.marginal.real (superLevelSet τ P_star.regFun \ Â 𝒟) ∂μ := by
      have h1 : t * μ.real E_good = ∫ 𝒟, (t * E_good.indicator 1 𝒟) ∂μ := by
        rw [integral_const_mul, integral_indicator_one hE_good_m]
      have h2 := integral_mono (((integrable_const 1).indicator hE_good_m).const_mul t)
        hZ_int fun 𝒟 ↦ by
          by_cases h : 𝒟 ∈ E_good
          · rw [Set.indicator_of_mem h, mul_one]; exact h
          · rw [Set.indicator_of_notMem h, mul_zero]; exact measureReal_nonneg
      have h1' : (1 / 8 : ℝ) * t ≤ t * μ.real E_good := by nlinarith
      exact h1'.trans (h1.le.trans h2)
    have hqd_split : (q : ℝ) ^ d = (q : ℝ) ^ (d - 1) * (q : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hcard_bound : 1 / (40 * (d : ℝ) * (q : ℝ)) ≤ (1 / 8 : ℝ) * t := by
      have hdiv : (1 / 8 : ℝ) * t = (W.card : ℝ) / (40 * (q : ℝ) ^ d) := by dsimp [t]; ring
      rw [hdiv, hqd_split]
      have h1 : 1 / (40 * (d : ℝ) * (q : ℝ)) =
          ((q : ℝ) ^ (d - 1) / (d : ℝ)) / (40 * ((q : ℝ) ^ (d - 1) * (q : ℝ))) := by
        field_simp [hd_pos.ne', hq_pos.ne', (pow_pos hq_pos (d - 1)).ne']
      rw [h1]
      exact div_le_div_of_nonneg_right hW_card (by positivity)
    have hq_rpow : (q : ℝ) ≤ 2 * (2 : ℝ) ^ (1 / (d : ℝ)) * (m : ℝ) ^ (1 / (d : ℝ)) := by
      refine hq_le_2rQ.trans_eq ?_
      dsimp [rQ]
      rw [Real.mul_rpow two_pos.le hm_pos.le, mul_assoc]
    have hc_le : c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤ 1 / (40 * (d : ℝ) * (q : ℝ)) := by
      have hm_rpow_pos : 0 < (m : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hm_pos _
      dsimp [c]
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hq_rpow (show 0 ≤ 40 * (d : ℝ) by positivity)
      linarith
    exact hc_le.trans (hcard_bound.trans hint_ge)
  let _ : Nonempty ↑Fam := ⟨⟨P_star, hP_mem⟩⟩
  let _ : Nonempty ↑(upperHullControlSets n m hm τ α Fam) :=
    ⟨⟨fun _ ↦ ∅, mg_emptySelectionRule_mem_upperHullControlSets hm τ hα.1.le hFam_prob⟩⟩
  have hiInf_ge : c * (1 / (m : ℝ) ^ (1 / (d : ℝ))) ≤
      ⨅ (Â : ↑(upperHullControlSets n m hm τ α Fam)),
        ∫ 𝒟, P_star.marginal.real (superLevelSet τ P_star.regFun \ Â.1 𝒟) ∂μ :=
    le_ciInf fun Â ↦ hreg_all Â.1 Â.2
  refine ⟨c, hc_mem, rfl, ⟨P_star, hP_mem, hreg_all⟩,
    hiInf_ge.trans (le_ciSup (mg_bddAbove_iInf_upperHull hm τ hα.1.le hFam_prob) ⟨P_star, hP_mem⟩),
    le_ciInf fun Â ↦ (hreg_all Â.1 Â.2).trans
      (le_ciSup (mg_bddAbove_regret_fam τ hFam_prob Â.1) ⟨P_star, hP_mem⟩)⟩

private lemma mg_measureReal_biUnion_le_local {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hunion : (⋃ i ∈ insert a t, E i) = E a ∪ ⋃ i ∈ t, E i := by simp
    rw [hunion, Finset.sum_insert ha]
    have hu := measureReal_union_le (μ := μ) (E a) (⋃ i ∈ t, E i)
    linarith

private lemma mg_ncard_eq_card_filter_local {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma mg_measureReal_compl_support_pi {d q n : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q) :
    (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real
      ({X : Fin n → (Fin d → ℝ) |
        ∀ i : Fin n, X i ∈ mgBoxA d ∪ Set.range (mgGridAtom d q)}ᶜ) = 0 := by
  let S : Set (Fin d → ℝ) := mgBoxA d ∪ Set.range (mgGridAtom d q)
  have hS_closed : IsClosed S :=
    (isClosed_mgBoxA d).union (Set.finite_range (mgGridAtom d q)).isClosed
  have hsingle0 : ∀ i : Fin n,
      (Measure.pi fun _ : Fin n ↦ mgMarginal d q).real {X | X i ∉ S} = 0 := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : Fin n ↦ mgMarginal d q) i).map_eq
    have hm : {X : Fin n → (Fin d → ℝ) | X i ∉ S} = Function.eval i ⁻¹' Sᶜ := rfl
    rw [hm, ← map_measureReal_apply (measurable_pi_apply i) hS_closed.measurableSet.compl, hmp]
    have h0 : mgMarginal d q Sᶜ = 0 := by
      rw [mgMarginal_apply_of_subset_compl_atoms hd hq hS_closed.measurableSet.compl
        (fun j hj ↦ hj (Or.inr ⟨j, rfl⟩))]
      have hemp : Sᶜ ∩ mgBoxA d = ∅ := by ext x; simp [S]; tauto
      rw [hemp, measure_empty]
    simp [Measure.real, h0]
  have hcov : ({X : Fin n → (Fin d → ℝ) | ∀ i : Fin n, X i ∈ S}ᶜ) ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), {X : Fin n → (Fin d → ℝ) | X i ∉ S} := by
    intro X hX; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hX
    obtain ⟨i, hi⟩ := hX; exact Set.mem_biUnion (Finset.mem_univ i) hi
  refine le_antisymm ?_ measureReal_nonneg
  exact ((measureReal_mono hcov (measure_ne_top _ _)).trans
    (mg_measureReal_biUnion_le_local _ Finset.univ _)).trans_eq
    (Finset.sum_eq_zero fun i _ ↦ hsingle0 i)

private lemma mg_large_regret_bound {d q n m : ℕ} (hd : 2 ≤ d) (hq1 : 1 ≤ q)
    (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n) (ω : Fin 2)
    {α σ τ γ lam s : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hs_pos : 0 < s) (hs_le_half : s ≤ 1 / 2)
    (hq_ub : (q : ℝ) ≤ (m : ℝ) / (32 * logPlus ((m : ℝ) / (1 / 4 : ℝ))))
    (hq_lo : mgWeightW n m (1 / 4 : ℝ) / (0.72 : ℝ) ≤ (q : ℝ))
    (hs_lo : (8 : ℝ) / (3 * (n : ℝ)) * Real.log (4 * (d : ℝ) / (1 / 4 : ℝ)) ≤ s / (2 : ℝ) ^ (d - 1))
    (hs_hi : s / (2 : ℝ) ^ (d - 1) ≤
      σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
        ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ)))
    {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) :
    let M := (1.7 : ℝ) * σ * Real.sqrt (Real.log ((41.6 : ℝ) / (1 / 4 : ℝ)))
    let P := mgLaw d q σ τ γ lam M
    s / (2 : ℝ) ^ (d + 1) ≤
      ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟)
        ∂(P.sampleMeasure n) := by
  classical
  intro M P
  have hd1 : 1 ≤ d := by omega
  have hM_pos : 0 < M := by
    have hgt1 : 1 < (41.6 : ℝ) / (1 / 4 : ℝ) := by norm_num
    have hlog : 0 < Real.log ((41.6 : ℝ) / (1 / 4 : ℝ)) := Real.log_pos hgt1
    dsimp [M]; positivity
  have hP_prob : IsJointProbLaw P := isJointProbLaw_mgLaw d q σ τ γ lam M
  let μ := P.sampleMeasure n
  let _ : IsProbabilityMeasure μ := hP_prob.isProbabilityMeasure_sampleMeasure n
  let μX := Measure.pi fun _ : Fin n ↦ P.marginal
  let _ : IsProbabilityMeasure P.marginal := ((isJointProbLaw_def P).mp hP_prob).1
  have hS_meas : MeasurableSet (superLevelSet τ P.regFun) := by
    rw [mgLaw_regFun, superLevelSet_mgRegFun hd1 τ hlam.le hM_pos]
    exact (isClosed_upperOrthant (mgOriginA d)).measurableSet
  obtain ⟨hZ_meas, hZ_int⟩ := measurable_regret_of_isBorelSelectionRule
    (isBorelSelectionRule_mgSelectionSet ω σ τ α hm v) hP_prob hS_meas
  let E_bad : Set (Sample d n) :=
    {𝒟 | s / (2 : ℝ) ^ d ≤ P.marginal.real (superLevelSet τ P.regFun \
      mgSelectionSet ω σ τ α hm v 𝒟)}
  have hE_bad_m : MeasurableSet E_bad := measurableSet_le measurable_const hZ_meas
  let S_supp : Set (Fin d → ℝ) := mgBoxA d ∪ Set.range (mgGridAtom d q)
  let E_supp : Set (Fin n → (Fin d → ℝ)) := {X | ∀ i : Fin n, X i ∈ S_supp}
  let E_occ : Set (Fin n → (Fin d → ℝ)) :=
    {X | ∀ j : Fin 2 × Fin q, ∃ i : Fin m, X (Fin.castLE hm i) = mgGridAtom d q j}
  let E_slice : Set (Fin n → (Fin d → ℝ)) :=
    {X | ∀ j : Fin d,
      (({i : Fin n | X i ∈ mgSliceB d s j}.ncard : ℝ) <
        σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) * ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ)))}
  have hE_supp_m : MeasurableSet E_supp := by
    have hS_closed : IsClosed S_supp :=
      (isClosed_mgBoxA d).union (Set.finite_range (mgGridAtom d q)).isClosed
    have heq : E_supp = ⋂ i : Fin n, {X | X i ∈ S_supp} := by ext X; simp [E_supp]
    rw [heq]; exact MeasurableSet.iInter fun i ↦
      hS_closed.measurableSet.preimage (measurable_pi_apply i)
  have hE_occ_m : MeasurableSet E_occ := by
    have heq : E_occ = ⋂ j : Fin 2 × Fin q, ⋃ i : Fin m,
        {X : Fin n → (Fin d → ℝ) | X (Fin.castLE hm i) = mgGridAtom d q j} := by
      ext X; simp [E_occ]
    rw [heq]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply _)
  have hE_slice_m : MeasurableSet E_slice := by
    let Bnd := σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) *
      ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ))
    have heq : E_slice = ⋂ j : Fin d,
        {X : Fin n → (Fin d → ℝ) |
          (∑ i : Fin n, (mgSliceB d s j).indicator 1 (X i)) < Bnd} := by
      ext X; simp only [E_slice, Bnd, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      rw [mg_ncard_eq_card_filter_local]
      have hsum_eq : ((Finset.univ.filter fun i : Fin n ↦ X i ∈ mgSliceB d s j).card : ℝ) =
          ∑ i : Fin n, (mgSliceB d s j).indicator 1 (X i) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : X i ∈ mgSliceB d s j
        · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]; norm_num
        · rw [ite_eq_right h, Set.indicator_of_notMem h]; norm_num
      rw [hsum_eq]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_const.indicator (measurableSet_mgSliceB d s j)).comp (measurable_pi_apply i))
      measurable_const
  let E_goodX : Set (Fin n → (Fin d → ℝ)) := (E_supp ∩ E_occ) ∩ E_slice
  have hE_goodX_m : MeasurableSet E_goodX := (hE_supp_m.inter hE_occ_m).inter hE_slice_m
  have hμX_good : (7 / 8 : ℝ) ≤ μX.real E_goodX := by
    have hμX_eq : μX = Measure.pi fun _ : Fin n ↦ mgMarginal d q := by
      dsimp [μX, P]; rw [mgLaw_marginal]
    have h1 : μX.real E_suppᶜ = 0 := by
      rw [hμX_eq]; exact mg_measureReal_compl_support_pi hd hq1
    have h2 : μX.real E_occᶜ ≤ (1 / 4 : ℝ) / 4 := by
      rw [hμX_eq]; exact lemma_negativeMG_chernoff hd ⟨by norm_num, by norm_num⟩ hm1 hm hq1 hq_ub
    have h3 : μX.real E_sliceᶜ ≤ (1 / 4 : ℝ) / 4 := by
      rw [hμX_eq]
      exact lemma_negativeMG_chernoff_superlevelset hd hn hq1 ⟨by norm_num, le_rfl⟩ hσ hγ hlam
        ⟨hs_pos, hs_le_half⟩ hs_lo hs_hi
    have hcompl_sub : E_goodXᶜ ⊆ (E_suppᶜ ∪ E_occᶜ) ∪ E_sliceᶜ := by
      intro X hX; simp only [E_goodX, Set.compl_inter] at hX; exact hX
    have hu0 := measureReal_mono (μ := μX) hcompl_sub (measure_ne_top _ _)
    have hu1 := measureReal_union_le (μ := μX) (E_suppᶜ ∪ E_occᶜ) E_sliceᶜ
    have hu2 := measureReal_union_le (μ := μX) E_suppᶜ E_occᶜ
    have hprob_compl := probReal_compl_eq_one_sub (μ := μX) hE_goodX_m
    linarith
  have hcond_ge : ∀ X ∈ E_goodX, (3 / 4 : ℝ) ≤ (P.condSampleMeasure X).real E_bad := by
    rintro X ⟨⟨hX_supp, hX_occ⟩, hX_slice⟩
    let _ := hP_prob.isProbabilityMeasure_condSampleMeasure X
    obtain ⟨i_star, hi_eq, hi_max⟩ := exists_mgLastAtomIdx hq1
      (X := fun i : Fin m ↦ X (Fin.castLE hm i)) hX_occ
    have hcount : ∀ i : Fin m,
        X (Fin.castLE hm i) ∈ superLevelSet τ (mgRegFun d τ γ lam M) \
          superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) →
        ({r : Fin n | X r ∈ mgBoxA d ∧ X r ≤ X (Fin.castLE hm i)}.ncard : ℝ) ≤
          σ ^ 2 / (lam ^ 2 * s ^ (2 * γ)) *
            ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ)) := by
      intro i hi_strip
      let x_i := X (Fin.castLE hm i)
      have hx_lo : mgOriginA d ≤ x_i := by
        have h := hi_strip.1; rwa [superLevelSet_mgRegFun hd1 τ hlam.le hM_pos] at h
      have hx_not_add : ¬(∀ l : Fin d, mgOriginA d l + s ≤ x_i l) := by
        have h := hi_strip.2; rwa [superLevelSet_add_mgRegFun hd1 τ hγ hlam hM_pos hs_pos.le] at h
      push Not at hx_not_add
      obtain ⟨j₀, hj₀_lt⟩ := hx_not_add
      have hsub_slice : {r : Fin n | X r ∈ mgBoxA d ∧ X r ≤ x_i} ⊆
          {r : Fin n | X r ∈ mgSliceB d s j₀} := by
        rintro r ⟨hrA, hrx⟩
        refine mem_mgSliceB_iff.mpr fun l ↦ ⟨(mem_mgBoxA_iff.mp hrA l).1, ?_⟩
        split_ifs with hlj
        · subst hlj; exact (hrx l).trans hj₀_lt.le
        · exact (mem_mgBoxA_iff.mp hrA l).2
      have hncard : ({r : Fin n | X r ∈ mgBoxA d ∧ X r ≤ x_i}.ncard : ℝ) ≤
          ({r : Fin n | X r ∈ mgSliceB d s j₀}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub_slice (Set.toFinite _)
      exact hncard.trans (hX_slice j₀).le
    let Ω₂ : Set (Sample d n) :=
      {𝒟 | ∀ c : Fin 2, α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟}
    let Ω₄ : Set (Sample d n) :=
      {𝒟 | ∀ i : Fin m,
        X (Fin.castLE hm i) ∈ superLevelSet τ (mgRegFun d τ γ lam M) \
          superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M) →
        α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}
    have hΩ₂_le : (P.condSampleMeasure X).real Ω₂ᶜ ≤ (1 / 4 : ℝ) / 4 :=
      lemma_negativeMG_grid_pvalues hd hq1 hα ⟨by norm_num, by norm_num⟩ hm hσ hγ hlam le_rfl hi_eq
    have hΩ₄_le : (P.condSampleMeasure X).real Ω₄ᶜ ≤ (1 / 4 : ℝ) / 4 :=
      lemma_negativeMG_uniform hd hq1 hn hm1 hm hα ⟨by norm_num, by norm_num⟩ hσ hγ hlam hM_pos
        hs_pos hq_lo hX_supp hcount
    let _ : ∀ i : Fin n, IsProbabilityMeasure (P.cond (X i)) :=
      fun i ↦ hP_prob.isProbabilityMeasure_cond (X i)
    have hΩ₂_m : MeasurableSet Ω₂ := by
      have heq : Ω₂ = ⋂ c : Fin 2,
          {𝒟 | α < pHat (𝒟 (Fin.castLE hm (i_star c))).1 σ τ 𝒟} := by ext 𝒟; simp [Ω₂]
      rw [heq]; exact MeasurableSet.iInter fun c ↦
        measurableSet_lt measurable_const (measurable_pHat_samplePoint _ σ τ)
    have hΩ₄_m : MeasurableSet Ω₄ := by
      have heq : Ω₄ = ⋂ i : Fin m,
          ({𝒟 : Sample d n | X (Fin.castLE hm i) ∈ superLevelSet τ (mgRegFun d τ γ lam M) \
            superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M)}ᶜ ∪
            {𝒟 | α / (2 : ℝ) ^ (q - 1) < pHat (𝒟 (Fin.castLE hm i)).1 σ τ 𝒟}) := by
        ext 𝒟; simp [Ω₄, imp_iff_not_or]
      rw [heq]; exact MeasurableSet.iInter fun i ↦
        (MeasurableSet.const _).compl.union
          (measurableSet_lt measurable_const (measurable_pHat_samplePoint _ σ τ))
    have hbad_compl : (P.condSampleMeasure X).real E_badᶜ ≤
        (P.condSampleMeasure X).real (Ω₂ᶜ ∪ Ω₄ᶜ) := by
      rw [P.condSampleMeasure_real_apply X hE_bad_m.compl,
        P.condSampleMeasure_real_apply X (hΩ₂_m.compl.union hΩ₄_m.compl)]
      refine measureReal_mono (fun y hy ↦ ?_) (measure_ne_top _ _)
      by_contra hnot
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hy2, hy4⟩ := hnot
      let 𝒟 : Sample d n := fun r ↦ (X r, y r)
      let U₀ : Set (Fin d → ℝ) := superLevelSet (τ + lam * s ^ γ) (mgRegFun d τ γ lam M)
      have hU₀_upp : IsUpperSet U₀ := by
        intro a b hab ha
        dsimp only [U₀] at ha ⊢
        rw [superLevelSet_add_mgRegFun hd1 τ hγ hlam hM_pos hs_pos.le] at ha ⊢
        exact fun l ↦ (ha l).trans (hab l)
      have hsub_rMG := lemma_negativeMG_problematic_setup_subset_upper hd hq1
        (X := fun i : Fin m ↦ X (Fin.castLE hm i))
        (fun i ↦ hX_supp (Fin.castLE hm i)) hX_occ hα
        (p := fun i : Fin m ↦ pHat (X (Fin.castLE hm i)) σ τ 𝒟)
        (fun i ↦ (pHat_mem_Ioc _ σ τ 𝒟).1) hv hi_eq hi_max hy2 ω hU₀_upp
        (fun i hiA hiU₀ ↦ hy4 i ⟨by
          rw [superLevelSet_mgRegFun hd1 τ hlam.le hM_pos]
          exact mgOriginA_le_of_mem_mgBoxA hiA, hiU₀⟩)
      have hsel_sub : mgSelectionSet ω σ τ α hm v 𝒟 ⊆ U₀ := by
        intro z hz
        obtain ⟨j, hjR, hjz⟩ := mem_mgSelectionSet_iff.mp hz
        exact hU₀_upp hjz (hsub_rMG j hjR)
      have hslice_sub : mgSliceB d (s / 2) ⟨0, by omega⟩ ⊆
          superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟 := by
        intro z hz
        refine ⟨?_, fun hz_sel ↦ ?_⟩
        · rw [mgLaw_regFun, superLevelSet_mgRegFun hd1 τ hlam.le hM_pos]
          exact fun l ↦ (mem_mgSliceB_iff.mp hz l).1
        · have hzU₀ := hsel_sub hz_sel
          dsimp only [U₀] at hzU₀
          rw [superLevelSet_add_mgRegFun hd1 τ hγ hlam hM_pos hs_pos.le] at hzU₀
          have hz0 := (mem_mgSliceB_iff.mp hz ⟨0, by omega⟩).2
          simp only [↓reduceIte] at hz0
          linarith [hzU₀ ⟨0, by omega⟩, hs_pos]
      have hmeas_ge : s / (2 : ℝ) ^ d ≤
          P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟) := by
        calc s / (2 : ℝ) ^ d
            = (s / 2) / (2 : ℝ) ^ (d - 1) := by
                have hd_eq : d = (d - 1) + 1 := by omega
                nth_rw 1 [hd_eq]; rw [pow_succ]; ring
          _ = P.marginal.real (mgSliceB d (s / 2) ⟨0, by omega⟩) := by
              dsimp [P]; rw [mgLaw_marginal]
              exact (mgMarginal_real_mgSliceB hd hq1 (by positivity)
                (by linarith [hs_le_half]) ⟨0, by omega⟩).symm
          _ ≤ P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟) :=
              measureReal_mono hslice_sub (measure_ne_top _ _)
      exact hy hmeas_ge
    have hunion := measureReal_union_le (μ := P.condSampleMeasure X) Ω₂ᶜ Ω₄ᶜ
    have hcompl_eq := probReal_compl_eq_one_sub (μ := P.condSampleMeasure X) hE_bad_m
    linarith
  have hμ_bad : (1 / 2 : ℝ) ≤ μ.real E_bad := by
    rw [hP_prob.sampleMeasure_real_apply_eq_integral hE_bad_m]
    have hmeas_cond : Measurable (fun X : Fin n → (Fin d → ℝ) ↦
        (P.condSampleMeasure X).real E_bad) :=
      ((Measure.measurable_coe hE_bad_m).comp
        (hP_prob.measurable_condSampleMeasure n)).ennreal_toReal
    have hint_cond : Integrable (fun X : Fin n → (Fin d → ℝ) ↦
        (P.condSampleMeasure X).real E_bad) μX :=
      Integrable.of_mem_Icc 0 1 hmeas_cond.aemeasurable
        (Eventually.of_forall fun X ↦ by
          let _ := hP_prob.isProbabilityMeasure_condSampleMeasure X
          exact ⟨measureReal_nonneg,
            (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ⟩)
    have h1 : (3 / 4 : ℝ) * μX.real E_goodX =
        ∫ X, ((3 / 4 : ℝ) * E_goodX.indicator 1 X) ∂μX := by
      rw [integral_const_mul, integral_indicator_one hE_goodX_m]
    have h2 := integral_mono
      (((integrable_const 1).indicator hE_goodX_m).const_mul (3 / 4 : ℝ)) hint_cond
      fun X ↦ by
        by_cases hX : X ∈ E_goodX
        · rw [Set.indicator_of_mem hX, mul_one]; exact hcond_ge X hX
        · rw [Set.indicator_of_notMem hX, mul_zero]; exact measureReal_nonneg
    calc (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (7 / 8) := by norm_num
      _ ≤ (3 / 4 : ℝ) * μX.real E_goodX := mul_le_mul_of_nonneg_left hμX_good (by norm_num)
      _ = ∫ X, ((3 / 4 : ℝ) * E_goodX.indicator 1 X) ∂μX := h1
      _ ≤ ∫ X, (P.condSampleMeasure X).real E_bad ∂μX := h2
  have h1 : (s / (2 : ℝ) ^ d) * μ.real E_bad =
      ∫ 𝒟, ((s / (2 : ℝ) ^ d) * E_bad.indicator 1 𝒟) ∂μ := by
    rw [integral_const_mul, integral_indicator_one hE_bad_m]
  have h2 := integral_mono
    (((integrable_const 1).indicator hE_bad_m).const_mul (s / (2 : ℝ) ^ d)) hZ_int
    fun 𝒟 ↦ by
      by_cases h : 𝒟 ∈ E_bad
      · rw [Set.indicator_of_mem h, mul_one]; exact h
      · rw [Set.indicator_of_notMem h, mul_zero]; exact measureReal_nonneg
  have hmul : s / (2 : ℝ) ^ (d + 1) ≤ (s / (2 : ℝ) ^ d) * μ.real E_bad := by
    have hrew : s / (2 : ℝ) ^ (d + 1) = (s / (2 : ℝ) ^ d) * (1 / 2) := by rw [pow_succ]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left hμ_bad (by positivity)
  exact hmul.trans (h1.le.trans h2)

private lemma mg_large_params_exist {d n m : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) (hm : m ≤ n)
    {α σ γ lam E B_s C_s N₁ N₂ : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hE : E = 2 * γ + (d : ℝ) + 1)
    (hBs : B_s = (9 / 3200 : ℝ) * (2 : ℝ) ^ (d - 1) * σ ^ 2 / lam ^ 2)
    (hCs : C_s = ((64000 : ℝ) * B_s) ^ (1 / (2 * γ + 1)))
    (hN₁ : N₁ = Real.exp (B_s * (2 : ℝ) ^ (2 * γ + 1)))
    (hN₂ : N₂ = (((8 / 3 : ℝ) * (2 : ℝ) ^ (d - 1) * Real.log (16 * (d : ℝ))) / C_s) ^
      (E / (2 * γ + (d : ℝ))))
    (hn_large : max N₁ N₂ ≤ (n : ℝ))
    (hm_large : (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) * (logPlus ((n : ℝ) / α)) ^ 2 ≤ (m : ℝ)) :
    ∃ (q : ℕ) (s : ℝ),
      1 ≤ q ∧ 0 < s ∧ s ≤ 1 / 2 ∧
      (q : ℝ) ≤ (m : ℝ) / (32 * logPlus ((m : ℝ) / (1 / 4 : ℝ))) ∧
      mgWeightW n m (1 / 4 : ℝ) / (0.72 : ℝ) ≤ (q : ℝ) ∧
      (8 : ℝ) / (3 * (n : ℝ)) * Real.log (4 * (d : ℝ) / (1 / 4 : ℝ)) ≤
        s / (2 : ℝ) ^ (d - 1) ∧
      s / (2 : ℝ) ^ (d - 1) ≤
        σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
          ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ)) ∧
      C_s / (n : ℝ) ^ (1 / E) ≤ s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hE_pos : 0 < E := by rw [hE]; positivity
  have h2γ1_pos : 0 < 2 * γ + 1 := by positivity
  have h2γd_pos : 0 < 2 * γ + (d : ℝ) := by positivity
  have hBs_pos : 0 < B_s := by rw [hBs]; positivity
  have hCs_pos : 0 < C_s := by
    rw [hCs]; exact Real.rpow_pos_of_pos (mul_pos (by norm_num) hBs_pos) _
  have hlog16d_pos : 0 < Real.log (16 * (d : ℝ)) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.log_pos (by linarith)
  have hα_pos : 0 < α := hα.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
  let Ln : ℝ := logPlus ((n : ℝ) / α)
  have hLn_ge1 : 1 ≤ Ln := one_le_logPlus _
  have hLn_pos : 0 < Ln := zero_lt_one.trans_le hLn_ge1
  have hm_ge_sq : (64000 : ℝ) * Ln ^ 2 ≤ (m : ℝ) := by
    have hn_rpow_ge1 : 1 ≤ (n : ℝ) ^ ((d : ℝ) / E) := Real.one_le_rpow hn_ge1 (by positivity)
    have h2 : (64000 : ℝ) * (1 * Ln ^ 2) ≤ (64000 : ℝ) * ((n : ℝ) ^ ((d : ℝ) / E) * Ln ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hn_rpow_ge1 (sq_nonneg Ln)) (by norm_num)
    have hrew : (64000 : ℝ) * ((n : ℝ) ^ ((d : ℝ) / E) * Ln ^ 2) =
        (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) * Ln ^ 2 := by ring
    linarith only [hm_large, h2, hrew]
  have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_sq
  let q : ℕ := ⌊(m : ℝ) / (32 * Ln)⌋₊
  have hdiv_ge_2000 : 2000 * Ln ≤ (m : ℝ) / (32 * Ln) := by
    rw [le_div_iff₀ (by positivity)]
    have hrew : 2000 * Ln * (32 * Ln) = (64000 : ℝ) * Ln ^ 2 := by ring
    linarith only [hm_ge_sq, hrew]
  have hq1 : 1 ≤ q := Nat.le_floor (by linarith only [hLn_ge1, hdiv_ge_2000])
  have hlp_mδ_le_Ln : logPlus ((m : ℝ) / (1 / 4 : ℝ)) ≤ Ln :=
    monotone_logPlus (div_le_div₀ hn_pos.le hm_le_n hα.1 hα.2)
  have hq_ub : (q : ℝ) ≤ (m : ℝ) / (32 * logPlus ((m : ℝ) / (1 / 4 : ℝ))) :=
    (Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_left hm_pos.le
        (mul_pos (by norm_num) (logPlus_pos _))
        (mul_le_mul_of_nonneg_left hlp_mδ_le_Ln (by norm_num)))
  have hq_ge_div64 : (m : ℝ) / (64 * Ln) ≤ (q : ℝ) := by
    have hfl := (Nat.lt_floor_add_one ((m : ℝ) / (32 * Ln))).le
    have h1000 : 1 ≤ (m : ℝ) / (64 * Ln) := by
      have hh : (m : ℝ) / (64 * Ln) = ((m : ℝ) / (32 * Ln)) / 2 := by ring
      linarith only [hLn_ge1, hdiv_ge_2000, hh]
    have hsplit : (m : ℝ) / (32 * Ln) = 2 * ((m : ℝ) / (64 * Ln)) := by ring
    linarith only [hfl, h1000, hsplit]
  have hq_ge_1000Ln : 1000 * Ln ≤ (q : ℝ) := by
    have h1 : 1000 * Ln ≤ (m : ℝ) / (64 * Ln) := by
      have hh : (m : ℝ) / (64 * Ln) = ((m : ℝ) / (32 * Ln)) / 2 := by ring
      linarith only [hdiv_ge_2000, hh]
    exact h1.trans hq_ge_div64
  have hn_le_divα : (n : ℝ) ≤ (n : ℝ) / α := by
    rw [le_div_iff₀ hα_pos]
    exact mul_le_of_le_one_right hn_pos.le (by linarith only [hα.2])
  have hw_ub : mgWeightW n m (1 / 4 : ℝ) ≤ (346.26 : ℝ) * Ln := by
    have hlog_n_le : logPlus (Real.log (n : ℝ)) ≤ Ln := by
      refine monotone_logPlus ?_
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith only)
      exact h1.trans hn_le_divα
    rw [mgWeightW_def]; linarith only [hlog_n_le, hlp_mδ_le_Ln]
  have hq_lo : mgWeightW n m (1 / 4 : ℝ) / (0.72 : ℝ) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [hw_ub, hq_ge_1000Ln]
  have hgap_q : (9 / 1600 : ℝ) * ((m : ℝ) / Ln) ≤
      (0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ) := by
    have h1 : mgWeightW n m (1 / 4 : ℝ) ≤ (0.36 : ℝ) * (q : ℝ) := by
      linarith only [hw_ub, hq_ge_1000Ln]
    have h2 : (9 / 1600 : ℝ) * ((m : ℝ) / Ln) ≤ (0.36 : ℝ) * (q : ℝ) := by
      have hrew : (9 / 1600 : ℝ) * ((m : ℝ) / Ln) = (0.36 : ℝ) * ((m : ℝ) / (64 * Ln)) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left hq_ge_div64 (by norm_num)
    linarith only [h1, h2]
  let r_mn : ℝ := B_s * ((m : ℝ) / ((n : ℝ) * Ln))
  have hrmn_pos : 0 < r_mn := by dsimp [r_mn]; positivity
  let s : ℝ := r_mn ^ (1 / (2 * γ + 1))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hrmn_pos _
  have hs_pow : s ^ (2 * γ + 1) = r_mn := by
    dsimp [s]; rw [← Real.rpow_mul hrmn_pos.le, one_div_mul_cancel h2γ1_pos.ne', Real.rpow_one]
  have h2_pos : (0 : ℝ) < 2 := two_pos
  have hs_le_half : s ≤ 1 / 2 := by
    have hN₁_le : N₁ ≤ (n : ℝ) := (le_max_left N₁ N₂).trans hn_large
    have hLn_ge_Bs : B_s * (2 : ℝ) ^ (2 * γ + 1) ≤ Ln := by
      have hexp_le : Real.exp (B_s * (2 : ℝ) ^ (2 * γ + 1)) ≤ (n : ℝ) / α := by
        rw [← hN₁]; exact hN₁_le.trans hn_le_divα
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hlog
      exact hlog.trans (le_logPlus_of_pos (by positivity))
    have hmn_le : (m : ℝ) / ((n : ℝ) * Ln) ≤ 1 / (B_s * (2 : ℝ) ^ (2 * γ + 1)) := by
      calc (m : ℝ) / ((n : ℝ) * Ln)
          ≤ (n : ℝ) / ((n : ℝ) * Ln) := div_le_div_of_nonneg_right hm_le_n (by positivity)
        _ = 1 / Ln := by field_simp [hn_pos.ne']
        _ ≤ 1 / (B_s * (2 : ℝ) ^ (2 * γ + 1)) :=
            one_div_le_one_div_of_le (by positivity) hLn_ge_Bs
    have hspow_le : s ^ (2 * γ + 1) ≤ (1 / 2 : ℝ) ^ (2 * γ + 1) := by
      rw [hs_pow, Real.div_rpow zero_le_one h2_pos.le, Real.one_rpow]
      have h2pow_ne : ((2 : ℝ) ^ (2 * γ + 1)) ≠ 0 := (Real.rpow_pos_of_pos h2_pos _).ne'
      calc r_mn ≤ B_s * (1 / (B_s * (2 : ℝ) ^ (2 * γ + 1))) :=
            mul_le_mul_of_nonneg_left hmn_le hBs_pos.le
        _ = 1 / (2 : ℝ) ^ (2 * γ + 1) := by field_simp [hBs_pos.ne', h2pow_ne]
    have hs_inv : (s ^ (2 * γ + 1)) ^ (1 / (2 * γ + 1)) = s := by
      rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel h2γ1_pos.ne', Real.rpow_one]
    have hhalf_inv : ((1 / 2 : ℝ) ^ (2 * γ + 1)) ^ (1 / (2 * γ + 1)) = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h2γ1_pos.ne', Real.rpow_one]
    rw [← hs_inv, ← hhalf_inv]
    exact Real.rpow_le_rpow (by positivity) hspow_le (by positivity)
  have hs_hi : s / (2 : ℝ) ^ (d - 1) ≤
      σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
        ((0.72 : ℝ) * (q : ℝ) - mgWeightW n m (1 / 4 : ℝ)) := by
    have hs_split : s * s ^ (2 * γ) = B_s * ((m : ℝ) / ((n : ℝ) * Ln)) := by
      calc s * s ^ (2 * γ) = s ^ (1 : ℝ) * s ^ (2 * γ) := by rw [Real.rpow_one]
        _ = s ^ (2 * γ + 1) := by rw [← Real.rpow_add hs_pos, add_comm]
        _ = B_s * ((m : ℝ) / ((n : ℝ) * Ln)) := hs_pow
    have hs2γ_pos : 0 < s ^ (2 * γ) := Real.rpow_pos_of_pos hs_pos _
    have h2d1_pos : 0 < (2 : ℝ) ^ (d - 1) := pow_pos h2_pos (d - 1)
    have heq_lhs : s / (2 : ℝ) ^ (d - 1) =
        σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
          ((9 / 1600 : ℝ) * ((m : ℝ) / Ln)) := by
      have hmul_eq : (s / (2 : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ (d - 1) * s ^ (2 * γ)) =
          (σ ^ 2 / (2 * (n : ℝ) * lam ^ 2 * s ^ (2 * γ)) *
            ((9 / 1600 : ℝ) * ((m : ℝ) / Ln))) * ((2 : ℝ) ^ (d - 1) * s ^ (2 * γ)) := by
        have hl : (s / (2 : ℝ) ^ (d - 1)) * ((2 : ℝ) ^ (d - 1) * s ^ (2 * γ)) =
            s * s ^ (2 * γ) := by field_simp [h2d1_pos.ne']
        rw [hl, hs_split, hBs]
        field_simp [hn_pos.ne', hlam.ne', hs2γ_pos.ne', hLn_pos.ne']; ring
      exact mul_right_cancel₀ (mul_pos h2d1_pos hs2γ_pos).ne' hmul_eq
    rw [heq_lhs]
    exact mul_le_mul_of_nonneg_left hgap_q (by positivity)
  have hs_lb_n : C_s / (n : ℝ) ^ (1 / E) ≤ s := by
    have hm_ge1 : (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) * Ln ≤ (m : ℝ) := by
      have hLn_sq : Ln ≤ Ln ^ 2 := by
        simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right hLn_ge1 hLn_pos.le
      have hfac_nn : 0 ≤ (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) := by positivity
      exact (mul_le_mul_of_nonneg_left hLn_sq hfac_nn).trans hm_large
    have hdiv_ge : (64000 : ℝ) * (n : ℝ) ^ (-(2 * γ + 1) / E) ≤
        (m : ℝ) / ((n : ℝ) * Ln) := by
      have hrew : (n : ℝ) ^ (-(2 * γ + 1) / E) = (n : ℝ) ^ ((d : ℝ) / E) / (n : ℝ) := by
        calc (n : ℝ) ^ (-(2 * γ + 1) / E)
            = (n : ℝ) ^ ((d : ℝ) / E - 1) := by
                congr 1; rw [hE]; field_simp [hE_pos.ne']; ring
          _ = (n : ℝ) ^ ((d : ℝ) / E) / (n : ℝ) ^ (1 : ℝ) := Real.rpow_sub hn_pos _ _
          _ = (n : ℝ) ^ ((d : ℝ) / E) / (n : ℝ) := by rw [Real.rpow_one]
      rw [hrew, show (64000 : ℝ) * ((n : ℝ) ^ ((d : ℝ) / E) / (n : ℝ)) =
          ((64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) * Ln) / ((n : ℝ) * Ln) by
        field_simp [hn_pos.ne', hLn_pos.ne']]
      exact div_le_div_of_nonneg_right hm_ge1 (by positivity)
    have hmul_Bs : ((64000 : ℝ) * B_s) * (n : ℝ) ^ (-(2 * γ + 1) / E) ≤ r_mn := by
      dsimp [r_mn]
      exact (mul_le_mul_of_nonneg_left hdiv_ge hBs_pos.le).trans_eq' (by ring)
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) hmul_Bs (by positivity))
    symm
    calc (((64000 : ℝ) * B_s) * (n : ℝ) ^ (-(2 * γ + 1) / E)) ^ (1 / (2 * γ + 1))
        = ((64000 : ℝ) * B_s) ^ (1 / (2 * γ + 1)) *
            ((n : ℝ) ^ (-(2 * γ + 1) / E)) ^ (1 / (2 * γ + 1)) :=
            Real.mul_rpow (by positivity) (by positivity)
      _ = C_s * (n : ℝ) ^ ((-(2 * γ + 1) / E) * (1 / (2 * γ + 1))) := by
            rw [← hCs, ← Real.rpow_mul hn_pos.le]
      _ = C_s * (n : ℝ) ^ (-(1 / E)) := by
            congr 2; field_simp [h2γ1_pos.ne', hE_pos.ne']
      _ = C_s / (n : ℝ) ^ (1 / E) := by
            rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  have hs_lo : (8 : ℝ) / (3 * (n : ℝ)) * Real.log (4 * (d : ℝ) / (1 / 4 : ℝ)) ≤
      s / (2 : ℝ) ^ (d - 1) := by
    have h4d_δ : 4 * (d : ℝ) / (1 / 4 : ℝ) = 16 * (d : ℝ) := by ring
    rw [h4d_δ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hN₂_le : N₂ ≤ (n : ℝ) := (le_max_right N₁ N₂).trans hn_large
    have hN₂_base : 0 < ((8 / 3 : ℝ) * (2 : ℝ) ^ (d - 1) * Real.log (16 * (d : ℝ))) / C_s :=
      div_pos (by positivity) hCs_pos
    have hrpow := Real.rpow_le_rpow (by rw [hN₂]; exact Real.rpow_nonneg hN₂_base.le _) hN₂_le
      (show 0 ≤ (2 * γ + (d : ℝ)) / E by positivity)
    rw [hN₂, ← Real.rpow_mul hN₂_base.le,
      show (E / (2 * γ + (d : ℝ))) * ((2 * γ + (d : ℝ)) / E) = 1 by
        field_simp [hE_pos.ne', h2γd_pos.ne'],
      Real.rpow_one, div_le_iff₀ hCs_pos] at hrpow
    have hns_ge : C_s * (n : ℝ) ^ ((2 * γ + (d : ℝ)) / E) ≤ (n : ℝ) * s := by
      have hexp_eq : (n : ℝ) ^ ((2 * γ + (d : ℝ)) / E) = (n : ℝ) / (n : ℝ) ^ (1 / E) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]
        congr 1; rw [hE]; field_simp [hE_pos.ne']; ring
      rw [hexp_eq, show C_s * ((n : ℝ) / (n : ℝ) ^ (1 / E)) =
          (n : ℝ) * (C_s / (n : ℝ) ^ (1 / E)) by ring]
      exact mul_le_mul_of_nonneg_left hs_lb_n hn_pos.le
    have htarget : 8 * Real.log (16 * (d : ℝ)) * (2 : ℝ) ^ (d - 1) =
        3 * ((8 / 3 : ℝ) * (2 : ℝ) ^ (d - 1) * Real.log (16 * (d : ℝ))) := by ring
    linarith only [hrpow, hns_ge, htarget]
  exact ⟨q, s, hq1, hs_pos, hs_le_half, hq_ub, hq_lo, hs_lo, hs_hi, hs_lb_n⟩

/-- Finite-sample worst-case regret lower bound for the Meijer–Goeman procedure `mgSelectionSet`
over both the all-parent (`ω = 0`) and any-parent (`ω = 1`) variants and all subsample sizes
`m ∈ [n]` and positive leaf weights `v ∈ (0, ∞)^m`. -/
theorem prop_negative_res_MG_finite_sample {d : ℕ} {α σ γ lam : ℝ}
    (hd : 2 ≤ d) (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (hσ : 0 < σ) (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃ c > (0 : ℝ), ∀ (τ : ℝ) {θ : ℝ}, (2 : ℝ) ^ d ≤ θ → ∀ (ω : Fin 2) {n : ℕ}, 1 ≤ n →
      let Fam := classMon d σ ∩ classReg d τ γ lam θ
      (∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ n),
        ∃ P ∈ Fam, ∀ (v : Fin m → ℝ), (∀ i, 0 < v i) →
          c / ((n : ℝ) ^ (1 / (2 * γ + (d : ℝ) + 1)) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
            ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟)
              ∂(P.sampleMeasure n)) ∧
      (c / ((n : ℝ) ^ (1 / (2 * γ + (d : ℝ) + 1)) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
        ⨅ (m : {m : ℕ // 1 ≤ m ∧ m ≤ n}), ⨆ (P : ↑Fam),
          ⨅ (v : {v : Fin m.1 → ℝ // ∀ i, 0 < v i}),
            ∫ 𝒟, P.1.marginal.real (superLevelSet τ P.1.regFun \
              mgSelectionSet ω σ τ α m.2.2 v.1 𝒟) ∂(P.1.sampleMeasure n)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let E : ℝ := 2 * γ + (d : ℝ) + 1
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have h2γ1_pos : 0 < 2 * γ + 1 := by positivity
  have h2γd_pos : 0 < 2 * γ + (d : ℝ) := by positivity
  let B_s : ℝ := (9 / 3200 : ℝ) * (2 : ℝ) ^ (d - 1) * σ ^ 2 / lam ^ 2
  have hBs_pos : 0 < B_s := by dsimp [B_s]; positivity
  let C_s : ℝ := ((64000 : ℝ) * B_s) ^ (1 / (2 * γ + 1))
  have hCs_pos : 0 < C_s := Real.rpow_pos_of_pos (mul_pos (by norm_num) hBs_pos) _
  have hlog16d_pos : 0 < Real.log (16 * (d : ℝ)) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact Real.log_pos (by linarith)
  let N₁ : ℝ := Real.exp (B_s * (2 : ℝ) ^ (2 * γ + 1))
  let N₂ : ℝ :=
    (((8 / 3 : ℝ) * (2 : ℝ) ^ (d - 1) * Real.log (16 * (d : ℝ))) / C_s) ^
      (E / (2 * γ + (d : ℝ)))
  let N₀ : ℝ := max N₁ N₂
  have hN₀_ge1 : 1 ≤ N₀ := (Real.one_le_exp (by positivity)).trans (le_max_left _ _)
  have hN₀_pos : 0 < N₀ := zero_lt_one.trans_le hN₀_ge1
  let c₀ : ℝ := 1 / (80 * (2 : ℝ) ^ (1 / (d : ℝ)) * (d : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let c₁ : ℝ := c₀ / N₀ ^ (1 / (d : ℝ))
  let c₂ : ℝ := c₀ / ((64000 : ℝ) / α ^ 2) ^ (1 / (d : ℝ))
  let c₃ : ℝ := C_s / (2 : ℝ) ^ (d + 1)
  have hα_pos : 0 < α := hα.1
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  let c : ℝ := min c₁ (min c₂ c₃)
  have hc_pos : 0 < c := lt_min (div_pos hc₀_pos (Real.rpow_pos_of_pos hN₀_pos _))
    (lt_min (div_pos hc₀_pos (Real.rpow_pos_of_pos (by positivity) _))
      (div_pos hCs_pos (by positivity)))
  have hc_le1 : c ≤ c₁ := min_le_left _ _
  have hc_le2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, fun τ {θ} hθ ω {n} hn ↦ ?_⟩
  let Fam := classMon d σ ∩ classReg d τ γ lam θ
  have hFam_prob : ∀ P ∈ Fam, IsJointProbLaw P := fun P hP ↦ (mem_classMon_iff.mp hP.1).1
  have hθ1 : 1 < θ := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ d :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) hd)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_ge1 : 1 ≤ (n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn_ge1 (by positivity))
      (Real.one_le_rpow (one_le_logPlus _) (by positivity))
  have hden_pos : 0 < (n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ)) :=
    zero_lt_one.trans_le hden_ge1
  have hmain : ∀ (m : ℕ), 1 ≤ m → ∀ (hm : m ≤ n),
      ∃ P ∈ Fam, ∀ (v : Fin m → ℝ), (∀ i, 0 < v i) →
        c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
          ∫ 𝒟, P.marginal.real (superLevelSet τ P.regFun \ mgSelectionSet ω σ τ α hm v 𝒟)
            ∂(P.sampleMeasure n) := by
    intro m hm1 hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hmg_hull : ∀ (v : Fin m → ℝ), (∀ i, 0 < v i) →
        mgSelectionSet ω σ τ α hm v ∈ upperHullControlSets n m hm τ α Fam := fun v hv ↦
      upperHullControlSets_antitone hm τ α Set.inter_subset_left
        (mgSelectionSet_mem_upperHullControlSets_classMon ω hm hσ hα_Ioo hv)
    let Ln : ℝ := logPlus ((n : ℝ) / α)
    have hLn_ge1 : 1 ≤ Ln := one_le_logPlus _
    have hLn_pos : 0 < Ln := zero_lt_one.trans_le hLn_ge1
    by_cases hn_small : (n : ℝ) < N₀
    · obtain ⟨c', _, rfl, ⟨P_star, hP_mem, hP_lb⟩, _, _⟩ :=
        prop_lowerBound_m (τ := τ) (θ := θ) hd1 hα hn hm1 hm hσ hγ hlam hθ1
      refine ⟨P_star, hP_mem, fun v hv ↦ ?_⟩
      have hm_rpow : (m : ℝ) ^ (1 / (d : ℝ)) ≤ N₀ ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow hm_pos.le (hm_le_n.trans hn_small.le) (by positivity)
      have h1 : c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤ c₁ :=
        (div_le_self hc_pos.le hden_ge1).trans hc_le1
      have h2 : c₁ ≤ c₀ * (1 / (m : ℝ) ^ (1 / (d : ℝ))) := by
        dsimp [c₁]; rw [mul_one_div]
        exact div_le_div_of_nonneg_left hc₀_pos.le (Real.rpow_pos_of_pos hm_pos _) hm_rpow
      exact (h1.trans h2).trans (hP_lb _ (hmg_hull v hv))
    · push Not at hn_small
      by_cases hm_small : (m : ℝ) < (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) * Ln ^ 2
      · obtain ⟨c', _, rfl, ⟨P_star, hP_mem, hP_lb⟩, _, _⟩ :=
          prop_lowerBound_m (τ := τ) (θ := θ) hd1 hα hn hm1 hm hσ hγ hlam hθ1
        refine ⟨P_star, hP_mem, fun v hv ↦ ?_⟩
        have hLn_ub : Ln ≤ (1 / α) * logPlus (n : ℝ) := by
          dsimp [Ln]; rw [div_eq_mul_one_div]
          exact logPlus_mul_le hn_pos (by rw [one_le_div hα_pos]; linarith [hα.2])
        have hLn_sq : Ln ^ 2 ≤ (1 / α ^ 2) * (logPlus (n : ℝ)) ^ 2 := by
          have hsq := pow_le_pow_left₀ hLn_pos.le hLn_ub 2
          rwa [mul_pow, one_div_pow] at hsq
        have hm_ub : (m : ℝ) ≤ ((64000 : ℝ) / α ^ 2) * (n : ℝ) ^ ((d : ℝ) / E) *
            (logPlus (n : ℝ)) ^ 2 := by
          refine hm_small.le.trans ?_
          have hmul := mul_le_mul_of_nonneg_left hLn_sq
            (show 0 ≤ (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) by positivity)
          linarith [show (64000 : ℝ) * (n : ℝ) ^ ((d : ℝ) / E) *
              ((1 / α ^ 2) * (logPlus (n : ℝ)) ^ 2) =
            ((64000 : ℝ) / α ^ 2) * (n : ℝ) ^ ((d : ℝ) / E) * (logPlus (n : ℝ)) ^ 2 by ring]
        have hm_rpow : (m : ℝ) ^ (1 / (d : ℝ)) ≤
            ((64000 : ℝ) / α ^ 2) ^ (1 / (d : ℝ)) *
              ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) := by
          refine (Real.rpow_le_rpow hm_pos.le hm_ub (by positivity)).trans_eq ?_
          have hlp_pos : 0 < logPlus (n : ℝ) := logPlus_pos _
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hn_pos.le,
            show ((d : ℝ) / E) * (1 / (d : ℝ)) = 1 / E by field_simp [hd_pos.ne', hE_pos.ne'],
            ← Real.rpow_natCast (logPlus (n : ℝ)) 2, ← Real.rpow_mul hlp_pos.le]
          push_cast; rw [show (2 : ℝ) * (1 / (d : ℝ)) = 2 / (d : ℝ) by ring, mul_assoc]
        have h1 : c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
            c₂ / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) :=
          div_le_div_of_nonneg_right hc_le2 hden_pos.le
        have h2 : c₂ / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
            c₀ * (1 / (m : ℝ) ^ (1 / (d : ℝ))) := by
          dsimp [c₂]; rw [div_div, mul_one_div]
          exact div_le_div_of_nonneg_left hc₀_pos.le (Real.rpow_pos_of_pos hm_pos _) hm_rpow
        exact (h1.trans h2).trans (hP_lb _ (hmg_hull v hv))
      · push Not at hm_small
        obtain ⟨q, s, hq1, hs_pos, hs_le_half, hq_ub, hq_lo, hs_lo, hs_hi, hs_lb_n⟩ :=
          mg_large_params_exist hd hn hm hα hσ hγ hlam rfl rfl rfl rfl rfl hn_small hm_small
        let M : ℝ := (1.7 : ℝ) * σ * Real.sqrt (Real.log ((41.6 : ℝ) / (1 / 4 : ℝ)))
        have hM_pos : 0 < M := by
          have hgt1 : 1 < (41.6 : ℝ) / (1 / 4 : ℝ) := by norm_num
          have hlog : 0 < Real.log ((41.6 : ℝ) / (1 / 4 : ℝ)) := Real.log_pos hgt1
          dsimp [M]; positivity
        refine ⟨mgLaw d q σ τ γ lam M,
          lemma_negativeMG_distribution hd hq1 τ hσ hγ hlam hM_pos hθ, fun v hv ↦ ?_⟩
        have htarget_le :
            c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
              s / (2 : ℝ) ^ (d + 1) := by
          have hlp_ge1 : 1 ≤ (logPlus (n : ℝ)) ^ (2 / (d : ℝ)) :=
            Real.one_le_rpow (one_le_logPlus _) (by positivity)
          have hc₃_pos : 0 < c₃ := div_pos hCs_pos (by positivity)
          calc c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ)))
              ≤ c₃ / ((n : ℝ) ^ (1 / E) * 1) :=
                div_le_div₀ hc₃_pos.le hc_le3 (by positivity)
                  (mul_le_mul_of_nonneg_left hlp_ge1 (by positivity))
            _ = (C_s / (n : ℝ) ^ (1 / E)) / (2 : ℝ) ^ (d + 1) := by dsimp [c₃]; ring
            _ ≤ s / (2 : ℝ) ^ (d + 1) :=
                div_le_div_of_nonneg_right hs_lb_n (by positivity)
        exact htarget_le.trans (mg_large_regret_bound hd hq1 hn hm1 hm ω hα_Ioo hσ hγ hlam
          hs_pos hs_le_half hq_ub hq_lo hs_lo hs_hi hv)
  refine ⟨hmain, ?_⟩
  let _ : Nonempty {m : ℕ // 1 ≤ m ∧ m ≤ n} := ⟨⟨1, le_rfl, hn⟩⟩
  refine le_ciInf fun m_sub ↦ ?_
  obtain ⟨P₀, hP₀_mem, hP₀_lb⟩ := hmain m_sub.1 m_sub.2.1 m_sub.2.2
  let _ : Nonempty ↑Fam := ⟨⟨P₀, hP₀_mem⟩⟩
  let _ : Nonempty {v : Fin m_sub.1 → ℝ // ∀ i, 0 < v i} := ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩⟩
  have hiInf_v : c / ((n : ℝ) ^ (1 / E) * (logPlus (n : ℝ)) ^ (2 / (d : ℝ))) ≤
      ⨅ (v : {v : Fin m_sub.1 → ℝ // ∀ i, 0 < v i}),
        ∫ 𝒟, P₀.marginal.real (superLevelSet τ P₀.regFun \
          mgSelectionSet ω σ τ α m_sub.2.2 v.1 𝒟) ∂(P₀.sampleMeasure n) :=
    le_ciInf fun v ↦ hP₀_lb v.1 v.2
  exact hiInf_v.trans (le_ciSup
    (mg_bddAbove_iInf_weight m_sub.2.2 ω σ τ α hFam_prob) ⟨P₀, hP₀_mem⟩)

end

end Papers.arxiv_2305_04852
