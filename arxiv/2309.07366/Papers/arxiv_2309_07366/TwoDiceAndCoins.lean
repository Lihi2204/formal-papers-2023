/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas T. Pfeffer, J. Darby Smith, William
   Severa, "Induced Distributions from Generalized Unfair Dice", arXiv:2309.07366 (v1),
   https://arxiv.org/abs/2309.07366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2309_07366.Defs

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.StrongLaw

/-!
# Mutual Singularity for Two Dice and Singularity of Non-i.i.d. Coins

This module formalizes the two-die mutual-singularity result and the independent
non-identically distributed coin-flip singularity result from `arXiv:2309.07366v1`
(*Induced Distributions from Generalized Unfair Dice* by Douglas T. Pfeffer, J. Darby Smith,
and William Severa).

## Main declarations

* `maintheorem3_disjointSupports`, `maintheorem3`, `maintheorem3_of_iid`: two `q`-sided dice
  with distinct face probabilities induce mutually singular distributions with disjoint supports
  on `[0, 1]`.
* `noniidCoin_dyadic_step`: dyadic increment formula for atomless non-i.i.d. coin distributions.
* `continuous_noniidCoinCdf_iff`: exact characterization of continuity of `noniidCoinCdf p`
  in terms of divergence of `∑ i, (1 - max (p i) (1 - p i))`.
* `thm_noniidcoinlips`, `thm_noniidcoinlips_of_indep`: if `p i ∈ [0, 1]` and `p i ↛ 1 / 2`,
  then the induced coin CDF has zero derivative almost everywhere and the distribution is
  singular with respect to Lebesgue measure.
* `exists_noniidCoinCdf_discontinuous`: explicit counterexample showing that the continuity
  claim in the proof of the non-i.i.d. coin theorem fails when `∑ (1 - max (p i) (1 - p i)) < ∞`.
* `nonvacuous_noniidCoin_witness`: non-degenerate non-constant coin sequence (`p 0 ≠ p 1`)
  jointly inhabiting all hypotheses of `thm_noniidcoinlips_of_indep` together with continuity of
  `noniidCoinCdf p`.

## Source correspondence

* `_d_main_dice.tex`: `\label{maintheorem3}` / `\label{twodice1}`,
  `\label{thm:noniidcoinlips}`.

## Formalization Notes

See `README.md#formalization-notes`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_07366

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

/-! ### Shared Countability and Atomlessness Helpers -/

section Helpers

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma measure_eq_zero_of_countable_of_singleton {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (h0 : ∀ a, μ {a} = 0) {s : Set α} (hs : s.Countable) : μ s = 0 := by
  have : Countable s := hs.to_subtype
  have hsub : s ⊆ ⋃ a : s, ({a.1} : Set α) := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  exact measure_mono_null hsub (measure_iUnion_null fun a ↦ h0 a.1)

private lemma countable_preimage_ofDigits_singleton {q : ℕ} (hq : 1 < q) (x : ℝ) :
    ((Real.ofDigits (b := q)) ⁻¹' {x}).Countable := by
  have : NeZero q := ⟨by omega⟩
  by_cases hmem : x ∈ Set.Icc (0 : ℝ) 1
  · rcases eq_or_lt_of_le hmem.1 with rfl | hx0
    · have hsing : (Real.ofDigits (b := q)) ⁻¹' {0} = {fun _ ↦ (0 : Fin q)} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Real.ofDigits_eq_zero_iff]
        exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ by rw [h]; rfl⟩
      rw [hsing]
      exact Set.countable_singleton _
    rcases eq_or_lt_of_le hmem.2 with rfl | hx1
    · have hsing :
          (Real.ofDigits (b := q)) ⁻¹' {1} =
            {fun _ ↦ (⟨q - 1, Nat.sub_one_lt (NeZero.ne q)⟩ : Fin q)} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Real.ofDigits_eq_one_iff hq,
          funext_iff, Fin.ext_iff]
        exact forall_congr' fun i ↦ by omega
      rw [hsing]
      exact Set.countable_singleton _
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
    by_cases hqadic : ∃ m N : ℕ, x = (m : ℝ) / (q : ℝ) ^ N
    · have hcard : Nat.card {a : ℕ → Fin q // Real.ofDigits a = x} = 2 :=
        Real.natCard_ofDigits_eq_two hq hx_oo hqadic
      have hfin : Finite {a : ℕ → Fin q // Real.ofDigits a = x} :=
        Nat.finite_of_card_ne_zero (by omega)
      exact (Set.finite_coe_iff.mp hfin : ((Real.ofDigits (b := q)) ⁻¹' {x}).Finite).countable
    · obtain ⟨a, ha, huniq⟩ := (Real.existsUnique_ofDigits_eq_iff hq hx_oo).mpr hqadic
      have hsing : (Real.ofDigits (b := q)) ⁻¹' {x} = {a} :=
        Set.ext fun b ↦ ⟨huniq b, fun h ↦ h ▸ ha⟩
      rw [hsing]
      exact Set.countable_singleton a
  · have hemp : (Real.ofDigits (b := q)) ⁻¹' {x} = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hmem (h ▸ ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩)
    rw [hemp]
    exact Set.countable_empty

private lemma countable_eventually_eq {q : ℕ} (b : ℕ → Fin q) :
    {ω : ℕ → Fin q | ∃ N : ℕ, ∀ i ≥ N, ω i = b i}.Countable := by
  have hunion :
      {ω : ℕ → Fin q | ∃ N : ℕ, ∀ i ≥ N, ω i = b i} =
        ⋃ N : ℕ, {ω : ℕ → Fin q | ∀ i ≥ N, ω i = b i} := by
    ext ω; simp
  rw [hunion]
  refine Set.countable_iUnion fun N ↦ ?_
  let f : {ω : ℕ → Fin q // ∀ i ≥ N, ω i = b i} → (Fin N → Fin q) := fun ω i ↦ ω.1 i.1
  have hinj : Function.Injective f := by
    intro ω₁ ω₂ h
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i < N
    · exact congrFun h ⟨i, hi⟩
    · rw [ω₁.2 i (not_lt.mp hi), ω₂.2 i (not_lt.mp hi)]
  have : Finite {ω : ℕ → Fin q // ∀ i ≥ N, ω i = b i} := Finite.of_injective f hinj
  exact (Set.finite_coe_iff.mp this).countable

private lemma countable_isTerminatingDigits {q : ℕ} [NeZero q] :
    {ω : ℕ → Fin q | Real.IsTerminatingDigits ω}.Countable := by
  have heq :
      {ω : ℕ → Fin q | Real.IsTerminatingDigits ω} =
        {ω : ℕ → Fin q | ∃ N : ℕ, ∀ i ≥ N, ω i = (0 : Fin q)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.isTerminatingDigits_iff]
    refine exists_congr fun N ↦ forall₂_congr fun i _ ↦ ?_
    rw [Fin.ext_iff, Fin.val_zero]
  rw [heq]
  exact countable_eventually_eq (fun _ ↦ 0)

private lemma dieSpaceMeasure_singleton_eq_zero {q : ℕ} (hq : 1 < q) {p : PMF (Fin q)}
    (hp : HasSubunitWeights p) (a : ℕ → Fin q) : dieSpaceMeasure p {a} = 0 := by
  have : NeZero q := ⟨by omega⟩
  have hr_nonneg : 0 ≤ pMax p := pMax_nonneg p
  have hr_lt : pMax p < 1 := (pMax_lt_one_iff p).mpr hp
  have hle : ∀ n : ℕ, dieSpaceMeasure p {a} ≤ ENNReal.ofReal ((pMax p) ^ n) := fun n ↦ by
    have hsub : ({a} : Set (ℕ → Fin q)) ⊆ prefixCylinder (fun i : Fin n ↦ a i.1) := by
      intro ω hω
      rw [Set.mem_singleton_iff.mp hω, mem_prefixCylinder_iff]
      intro _; rfl
    calc
      dieSpaceMeasure p {a} ≤ dieSpaceMeasure p (prefixCylinder (fun i : Fin n ↦ a i.1)) :=
        measure_mono hsub
      _ = ∏ i : Fin n, p (a i.1) := dieSpaceMeasure_prefixCylinder p _
      _ ≤ ∏ _i : Fin n, ENNReal.ofReal (pMax p) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        rw [← ENNReal.ofReal_toReal (p.apply_ne_top (a i.1))]
        exact ENNReal.ofReal_le_ofReal (le_pMax p (a i.1))
      _ = (ENNReal.ofReal (pMax p)) ^ n := by simp
      _ = ENNReal.ofReal ((pMax p) ^ n) := (ENNReal.ofReal_pow hr_nonneg n).symm
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((pMax p) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

private lemma dieMeasure_singleton_eq_zero {q : ℕ} (hq : 1 < q) {p : PMF (Fin q)}
    (hp : HasSubunitWeights p) (x : ℝ) : dieMeasure p {x} = 0 := by
  rw [dieMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_singleton x)]
  exact measure_eq_zero_of_countable_of_singleton
    (dieSpaceMeasure_singleton_eq_zero hq hp) (countable_preimage_ofDigits_singleton hq x)

private lemma dieMeasure_compl_singleton_eq_zero_of_eq_one {q : ℕ} {p : PMF (Fin q)} {j : Fin q}
    (hj : (p j).toReal = 1) :
    dieMeasure p ({Real.ofDigits (fun _ : ℕ ↦ j)} : Set ℝ)ᶜ = 0 := by
  have hpj : p j = 1 := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top j), hj, ENNReal.ofReal_one]
  have hspace : dieSpaceMeasure p ({fun _ : ℕ ↦ j} : Set (ℕ → Fin q))ᶜ = 0 := by
    have hunion :
        ({fun _ : ℕ ↦ j} : Set (ℕ → Fin q))ᶜ = ⋃ i : ℕ, {ω : ℕ → Fin q | ω i ≠ j} := by
      ext ω; simp [funext_iff]
    rw [hunion]
    refine measure_iUnion_null fun i ↦ ?_
    have hset :
        {ω : ℕ → Fin q | ω i = j} = Set.pi ({i} : Finset ℕ) (fun _ ↦ ({j} : Set (Fin q))) := by
      ext ω; simp
    have hmeas : MeasurableSet {ω : ℕ → Fin q | ω i = j} :=
      (measurableSet_singleton j).preimage (measurable_pi_apply i)
    have hmu1 : dieSpaceMeasure p {ω : ℕ → Fin q | ω i = j} = 1 := by
      rw [hset, dieSpaceMeasure_def,
        Measure.infinitePi_pi (μ := fun _ ↦ p.toMeasure) (s := ({i} : Finset ℕ))
          (mt := fun _ _ ↦ measurableSet_singleton j)]
      simp [hpj]
    have hcompl : {ω : ℕ → Fin q | ω i ≠ j} = {ω : ℕ → Fin q | ω i = j}ᶜ := by ext ω; simp
    rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hmu1, measure_univ, tsub_self]
  rw [dieMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_singleton _).compl]
  exact measure_mono_null (t := ({fun _ : ℕ ↦ j} : Set (ℕ → Fin q))ᶜ)
    (fun ω hω heq ↦ hω (congrArg Real.ofDigits heq)) hspace

private lemma disjointSupports_symm {μ ν : Measure ℝ} (h : DisjointSupports μ ν) :
    DisjointSupports ν μ := by
  rw [disjointSupports_iff] at h ⊢
  rcases h with ⟨Sμ, Sν, hSμ, hSν, hμ, hν, hdisj⟩
  exact ⟨Sν, Sμ, hSν, hSμ, hν, hμ, hdisj.symm⟩

end Helpers

/-! ### Mutual Singularity for Two Differently Weighted Dice -/

section TwoDice

private lemma measurable_digitFreqRatio (q : ℕ) [NeZero q] (j : Fin q) (n : ℕ) :
    Measurable (fun x : ℝ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ)) := by
  have hsum :
      (fun x : ℝ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ)) =
        fun x ↦ ∑ i ∈ Finset.range n, if nonTerminatingDigits q x i = j then (1 : ℝ) else 0 :=
    funext fun x ↦ digitFreqCount_cast_eq_sum (nonTerminatingDigits q x) j n
  have hcount : Measurable (fun x : ℝ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ)) := by
    rw [hsum]
    refine Finset.measurable_sum (Finset.range n) fun i _ ↦ Measurable.ite ?_
      measurable_const measurable_const
    exact (measurableSet_singleton j).preimage (measurable_nonTerminatingDigits_apply q i)
  exact hcount.div_const (n : ℝ)

private lemma measurableSet_digitFreqSupport (q : ℕ) [NeZero q] (p : PMF (Fin q)) :
    MeasurableSet
      (⋂ j : Fin q, Set.Ioc (0 : ℝ) 1 ∩
        {x : ℝ |
          Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
            atTop (𝓝 (p j).toReal)}) :=
  MeasurableSet.iInter fun j ↦ MeasurableSet.inter measurableSet_Ioc
    (measurableSet_tendsto (𝓝 (p j).toReal) (measurable_digitFreqRatio q j))

private lemma dieMeasure_compl_digitFreqSupport_eq_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    {p : PMF (Fin q)} (hp : HasSubunitWeights p) :
    dieMeasure p
      (Set.Icc (0 : ℝ) 1 \
        ⋂ j : Fin q, Set.Ioc (0 : ℝ) 1 ∩
          {x : ℝ |
            Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
              atTop (𝓝 (p j).toReal)}) = 0 := by
  set S : Set ℝ :=
    ⋂ j : Fin q, Set.Ioc (0 : ℝ) 1 ∩
      {x : ℝ |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (p j).toReal)}
  have hS_meas : MeasurableSet S := measurableSet_digitFreqSupport q p
  suffices hae : ∀ᵐ ω ∂dieSpaceMeasure p, Real.ofDigits ω ∈ S by
    rw [dieMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_Icc.diff hS_meas)]
    exact measure_mono_null (fun _ hx ↦ hx.2) (by rwa [ae_iff] at hae)
  have hmem_Ioc : ∀ᵐ ω ∂dieSpaceMeasure p, Real.ofDigits ω ∈ Set.Ioc (0 : ℝ) 1 := by
    have hne : ∀ᵐ ω ∂dieSpaceMeasure p, ω ≠ fun _ ↦ (0 : Fin q) := by
      rw [ae_iff]
      simpa using dieSpaceMeasure_singleton_eq_zero hq hp (fun _ ↦ 0)
    filter_upwards [hne] with ω hω
    refine ⟨lt_of_le_of_ne (Real.ofDigits_nonneg ω) fun heq ↦ hω ?_, Real.ofDigits_le_one ω⟩
    ext i
    exact (Real.ofDigits_eq_zero_iff.mp heq.symm) i
  have hnot_term : ∀ᵐ ω ∂dieSpaceMeasure p, ¬ Real.IsTerminatingDigits ω := by
    rw [ae_iff]
    simpa only [Classical.not_not] using measure_eq_zero_of_countable_of_singleton
      (dieSpaceMeasure_singleton_eq_zero hq hp) (countable_isTerminatingDigits (q := q))
  have hslln : ∀ j : Fin q, ∀ᵐ ω ∂dieSpaceMeasure p,
      Tendsto (fun n : ℕ ↦ (digitFreqCount ω j n : ℝ) / (n : ℝ)) atTop (𝓝 (p j).toReal) := by
    intro j
    let f : Fin q → ℝ := Set.indicator ({j} : Set (Fin q)) 1
    have hlaw := TauCeti.Probability.strong_law_ae_infinitePi p.toMeasure
      (Integrable.of_finite (f := f))
    have hmean : ∫ y, f y ∂p.toMeasure = (p j).toReal := by
      dsimp only [f]
      rw [integral_indicator_one (measurableSet_singleton j), measureReal_def,
        PMF.toMeasure_apply_singleton p j (measurableSet_singleton j)]
    rw [← dieSpaceMeasure_def, hmean] at hlaw
    filter_upwards [hlaw] with ω hω
    have heq :
        (fun n : ℕ ↦ (digitFreqCount ω j n : ℝ) / (n : ℝ)) =
          fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (ω i) := by
      ext n
      rw [digitFreqCount_cast_eq_sum, smul_eq_mul, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    rwa [heq]
  filter_upwards [hmem_Ioc, hnot_term, ae_all_iff.mpr hslln] with ω hIoc hnt hfreq
  have hdig : ω = nonTerminatingDigits q (Real.ofDigits ω) :=
    eq_nonTerminatingDigits_of_ofDigits_eq hq hIoc rfl hnt
  rw [Set.mem_iInter]
  intro j
  refine ⟨hIoc, ?_⟩
  simpa [← hdig] using hfreq j

private lemma ofDigits_const_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (fun j : Fin q ↦ Real.ofDigits (fun _ : ℕ ↦ j)) := by
  intro j k hjk
  dsimp only at hjk
  have hqR : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    linarith
  have hj : Real.ofDigits (fun _ : ℕ ↦ j) = (j : ℝ) / ((q : ℝ) - 1) := by
    simpa using Real.ofDigits_eq_div_of_periodic hq Nat.one_pos (a := fun _ : ℕ ↦ j) fun _ ↦ rfl
  have hk : Real.ofDigits (fun _ : ℕ ↦ k) = (k : ℝ) / ((q : ℝ) - 1) := by
    simpa using Real.ofDigits_eq_div_of_periodic hq Nat.one_pos (a := fun _ : ℕ ↦ k) fun _ ↦ rfl
  rw [hj, hk, div_eq_div_iff hqR.ne' hqR.ne'] at hjk
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hqR.ne' hjk)

private lemma toReal_eq_one_imp_eq_zero_of_ne {q : ℕ} {p : PMF (Fin q)} {j i : Fin q}
    (hj : (p j).toReal = 1) (hij : i ≠ j) : (p i).toReal = 0 := by
  have hsum : ∑ k : Fin q, (p k).toReal = 1 := sum_toReal_pmf p
  have hle : (p i).toReal + (p j).toReal ≤ ∑ k : Fin q, (p k).toReal := by
    calc
      (p i).toReal + (p j).toReal = ∑ k ∈ ({i, j} : Finset (Fin q)), (p k).toReal := by
        rw [Finset.sum_pair hij]
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin q)), (p k).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
  linarith [ENNReal.toReal_nonneg (a := p i)]

private lemma disjointSupports_of_eq_one_of_subunit {q : ℕ} (hq : 1 < q) {p p' : PMF (Fin q)}
    {j : Fin q} (hj1 : (p j).toReal = 1) (hp' : HasSubunitWeights p') :
    DisjointSupports (dieMeasure p) (dieMeasure p') := by
  rw [disjointSupports_iff]
  let x₀ : ℝ := Real.ofDigits (fun _ : ℕ ↦ j)
  refine ⟨{x₀}, ({x₀} : Set ℝ)ᶜ, measurableSet_singleton x₀,
    (measurableSet_singleton x₀).compl, ?_, ?_, disjoint_compl_right⟩
  · exact measure_mono_null (fun _ hx ↦ hx.2) (dieMeasure_compl_singleton_eq_zero_of_eq_one hj1)
  · exact measure_mono_null (fun _ hx ↦ by simpa using hx.2)
      (dieMeasure_singleton_eq_zero hq hp' x₀)

/-- Two `q`-sided dice with distinct face probabilities induce distributions with disjoint
supports on `[0, 1]`. -/
theorem maintheorem3_disjointSupports {q : ℕ} (hq : 1 < q) (p p' : PMF (Fin q))
    (ht : ∃ t : Fin q, (p t).toReal ≠ (p' t).toReal) :
    DisjointSupports (dieMeasure p) (dieMeasure p') := by
  have : NeZero q := ⟨by omega⟩
  by_cases hp : HasSubunitWeights p
  · by_cases hp' : HasSubunitWeights p'
    · rw [disjointSupports_iff]
      set S : Set ℝ :=
        ⋂ j : Fin q, Set.Ioc (0 : ℝ) 1 ∩
          {x : ℝ |
            Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
              atTop (𝓝 (p j).toReal)}
      set S' : Set ℝ :=
        ⋂ j : Fin q, Set.Ioc (0 : ℝ) 1 ∩
          {x : ℝ |
            Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
              atTop (𝓝 (p' j).toReal)}
      refine ⟨S, S', measurableSet_digitFreqSupport q p, measurableSet_digitFreqSupport q p',
        dieMeasure_compl_digitFreqSupport_eq_zero hq hp,
        dieMeasure_compl_digitFreqSupport_eq_zero hq hp', ?_⟩
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨t, hne⟩ := ht
      exact hne (tendsto_nhds_unique (Set.mem_iInter.mp hx t).2 (Set.mem_iInter.mp hx' t).2)
    · rw [hasSubunitWeights_iff, not_forall] at hp'
      obtain ⟨k, hk⟩ := hp'
      have hk1 : (p' k).toReal = 1 := le_antisymm (toReal_pmf_le_one p' k) (not_lt.mp hk)
      exact disjointSupports_symm (disjointSupports_of_eq_one_of_subunit hq hk1 hp)
  · rw [hasSubunitWeights_iff, not_forall] at hp
    obtain ⟨j, hj⟩ := hp
    have hj1 : (p j).toReal = 1 := le_antisymm (toReal_pmf_le_one p j) (not_lt.mp hj)
    by_cases hp' : HasSubunitWeights p'
    · exact disjointSupports_of_eq_one_of_subunit hq hj1 hp'
    · rw [disjointSupports_iff]
      rw [hasSubunitWeights_iff, not_forall] at hp'
      obtain ⟨k, hk⟩ := hp'
      have hk1 : (p' k).toReal = 1 := le_antisymm (toReal_pmf_le_one p' k) (not_lt.mp hk)
      have hjk : j ≠ k := by
        rintro rfl
        obtain ⟨t, hne⟩ := ht
        by_cases htj : t = j
        · subst htj; exact hne (hj1.trans hk1.symm)
        · exact hne ((toReal_eq_one_imp_eq_zero_of_ne hj1 htj).trans
            (toReal_eq_one_imp_eq_zero_of_ne hk1 htj).symm)
      let x₀ : ℝ := Real.ofDigits (fun _ : ℕ ↦ j)
      let x₁ : ℝ := Real.ofDigits (fun _ : ℕ ↦ k)
      have hxne : x₀ ≠ x₁ := fun h ↦ hjk (ofDigits_const_injective hq h)
      refine ⟨{x₀}, {x₁}, measurableSet_singleton x₀, measurableSet_singleton x₁, ?_, ?_,
        Set.disjoint_singleton.mpr hxne⟩
      · exact measure_mono_null (fun _ hx ↦ hx.2)
          (dieMeasure_compl_singleton_eq_zero_of_eq_one hj1)
      · exact measure_mono_null (fun _ hx ↦ hx.2)
          (dieMeasure_compl_singleton_eq_zero_of_eq_one hk1)

/-- Two `q`-sided dice with distinct face probabilities induce mutually singular probability
measures on `ℝ`. -/
theorem maintheorem3 {q : ℕ} (hq : 1 < q) (p p' : PMF (Fin q))
    (ht : ∃ t : Fin q, (p t).toReal ≠ (p' t).toReal) :
    dieMeasure p ⟂ₘ dieMeasure p' := by
  have hds := (disjointSupports_iff_mutuallySingular_restrict _ _).mp
    (maintheorem3_disjointSupports hq p p' ht)
  have h1 : (dieMeasure p).restrict (Set.Icc 0 1) = dieMeasure p :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact dieMeasure_compl_Icc_zero_one p)
  have h2 : (dieMeasure p').restrict (Set.Icc 0 1) = dieMeasure p' :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact dieMeasure_compl_Icc_zero_one p')
  rwa [h1, h2] at hds

/-- Mutual singularity of the induced radix distributions for arbitrary i.i.d. sequences on
general probability spaces `(Ω₁, P₁)` and `(Ω₂, P₂)` with distinct marginals. -/
theorem maintheorem3_of_iid {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {q : ℕ} (hq : 1 < q) (p p' : PMF (Fin q))
    {x : ℕ → Ω₁ → Fin q} {y : ℕ → Ω₂ → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P₁)
    (hx_law : ∀ i, P₁.map (x i) = p.toMeasure)
    (hy_meas : ∀ i, Measurable (y i)) (hy_indep : iIndepFun y P₂)
    (hy_law : ∀ i, P₂.map (y i) = p'.toMeasure)
    (ht : ∃ t : Fin q, (p t).toReal ≠ (p' t).toReal) :
    P₁.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω)) ⟂ₘ
      P₂.map (fun ω ↦ Real.ofDigits (fun i ↦ y i ω)) := by
  rw [map_ofDigits_eq_dieMeasure p hx_meas hx_indep hx_law,
    map_ofDigits_eq_dieMeasure p' hy_meas hy_indep hy_law]
  exact maintheorem3 hq p p' ht

end TwoDice

/-! ### Non-i.i.d. Coin Flips, Dyadic Step, and Continuity Erratum -/

section NonIidCoinsSingularity

private lemma measure_toStieltjesFunction_noniidCoinCdf (p : ℕ → ℝ) :
    (isCdf_noniidCoinCdf p).toStieltjesFunction.measure = noniidCoinMeasure p := by
  simpa [noniidCoinCdf_def, ProbabilityTheory.IsCdf.toStieltjesFunction_def] using
    ProbabilityTheory.measure_cdf (noniidCoinMeasure p)

private lemma noniidCoinMeasure_singleton_eq_sub (p : ℕ → ℝ) (a : ℝ) :
    noniidCoinMeasure p {a} =
      ENNReal.ofReal (noniidCoinCdf p a - Function.leftLim (noniidCoinCdf p) a) := by
  have h := (ProbabilityTheory.cdf (noniidCoinMeasure p)).measure_singleton a
  rw [ProbabilityTheory.measure_cdf] at h
  simpa [noniidCoinCdf_def] using h

private lemma noniidCoinCdf_of_lt_zero (p : ℕ → ℝ) {x : ℝ} (hx : x < 0) :
    noniidCoinCdf p x = 0 := by
  rw [noniidCoinCdf_def, ProbabilityTheory.cdf_eq_real, noniidCoinMeasure_def, measureReal_def,
    Measure.map_apply measurable_ofDigits measurableSet_Iic]
  have hemp : (Real.ofDigits (b := 2)) ⁻¹' Set.Iic x = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (Real.ofDigits_nonneg ω)
  rw [hemp, measure_empty, ENNReal.toReal_zero]

private lemma noniidCoinCdf_of_one_le (p : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    noniidCoinCdf p x = 1 := by
  rw [noniidCoinCdf_def, ProbabilityTheory.cdf_eq_real, noniidCoinMeasure_def, measureReal_def,
    Measure.map_apply measurable_ofDigits measurableSet_Iic]
  have huniv : (Real.ofDigits (b := 2)) ⁻¹' Set.Iic x = Set.univ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
    exact (Real.ofDigits_le_one ω).trans hx
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- Dyadic increment identity for an atomless non-i.i.d. coin distribution:
`F((k + 1) / 2^n) - F(k / 2^n)` equals the product of the first `n` coin probabilities along
the binary expansion of `k`. -/
theorem noniidCoin_dyadic_step (p : ℕ → ℝ)
    (hatom : ∀ x : ℝ, noniidCoinMeasure p {x} = 0) {n : ℕ} (k : Fin (2 ^ n)) :
    noniidCoinCdf p (((k : ℝ) + 1) / (2 : ℝ) ^ n) - noniidCoinCdf p ((k : ℝ) / (2 : ℝ) ^ n) =
      ∏ i : Fin n, (coinPMF (p i.1) ((Fin.radixBlockEquiv 2 n).symm k i)).toReal := by
  set w : Fin n → Fin 2 := (Fin.radixBlockEquiv 2 n).symm k
  set a : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  set b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ n
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hab : a ≤ b := (div_le_div_iff_of_pos_right h2n_pos).mpr (by linarith)
  have hw_val : Fin.radixBlockToNat w = (k : ℕ) := by
    rw [← Fin.val_radixBlockEquiv_apply 2 n w]
    exact congrArg Fin.val ((Fin.radixBlockEquiv 2 n).apply_symm_apply k)
  have hle1 :
      noniidCoinMeasure p (Set.Ioo a b) ≤ noniidCoinSpaceMeasure p (prefixCylinder w) := by
    rw [noniidCoinMeasure_def, Measure.map_apply measurable_ofDigits measurableSet_Ioo]
    exact measure_mono fun ω hω ↦ mem_prefixCylinder_of_ofDigits_mem_Ioo (q := 2) (by decide) k hω
  have hle2 :
      noniidCoinSpaceMeasure p (prefixCylinder w) ≤ noniidCoinMeasure p (Set.Icc a b) := by
    rw [noniidCoinMeasure_def, Measure.map_apply measurable_ofDigits measurableSet_Icc]
    refine measure_mono fun ω hω ↦ ?_
    simpa [hw_val, a, b] using ofDigits_mem_Icc_of_mem_prefixCylinder (q := 2) (by decide) w hω
  have hIcc_le_Ioo : noniidCoinMeasure p (Set.Icc a b) ≤ noniidCoinMeasure p (Set.Ioo a b) := by
    have hcover : Set.Icc a b ⊆ Set.Ioo a b ∪ ({a} ∪ {b}) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨h1, h2⟩
    calc
      noniidCoinMeasure p (Set.Icc a b) ≤ noniidCoinMeasure p (Set.Ioo a b ∪ ({a} ∪ {b})) :=
        measure_mono hcover
      _ ≤ noniidCoinMeasure p (Set.Ioo a b) + noniidCoinMeasure p ({a} ∪ {b}) :=
        measure_union_le _ _
      _ ≤ noniidCoinMeasure p (Set.Ioo a b) +
            (noniidCoinMeasure p {a} + noniidCoinMeasure p {b}) :=
        add_le_add le_rfl (measure_union_le _ _)
      _ = noniidCoinMeasure p (Set.Ioo a b) := by simp [hatom a, hatom b]
  have hIoc_eq :
      noniidCoinMeasure p (Set.Ioc a b) = noniidCoinSpaceMeasure p (prefixCylinder w) :=
    le_antisymm
      ((measure_mono Set.Ioc_subset_Icc_self).trans (hIcc_le_Ioo.trans hle1))
      (hle2.trans (hIcc_le_Ioo.trans (measure_mono Set.Ioo_subset_Ioc_self)))
  have hdiff_nonneg : 0 ≤ noniidCoinCdf p b - noniidCoinCdf p a :=
    sub_nonneg.mpr ((isCdf_noniidCoinCdf p).monotone hab)
  have hreal := congrArg ENNReal.toReal hIoc_eq
  rw [noniidCoinMeasure_Ioc, ENNReal.toReal_ofReal hdiff_nonneg,
    noniidCoinSpaceMeasure_prefixCylinder, ENNReal.toReal_prod] at hreal
  exact hreal

private lemma exists_countable_full_measure_of_summable {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Summable (fun i ↦ 1 - max (p i) (1 - p i))) :
    ∃ S : Set ℝ, S.Countable ∧ noniidCoinMeasure p Sᶜ = 0 := by
  let b : ℕ → Fin 2 := fun i ↦ if (1 / 2 : ℝ) ≤ p i then 0 else 1
  let c : ℕ → Fin 2 := fun i ↦ if (1 / 2 : ℝ) ≤ p i then 1 else 0
  let E : ℕ → Set (ℕ → Fin 2) := fun i ↦ {ω | ω i ≠ b i}
  have hE_meas : ∀ i, noniidCoinSpaceMeasure p (E i) =
      ENNReal.ofReal (1 - max (p i) (1 - p i)) := fun i ↦ by
    have hset : E i = Set.pi ({i} : Finset ℕ) (fun _ ↦ ({c i} : Set (Fin 2))) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_singleton,
        forall_eq, Set.mem_singleton_iff]
      dsimp only [b, c]
      rcases fin2_eq_zero_or_one (ω i) with h | h <;> rw [h] <;> split_ifs <;> simp
    rw [hset, noniidCoinSpaceMeasure_def,
      Measure.infinitePi_pi (μ := fun k ↦ (coinPMF (p k)).toMeasure) (s := ({i} : Finset ℕ))
        (mt := fun _ _ ↦ measurableSet_singleton _)]
    simp only [Finset.prod_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [← ENNReal.ofReal_toReal ((coinPMF (p i)).apply_ne_top (c i))]
    congr 1
    dsimp only [c]
    split_ifs with h
    · rw [toReal_coinPMF_one (hp i).1 (hp i).2, max_eq_left (by linarith)]
    · rw [toReal_coinPMF_zero (hp i).1 (hp i).2, max_eq_right (by linarith)]
      ring
  have hnn : ∀ i, 0 ≤ 1 - max (p i) (1 - p i) := fun i ↦
    sub_nonneg.mpr (max_le (hp i).2 (by linarith [(hp i).1]))
  have htsum_ne : ∑' i, noniidCoinSpaceMeasure p (E i) ≠ ⊤ := by
    simp_rw [hE_meas]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact ENNReal.ofReal_ne_top
  set T : Set (ℕ → Fin 2) := {ω | ∃ N : ℕ, ∀ i ≥ N, ω i = b i}
  have hTc : Tᶜ = limsup E atTop := by
    ext ω
    rw [Set.mem_compl_iff, Filter.mem_limsup_iff_frequently_mem]
    simp only [T, E, Set.mem_ofPred_eq, Filter.frequently_atTop]
    push Not
    rfl
  have hT_zero : noniidCoinSpaceMeasure p Tᶜ = 0 := hTc ▸ measure_limsup_atTop_eq_zero htsum_ne
  refine ⟨Real.ofDigits '' T, (countable_eventually_eq b).image _, ?_⟩
  have hSc_meas : MeasurableSet (Real.ofDigits '' T)ᶜ :=
    ((countable_eventually_eq b).image _).measurableSet.compl
  rw [noniidCoinMeasure_def, Measure.map_apply measurable_ofDigits hSc_meas]
  exact measure_mono_null (s := Real.ofDigits ⁻¹' (Real.ofDigits '' T)ᶜ) (t := Tᶜ)
    (fun ω hω hmemT ↦ hω ⟨ω, hmemT, rfl⟩) hT_zero

private lemma noniidCoinMeasure_singleton_eq_zero_of_not_summable {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hnsum : ¬ Summable (fun i ↦ 1 - max (p i) (1 - p i))) (x : ℝ) :
    noniidCoinMeasure p {x} = 0 := by
  let M : ℕ → ℝ := fun i ↦ max (p i) (1 - p i)
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ le_trans (hp i).1 (le_max_left _ _)
  have hsub_nn : ∀ i, 0 ≤ 1 - M i := fun i ↦
    sub_nonneg.mpr (max_le (hp i).2 (by linarith [(hp i).1]))
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(∑ i ∈ Finset.range n, (1 - M i))))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg hsub_nn).mp hnsum))
  have hprod_zero : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range n, M i) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ Finset.prod_nonneg fun i _ ↦ hM_nn i) (fun n ↦ ?_) hexp_zero
    calc
      ∏ i ∈ Finset.range n, M i ≤ ∏ i ∈ Finset.range n, Real.exp (-(1 - M i)) :=
        Finset.prod_le_prod₀ (fun i _ ↦ hM_nn i) fun i _ ↦ by
          linarith [Real.add_one_le_exp (-(1 - M i))]
      _ = Real.exp (∑ i ∈ Finset.range n, -(1 - M i)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(∑ i ∈ Finset.range n, (1 - M i))) := by rw [Finset.sum_neg_distrib]
  have hspace_zero : ∀ a : ℕ → Fin 2, noniidCoinSpaceMeasure p {a} = 0 := fun a ↦ by
    have hle : ∀ n : ℕ, noniidCoinSpaceMeasure p {a} ≤
        ENNReal.ofReal (∏ i ∈ Finset.range n, M i) := fun n ↦ by
      have hsub : ({a} : Set (ℕ → Fin 2)) ⊆ prefixCylinder (fun i : Fin n ↦ a i.1) := by
        intro ω hω
        rw [Set.mem_singleton_iff.mp hω, mem_prefixCylinder_iff]
        intro _; rfl
      calc
        noniidCoinSpaceMeasure p {a} ≤
            noniidCoinSpaceMeasure p (prefixCylinder (fun i : Fin n ↦ a i.1)) :=
          measure_mono hsub
        _ = ∏ i : Fin n, coinPMF (p i.1) (a i.1) := noniidCoinSpaceMeasure_prefixCylinder p _
        _ ≤ ∏ i : Fin n, ENNReal.ofReal (M i.1) := by
          refine Finset.prod_le_prod fun i _ ↦ ?_
          rw [← ENNReal.ofReal_toReal ((coinPMF (p i.1)).apply_ne_top (a i.1))]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases fin2_eq_zero_or_one (a i.1) with h | h <;> rw [h]
          · rw [toReal_coinPMF_zero (hp i.1).1 (hp i.1).2]; exact le_max_left _ _
          · rw [toReal_coinPMF_one (hp i.1).1 (hp i.1).2]; exact le_max_right _ _
        _ = ∏ i ∈ Finset.range n, ENNReal.ofReal (M i) :=
          Fin.prod_univ_eq_prod_range (fun i ↦ ENNReal.ofReal (M i)) n
        _ = ENNReal.ofReal (∏ i ∈ Finset.range n, M i) :=
          (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hM_nn i).symm
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∏ i ∈ Finset.range n, M i))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hprod_zero
    exact le_antisymm (ge_of_tendsto' htend hle) bot_le
  rw [noniidCoinMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_singleton x)]
  exact measure_eq_zero_of_countable_of_singleton hspace_zero
    (countable_preimage_ofDigits_singleton (q := 2) (by decide) x)

/-- Exact continuity criterion for `noniidCoinCdf p`: the CDF is continuous on `ℝ` if and only if
`∑ i, (1 - max (p i) (1 - p i))` diverges. -/
theorem continuous_noniidCoinCdf_iff {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (noniidCoinCdf p) ↔ ¬ Summable (fun i ↦ 1 - max (p i) (1 - p i)) := by
  have hatom_iff : Continuous (noniidCoinCdf p) ↔ ∀ x : ℝ, noniidCoinMeasure p {x} = 0 := by
    have hmono : Monotone (noniidCoinCdf p) := (isCdf_noniidCoinCdf p).monotone
    have hrc : ∀ x, ContinuousWithinAt (noniidCoinCdf p) (Set.Ici x) x :=
      (isCdf_noniidCoinCdf p).continuousWithinAt_Ici
    constructor
    · intro hcont x
      rw [noniidCoinMeasure_singleton_eq_sub,
        (hcont.continuousAt.continuousWithinAt (s := Set.Iic x)).leftLim_eq, sub_self,
        ENNReal.ofReal_zero]
    · intro hzero
      rw [continuous_iff_continuousAt]
      intro x
      have hx := hzero x
      rw [noniidCoinMeasure_singleton_eq_sub, ENNReal.ofReal_eq_zero] at hx
      have hleft_eq : Function.leftLim (noniidCoinCdf p) x = noniidCoinCdf p x :=
        le_antisymm (hmono.leftLim_le le_rfl) (by linarith)
      rw [hmono.continuousAt_iff_leftLim_eq_rightLim, hleft_eq, (hrc x).rightLim_eq]
  rw [hatom_iff]
  constructor
  · intro hzero hsum
    obtain ⟨S, hS_count, hS_compl⟩ := exists_countable_full_measure_of_summable hp hsum
    have hS_zero : noniidCoinMeasure p S = 0 :=
      measure_eq_zero_of_countable_of_singleton hzero hS_count
    have hS_one : noniidCoinMeasure p S = 1 := by
      have h1 := measure_compl hS_count.measurableSet.compl
        (measure_ne_top (noniidCoinMeasure p) _)
      rw [compl_compl, hS_compl, measure_univ, tsub_zero] at h1
      exact h1
    exact zero_ne_one (hS_zero.symm.trans hS_one)
  · exact noniidCoinMeasure_singleton_eq_zero_of_not_summable hp

private lemma tendsto_straddling_diff_quot {f : ℝ → ℝ} {L x : ℝ} (hf : HasDerivAt f L x)
    {a b : ℕ → ℝ} (ha_lt : ∀ m, a m < x) (hb_gt : ∀ m, x < b m)
    (ha_lim : Tendsto a atTop (𝓝 x)) (hb_lim : Tendsto b atTop (𝓝 x)) :
    Tendsto (fun m ↦ (f (b m) - f (a m)) / (b m - a m)) atTop (𝓝 L) := by
  have hslope : Tendsto (slope f x) (𝓝[≠] x) (𝓝 L) := hasDerivAt_iff_tendsto_slope.mp hf
  have ha_ne : Tendsto a atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_lim
      (Filter.Eventually.of_forall fun m ↦ (ha_lt m).ne)
  have hb_ne : Tendsto b atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within b hb_lim
      (Filter.Eventually.of_forall fun m ↦ (hb_gt m).ne')
  have hqb : Tendsto (fun m ↦ (f (b m) - f x) / (b m - x)) atTop (𝓝 L) := by
    simpa [Function.comp_def, slope_def_field] using hslope.comp hb_ne
  have hqa : Tendsto (fun m ↦ (f x - f (a m)) / (x - a m)) atTop (𝓝 L) := by
    have h : Tendsto (fun m ↦ slope f x (a m)) atTop (𝓝 L) := hslope.comp ha_ne
    refine h.congr fun m ↦ ?_
    rw [slope_def_field]
    have hne : a m - x ≠ 0 := (sub_neg.mpr (ha_lt m)).ne
    have hne' : x - a m ≠ 0 := (sub_pos.mpr (ha_lt m)).ne'
    field_simp [hne, hne']
    ring
  have hzero :
      Tendsto (fun m ↦ |(f (b m) - f x) / (b m - x) - L| + |(f x - f (a m)) / (x - a m) - L|)
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ |(f (b m) - f x) / (b m - x) - L|) atTop (𝓝 0) := by
      simpa using (hqb.sub_const L).abs
    have h2 : Tendsto (fun m ↦ |(f x - f (a m)) / (x - a m) - L|) atTop (𝓝 0) := by
      simpa using (hqa.sub_const L).abs
    simpa using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hzero
  have hbx : 0 < b m - x := sub_pos.mpr (hb_gt m)
  have hxa : 0 < x - a m := sub_pos.mpr (ha_lt m)
  have hba : 0 < b m - a m := sub_pos.mpr ((ha_lt m).trans (hb_gt m))
  set t : ℝ := (b m - x) / (b m - a m)
  have ht0 : 0 ≤ t := div_nonneg hbx.le hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith)
  have h1t : 1 - t = (x - a m) / (b m - a m) := by dsimp [t]; field_simp [hba.ne']; ring
  have hcomb :
      (f (b m) - f (a m)) / (b m - a m) - L =
        t * ((f (b m) - f x) / (b m - x) - L) +
          (1 - t) * ((f x - f (a m)) / (x - a m) - L) := by
    rw [h1t]; dsimp [t]; field_simp [hba.ne', hbx.ne', hxa.ne']; ring
  rw [Real.norm_eq_abs, hcomb]
  calc
    |t * ((f (b m) - f x) / (b m - x) - L) + (1 - t) * ((f x - f (a m)) / (x - a m) - L)|
        ≤ |t * ((f (b m) - f x) / (b m - x) - L)| +
            |(1 - t) * ((f x - f (a m)) / (x - a m) - L)| := abs_add_le _ _
    _ = t * |(f (b m) - f x) / (b m - x) - L| +
          (1 - t) * |(f x - f (a m)) / (x - a m) - L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ 1 * |(f (b m) - f x) / (b m - x) - L| + 1 * |(f x - f (a m)) / (x - a m) - L| :=
      add_le_add (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ = |(f (b m) - f x) / (b m - x) - L| + |(f x - f (a m)) / (x - a m) - L| := by ring

private lemma deriv_eq_zero_at_non_dyadic {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ)))
    (hatom : ∀ x : ℝ, noniidCoinMeasure p {x} = 0)
    {x L : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnd : ¬ ∃ m N : ℕ, x = (m : ℝ) / (2 : ℝ) ^ N)
    (hL : HasDerivAt (noniidCoinCdf p) L x) : L = 0 := by
  by_contra hL0
  let u : ℕ → Fin 2 := Real.digits x 2
  let k : ∀ m : ℕ, Fin (2 ^ m) := fun m ↦ Fin.radixBlockEquiv 2 m (fun i : Fin m ↦ u i.1)
  let a : ℕ → ℝ := fun m ↦ (k m : ℝ) / (2 : ℝ) ^ m
  let b : ℕ → ℝ := fun m ↦ ((k m : ℝ) + 1) / (2 : ℝ) ^ m
  have hmem_Ico : ∀ m, x ∈ Set.Ico (a m) (b m) := fun m ↦ by
    have hmem : x ∈ Real.radixCylinder 2 (fun i : Fin m ↦ u i.1) :=
      Real.mem_radixCylinder_iff.mpr ⟨⟨hx.1.le, hx.2⟩, fun _ ↦ rfl⟩
    rw [Real.radixCylinder_eq_Ico] at hmem
    simpa [a, b, k, Fin.val_radixBlockEquiv_apply] using hmem
  have ha_lt : ∀ m, a m < x := fun m ↦
    lt_of_le_of_ne (hmem_Ico m).1 fun heq ↦ hnd ⟨(k m : ℕ), m, heq.symm⟩
  have hb_gt : ∀ m, x < b m := fun m ↦ (hmem_Ico m).2
  have hba : ∀ m, b m - a m = 1 / (2 : ℝ) ^ m := fun m ↦ by dsimp [a, b]; rw [← sub_div]; ring
  have hhalf_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have ha_lim : Tendsto a atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hhalf_lim
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (ha_lt m))]
    linarith [hb_gt m, hba m]
  have hb_lim : Tendsto b atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hhalf_lim
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hb_gt m))]
    linarith [ha_lt m, hba m]
  let P : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, (coinPMF (p i) (u i)).toReal
  have hstep : ∀ m, (noniidCoinCdf p (b m) - noniidCoinCdf p (a m)) / (b m - a m) =
      (2 : ℝ) ^ m * P m := fun m ↦ by
    rw [hba m, one_div, div_inv_eq_mul, mul_comm]
    congr 1
    dsimp [a, b]
    rw [noniidCoin_dyadic_step p hatom (k m),
      show (Fin.radixBlockEquiv 2 m).symm (k m) = fun i : Fin m ↦ u i.1 from
        (Fin.radixBlockEquiv 2 m).symm_apply_apply _]
    exact Fin.prod_univ_eq_prod_range (fun i ↦ (coinPMF (p i) (u i)).toReal) m
  have h2P : Tendsto (fun m ↦ (2 : ℝ) ^ m * P m) atTop (𝓝 L) := by
    simpa only [hstep] using tendsto_straddling_diff_quot hL ha_lt hb_gt ha_lim hb_lim
  have hratio : Tendsto (fun m ↦ ((2 : ℝ) ^ (m + 1) * P (m + 1)) / ((2 : ℝ) ^ m * P m))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun m ↦ ((2 : ℝ) ^ (m + 1) * P (m + 1)) / ((2 : ℝ) ^ m * P m))
        atTop (𝓝 (L / L)) :=
      (h2P.comp (tendsto_add_atTop_nat 1)).div h2P hL0
    rwa [div_self hL0] at h1
  have h2coin : Tendsto (fun m ↦ (2 : ℝ) * (coinPMF (p m) (u m)).toReal) atTop (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [h2P.eventually_ne hL0] with m hm
    have hPm : P m ≠ 0 := right_ne_zero_of_mul hm
    have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hPsucc : P (m + 1) = P m * (coinPMF (p m) (u m)).toReal :=
      Finset.prod_range_succ (fun i ↦ (coinPMF (p i) (u i)).toReal) m
    rw [pow_succ, hPsucc]
    field_simp [hPm, h2m]
  have hcoin : Tendsto (fun m ↦ (coinPMF (p m) (u m)).toReal) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa using h2coin.div_const (2 : ℝ)
  have hp_lim : Tendsto p atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hcoin ⊢
    refine hcoin.congr fun m ↦ ?_
    simp only [Real.norm_eq_abs]
    rcases fin2_eq_zero_or_one (u m) with h | h <;> rw [h]
    · rw [toReal_coinPMF_zero (hp m).1 (hp m).2]
    · rw [toReal_coinPMF_one (hp m).1 (hp m).2,
        show 1 - p m - (1 / 2 : ℝ) = -(p m - 1 / 2) by ring, abs_neg]
  exact hnot hp_lim

/-- For independent non-identically distributed coin flips with tails probabilities `p i ∈ [0, 1]`
satisfying `p i ↛ 1 / 2`, the cumulative distribution function has derivative `0` almost
everywhere and the induced distribution is singular with respect to Lebesgue measure. -/
theorem thm_noniidcoinlips {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ))) :
    (∀ᵐ x ∂volume, HasDerivAt (noniidCoinCdf p) 0 x) ∧ noniidCoinMeasure p ⟂ₘ volume := by
  have hFst_coe : ((isCdf_noniidCoinCdf p).toStieltjesFunction : ℝ → ℝ) = noniidCoinCdf p :=
    (isCdf_noniidCoinCdf p).coe_toStieltjesFunction
  have hFst_meas : (isCdf_noniidCoinCdf p).toStieltjesFunction.measure = noniidCoinMeasure p :=
    measure_toStieltjesFunction_noniidCoinCdf p
  have hae_deriv :
      ∀ᵐ x ∂volume, HasDerivAt (noniidCoinCdf p)
        ((noniidCoinMeasure p).rnDeriv volume x).toReal x := by
    have h := (isCdf_noniidCoinCdf p).toStieltjesFunction.ae_hasDerivAt
    rwa [hFst_coe, hFst_meas] at h
  by_cases hsum : Summable (fun i ↦ 1 - max (p i) (1 - p i))
  · obtain ⟨S, hS_count, hS_compl⟩ := exists_countable_full_measure_of_summable hp hsum
    have hsing : noniidCoinMeasure p ⟂ₘ volume :=
      Measure.MutuallySingular.mk (s := Sᶜ) (t := S) hS_compl (hS_count.measure_zero volume)
        (by simp)
    refine ⟨?_, hsing⟩
    filter_upwards [hae_deriv, hsing.rnDeriv_ae_eq_zero] with x hx h0
    have hx0 : ((noniidCoinMeasure p).rnDeriv volume x).toReal = 0 := by simp [h0]
    rwa [hx0] at hx
  · have hatom : ∀ x : ℝ, noniidCoinMeasure p {x} = 0 :=
      noniidCoinMeasure_singleton_eq_zero_of_not_summable hp hsum
    let D : Set ℝ := ({0, 1} : Set ℝ) ∪ ⋃ m : ℕ, ⋃ N : ℕ, {(m : ℝ) / (2 : ℝ) ^ N}
    have hD_count : D.Countable :=
      ((Set.countable_singleton (0 : ℝ)).union (Set.countable_singleton (1 : ℝ))).union
        (Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun _ ↦ Set.countable_singleton _)
    have hnotD : ∀ᵐ x ∂volume, x ∉ D := by
      rw [ae_iff]
      have heq : {x : ℝ | ¬ x ∉ D} = D := by ext x; simp
      rw [heq]
      exact hD_count.measure_zero volume
    have hderiv_zero : ∀ᵐ x ∂volume, HasDerivAt (noniidCoinCdf p) 0 x ∧
        (noniidCoinMeasure p).rnDeriv volume x = 0 := by
      filter_upwards [hae_deriv, hnotD, Measure.rnDeriv_ne_top (noniidCoinMeasure p) volume] with
        x hx hxD htop
      have hL0 : ((noniidCoinMeasure p).rnDeriv volume x).toReal = 0 := by
        by_cases hx_lt : x < 0
        · have hev : noniidCoinCdf p =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hx_lt] with y hy
            exact noniidCoinCdf_of_lt_zero p hy
          exact hx.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
        by_cases hx_gt : 1 < x
        · have hev : noniidCoinCdf p =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hx_gt] with y hy
            exact noniidCoinCdf_of_one_le p hy.le
          exact hx.unique ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev)
        push Not at hx_lt hx_gt
        have hx0 : x ≠ 0 := fun h ↦ hxD (Or.inl (Or.inl h))
        have hx1 : x ≠ 1 := fun h ↦ hxD (Or.inl (Or.inr h))
        have hnd : ¬ ∃ m N : ℕ, x = (m : ℝ) / (2 : ℝ) ^ N := by
          rintro ⟨m, N, rfl⟩
          exact hxD (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨N, rfl⟩⟩))
        exact deriv_eq_zero_at_non_dyadic hp hnot hatom
          ⟨lt_of_le_of_ne hx_lt hx0.symm, lt_of_le_of_ne hx_gt hx1⟩ hnd hx
      refine ⟨by rwa [hL0] at hx, ?_⟩
      exact (ENNReal.toReal_eq_zero_iff _).mp hL0 |>.resolve_right htop
    refine ⟨hderiv_zero.mono fun _ h ↦ h.1, ?_⟩
    exact (Measure.rnDeriv_eq_zero (noniidCoinMeasure p) volume).mp
      (hderiv_zero.mono fun _ h ↦ h.2)

/-- Singularity and almost-everywhere vanishing derivative for an arbitrary sequence of
independent coin flips `x : ℕ → Ω → Fin 2` on a probability space `(Ω, P)`. -/
theorem thm_noniidcoinlips_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ))) {x : ℕ → Ω → Fin 2}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = (coinPMF (p i)).toMeasure) :
    (∀ᵐ y ∂volume,
        HasDerivAt (ProbabilityTheory.cdf (P.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω))))
          0 y) ∧
      P.map (fun ω ↦ Real.ofDigits (fun i ↦ x i ω)) ⟂ₘ volume := by
  rw [map_ofDigits_eq_noniidCoinMeasure p hx_meas hx_indep hx_law, ← noniidCoinCdf_def]
  exact thm_noniidcoinlips hp hnot

/-- Explicit counterexample showing that the continuity of `noniidCoinCdf p` fails under
`0 < p i < 1`, `p i ≠ 1 / 2`, and `p i ↛ 1 / 2` alone: taking `p i = 1 - 1 / 2 ^ (i + 2)` yields a
discontinuous CDF because `∑ i, (1 - p i) < ∞` concentrates positive mass on dyadic rationals. -/
theorem exists_noniidCoinCdf_discontinuous :
    ∃ p : ℕ → ℝ,
      (∀ i, 0 < p i ∧ p i < 1 ∧ p i ≠ 1 / 2) ∧
        ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ)) ∧ ¬ Continuous (noniidCoinCdf p) := by
  let p : ℕ → ℝ := fun i ↦ 1 - 1 / (2 : ℝ) ^ (i + 2)
  have hge : ∀ i : ℕ, (3 / 4 : ℝ) ≤ p i := fun i ↦ by
    dsimp [p]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (i + 2) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      rw [pow_add]
      nlinarith
    have hdiv : 1 / (2 : ℝ) ^ (i + 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hlt1 : ∀ i : ℕ, p i < 1 := fun i ↦ by
    dsimp [p]
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (i + 2) := by positivity
    linarith
  have hp_mem : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨by linarith [hge i], (hlt1 i).le⟩
  refine ⟨p, fun i ↦ ⟨by linarith [hge i], hlt1 i, by linarith [hge i]⟩, ?_, ?_⟩
  · intro hlim
    linarith [ge_of_tendsto' hlim hge]
  · rw [continuous_noniidCoinCdf_iff hp_mem, Classical.not_not]
    have hterm : (fun i : ℕ ↦ 1 - max (p i) (1 - p i)) =
        fun i : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i := by
      ext i
      rw [max_eq_left (by linarith [hge i])]
      dsimp [p]
      rw [pow_add, one_div_pow]
      field_simp
      ring
    rw [hterm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)

/-- Non-vacuity witness for independent non-identically distributed coins:
`p i = 1 / 4 + 1 / (8 * (i + 1))` has distinct step weights (`p 0 ≠ p 1`), satisfies
`0 < p i < 1`, `p i ≠ 1 / 2`, and `p i ↛ 1 / 2`, and induces a continuous singular CDF with
almost-everywhere zero derivative on the canonical independent coordinate space. -/
theorem nonvacuous_noniidCoin_witness :
    ∃ (p : ℕ → ℝ) (x : ℕ → (ℕ → Fin 2) → Fin 2),
      p 0 ≠ p 1 ∧
      (∀ i, 0 < p i ∧ p i < 1 ∧ p i ≠ 1 / 2) ∧
      ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ)) ∧
      (∀ i, Measurable (x i)) ∧
      iIndepFun x (noniidCoinSpaceMeasure p) ∧
      (∀ i, (noniidCoinSpaceMeasure p).map (x i) = (coinPMF (p i)).toMeasure) ∧
      Continuous (noniidCoinCdf p) ∧
      (∀ᵐ y ∂volume, HasDerivAt (noniidCoinCdf p) 0 y) ∧
      noniidCoinMeasure p ⟂ₘ volume := by
  let p : ℕ → ℝ := fun i ↦ 1 / 4 + 1 / (8 * ((i : ℝ) + 1))
  let x : ℕ → (ℕ → Fin 2) → Fin 2 := fun i ω ↦ ω i
  have hgt : ∀ i : ℕ, (1 / 4 : ℝ) < p i := fun i ↦ by
    have hpos : (0 : ℝ) < 1 / (8 * ((i : ℝ) + 1)) := by positivity
    dsimp [p]; linarith
  have hle : ∀ i : ℕ, p i ≤ 3 / 8 := fun i ↦ by
    have hdiv : 1 / (8 * ((i : ℝ) + 1)) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    dsimp [p]; linarith
  have hp_mem : ∀ i : ℕ, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by linarith [hgt i], by linarith [hle i]⟩
  have hnot : ¬ Tendsto p atTop (𝓝 (1 / 2 : ℝ)) := fun hlim ↦ by
    linarith [le_of_tendsto' hlim hle]
  have hx_meas : ∀ i : ℕ, Measurable (x i) := fun i ↦ measurable_pi_apply i
  have hx_map : ∀ i : ℕ, (noniidCoinSpaceMeasure p).map (x i) = (coinPMF (p i)).toMeasure :=
    fun i ↦ by
      rw [noniidCoinSpaceMeasure_def]
      exact Measure.infinitePi_map_eval (μ := fun k : ℕ ↦ (coinPMF (p k)).toMeasure) i
  have hx_indep : iIndepFun x (noniidCoinSpaceMeasure p) := by
    have hlaw : ∀ i, HasLaw (x i) (coinPMF (p i)).toMeasure (noniidCoinSpaceMeasure p) :=
      fun i ↦ ⟨(hx_meas i).aemeasurable, hx_map i⟩
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw aemeasurable_id).mpr
      ⟨aemeasurable_id, by
        change Measure.map id (noniidCoinSpaceMeasure p) = _
        rw [Measure.map_id, noniidCoinSpaceMeasure_def]⟩
  have hcont : Continuous (noniidCoinCdf p) := by
    rw [continuous_noniidCoinCdf_iff hp_mem]
    intro hsum
    have hge : ∀ i : ℕ, (1 / 4 : ℝ) ≤ 1 - max (p i) (1 - p i) := fun i ↦ by
      rw [max_eq_right (by linarith [hle i])]; linarith [hgt i]
    linarith [ge_of_tendsto' hsum.tendsto_atTop_zero hge]
  have hsing := thm_noniidcoinlips hp_mem hnot
  refine ⟨p, x, ?_, fun i ↦ ⟨by linarith [hgt i], by linarith [hle i], by linarith [hle i]⟩,
    hnot, hx_meas, hx_indep, hx_map, hcont, hsing.1, hsing.2⟩
  dsimp [p]; norm_num

end NonIidCoinsSingularity

end Papers.arxiv_2309_07366
