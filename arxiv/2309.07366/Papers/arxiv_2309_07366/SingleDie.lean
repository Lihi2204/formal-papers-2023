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
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import PaperLib.NumberTheory.Equidistribution.NormalNumber
import PaperLib.NumberTheory.NormalNumber.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Topology.Instances.CantorSet
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Single-Die Induced Distributions, Singularity, and Recursion

This module formalizes the single-die distribution theory of `arXiv:2309.07366v1` (*Induced
Distributions from Generalized Unfair Dice* by Douglas T. Pfeffer, J. Darby Smith, and William
Severa), proved under standard Lean axioms.

## Main declarations

* `tendsto_prod_toReal_zero`, `tendsto_prod_ennreal_zero`, `dieSpaceMeasure_singleton_eq_zero`,
  `dieMeasure_singleton_eq_zero`, `dieCdf_zero`, `dieCdf_one`: atomlessness of the induced law
  under `HasSubunitWeights p`.
* `dieCdf_rank_interval_sub`, `dieCdf_rank_interval_sub_word`: rank-`n` base-`q` interval
  increment formula.
* `continuous_dieCdf`, `strictMonoOn_dieCdf_Icc_iff`, `ae_differentiableAt_dieCdf_Icc`,
  `maintheorem1`, `maintheorem1_of_iid`, `exists_discontinuous_dieCdf_of_weight_one`:
  continuity, strict monotonicity criterion, almost-everywhere differentiability, and sharpness
  counterexample for `HasSubunitWeights`.
* `lemma_blln`, `exists_not_lemma_blln_of_weight_one`, `lemma_bnnt`, `lemma_bnnt_Ioc`,
  `lemma_bnnt_digits`: Borel's law of large numbers (with weight-`1` sharpness counterexample)
  and Borel's normal number theorem.
* `prop_disjointsupports`, `prop_disjointsupports_measureReal`, `prop_disjointsupports_hasDerivAt`,
  `prop_disjointsupports_stieltjes`, `disjointSupports_dieMeasure_iff_ae_hasDerivAt_zero`:
  characterization of disjoint supports via almost-everywhere vanishing derivative.
* `dieCdf_recursion`, `dieCdf_coin_recursion`, `maintheorem2_uniform`,
  `dieCdf_uniform_piecewise`, `maintheorem2_singular`, `maintheorem2`, `maintheorem2_of_iid`,
  `folklore2_characterization`, `conjecture_billingsley_dice`,
  `conjecture_billingsley_dice_of_iid`: uniform/singular dichotomy, recursion formula, absolute
  continuity characterization, and Billingsley's four-part die characterization.
* `cantorPMF`, `dieCdf_cantorPMF_recursion`, `dieCdf_cantorPMF_eq_cantorFunction`,
  `dieMeasure_cantorPMF_eq_cantorStieltjes`: Cantor distribution specialization.

## Source correspondence

* `_c_bernoulli.tex`
* `_d_main_dice.tex`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_07366

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Atomlessness and Rank-`n` Interval Formula -/

section AtomlessnessAndIntervals

/-- Under `HasSubunitWeights p`, finite prefix products `∏ i : Fin n, (p (u i)).toReal` tend to
`0` as `n → ∞`. -/
theorem tendsto_prod_toReal_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (u : ℕ → Fin q) :
    Tendsto (fun n : ℕ ↦ ∏ i : Fin n, (p (u i)).toReal) atTop (𝓝 0) := by
  have : NeZero q := ⟨by omega⟩
  have hle : ∀ n : ℕ, ∏ i : Fin n, (p (u i)).toReal ≤ (pMax p) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.prod_univ_castSucc, pow_succ]
      exact mul_le_mul ih (le_pMax p (u n)) ENNReal.toReal_nonneg
        (pow_nonneg (pMax_nonneg p) n)
  exact squeeze_zero (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hle
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pMax_nonneg p) ((pMax_lt_one_iff p).mpr hp))

/-- Under `HasSubunitWeights p`, finite prefix products `∏ i : Fin n, p (u i)` in `ℝ≥0∞` tend to
`0` as `n → ∞`. -/
theorem tendsto_prod_ennreal_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (u : ℕ → Fin q) :
    Tendsto (fun n : ℕ ↦ ∏ i : Fin n, p (u i)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ ∏ i : Fin n, p (u i)) =
      fun n : ℕ ↦ ENNReal.ofReal (∏ i : Fin n, (p (u i)).toReal) := by
    funext n
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (p.apply_ne_top (u i))).symm
  rw [heq, ← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_prod_toReal_zero hq p hp u)

/-- Under `HasSubunitWeights p`, every singleton sequence in `ℕ → Fin q` has
`dieSpaceMeasure p`-measure `0`. -/
theorem dieSpaceMeasure_singleton_eq_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (u : ℕ → Fin q) :
    dieSpaceMeasure p {u} = 0 := by
  have hle : ∀ n : ℕ, dieSpaceMeasure p {u} ≤ ∏ i : Fin n, p (u i) := fun n ↦ by
    have hsub : ({u} : Set (ℕ → Fin q)) ⊆ prefixCylinder (fun i : Fin n ↦ u i) := by
      rintro ω rfl
      exact mem_prefixCylinder_iff.mpr fun _ ↦ rfl
    simpa [dieSpaceMeasure_prefixCylinder] using measure_mono (μ := dieSpaceMeasure p) hsub
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_prod_ennreal_zero hq p hp u) hle) bot_le

private lemma countable_preimage_ofDigits_singleton {q : ℕ} (hq : 1 < q) (x : ℝ) :
    ((Real.ofDigits (b := q)) ⁻¹' {x}).Countable := by
  have hq0 : 0 < q := by omega
  rcases Set.eq_empty_or_nonempty ((Real.ofDigits (b := q)) ⁻¹' {x}) with hempty | ⟨u, hux⟩
  · simp [hempty]
  let f1 : ℕ → ℕ → Fin q := fun n i ↦
    if i < n then u i
    else if i = n then ⟨((u n : ℕ) + 1) % q, Nat.mod_lt _ hq0⟩
    else ⟨0, hq0⟩
  let f2 : ℕ → ℕ → Fin q := fun n i ↦
    if i < n then u i
    else if i = n then ⟨(u n : ℕ) - 1, by have := (u n).isLt; omega⟩
    else ⟨q - 1, by omega⟩
  have hsub : (Real.ofDigits (b := q)) ⁻¹' {x} ⊆ {u} ∪ Set.range f1 ∪ Set.range f2 := by
    intro v hv
    have huv : Real.ofDigits u = Real.ofDigits v :=
      (Set.mem_singleton_iff.mp hux).trans (Set.mem_singleton_iff.mp hv).symm
    rcases (Real.ofDigits_eq_ofDigits_iff hq).mp huv with
      rfl | ⟨n, hlt, ⟨hvn, _, hv0⟩ | ⟨hun, hvq, _⟩⟩
    · exact Or.inl (Or.inl rfl)
    · refine Or.inl (Or.inr ⟨n, funext fun i ↦ Fin.ext ?_⟩)
      dsimp only [f1]
      split_ifs with h1 h2
      · exact congrArg Fin.val (hlt i h1)
      · subst h2
        have hltq : (u i : ℕ) + 1 < q := hvn ▸ (v i).isLt
        change ((u i : ℕ) + 1) % q = (v i : ℕ)
        rw [Nat.mod_eq_of_lt hltq, hvn]
      · exact (hv0 i (by omega)).symm
    · refine Or.inr ⟨n, funext fun i ↦ Fin.ext ?_⟩
      dsimp only [f2]
      split_ifs with h1 h2
      · exact congrArg Fin.val (hlt i h1)
      · subst h2; change (u i : ℕ) - 1 = (v i : ℕ); omega
      · have hq1 := hvq i (by omega); change q - 1 = (v i : ℕ); omega
  exact (((Set.countable_singleton u).union (Set.countable_range f1)).union
    (Set.countable_range f2)).mono hsub

/-- Under `HasSubunitWeights p`, the induced real distribution `dieMeasure p` is atomless. -/
theorem dieMeasure_singleton_eq_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (x : ℝ) :
    dieMeasure p {x} = 0 := by
  rw [dieMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_singleton x),
    ← Set.biUnion_of_singleton ((Real.ofDigits (b := q)) ⁻¹' {x}),
    measure_biUnion_null_iff (countable_preimage_ofDigits_singleton hq x)]
  exact fun u _ ↦ dieSpaceMeasure_singleton_eq_zero hq p hp u

/-- Under `HasSubunitWeights p`, `dieCdf p 0 = 0`. -/
theorem dieCdf_zero {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    dieCdf p 0 = 0 := by
  rw [dieCdf_eq_real, measureReal_def]
  have hsub : Set.Iic (0 : ℝ) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {0} := fun x hx ↦
    (eq_or_lt_of_le (Set.mem_Iic.mp hx)).elim (fun h ↦ Or.inr h)
      (fun hlt ↦ Or.inl fun h ↦ hlt.not_ge h.1)
  have h0 : dieMeasure p (Set.Iic 0) = 0 :=
    le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [dieMeasure_compl_Icc_zero_one, dieMeasure_singleton_eq_zero hq p hp 0, add_zero])))
      bot_le
  rw [h0, ENNReal.toReal_zero]

/-- For every die distribution `p`, `dieCdf p 1 = 1`. -/
theorem dieCdf_one {q : ℕ} (p : PMF (Fin q)) : dieCdf p 1 = 1 :=
  dieCdf_of_one_le p le_rfl

/-- Under `HasSubunitWeights p`, the CDF increment over the rank-`n` base-`q` interval
`[k / q ^ n, (k + 1) / q ^ n]` equals `tupleProd p ((Fin.radixBlockEquiv q n).symm k)`. -/
theorem dieCdf_rank_interval_sub {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (n : ℕ) (k : Fin (q ^ n)) :
    dieCdf p (((k : ℝ) + 1) / (q : ℝ) ^ n) - dieCdf p ((k : ℝ) / (q : ℝ) ^ n) =
      tupleProd p ((Fin.radixBlockEquiv q n).symm k) := by
  set a : ℝ := (k : ℝ) / (q : ℝ) ^ n
  set b : ℝ := ((k : ℝ) + 1) / (q : ℝ) ^ n
  set u : Fin n → Fin q := (Fin.radixBlockEquiv q n).symm k
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hu_nat : Fin.radixBlockToNat u = (k : ℕ) := by
    rw [← Fin.val_radixBlockEquiv_apply q n u]
    exact congrArg Fin.val ((Fin.radixBlockEquiv q n).apply_symm_apply k)
  have hIoo_sub : (Real.ofDigits (b := q)) ⁻¹' Set.Ioo a b ⊆ prefixCylinder u :=
    fun _ hω ↦ mem_prefixCylinder_of_ofDigits_mem_Ioo hq k hω
  have hcyl_sub : prefixCylinder u ⊆ (Real.ofDigits (b := q)) ⁻¹' Set.Icc a b := fun _ hω ↦ by
    simpa [a, b, hu_nat] using ofDigits_mem_Icc_of_mem_prefixCylinder (by omega) u hω
  have hIoo_eq_Icc : dieMeasure p (Set.Ioo a b) = dieMeasure p (Set.Icc a b) :=
    measure_congr (Ioo_ae_eq_Icc' (dieMeasure_singleton_eq_zero hq p hp a)
      (dieMeasure_singleton_eq_zero hq p hp b))
  have hIoc_eq_Icc : dieMeasure p (Set.Ioc a b) = dieMeasure p (Set.Icc a b) :=
    measure_congr (Ioc_ae_eq_Icc' (dieMeasure_singleton_eq_zero hq p hp a))
  have hmeas_eq : dieMeasure p (Set.Ioc a b) = dieSpaceMeasure p (prefixCylinder u) := by
    refine le_antisymm ?_ ?_
    · rw [hIoc_eq_Icc, ← hIoo_eq_Icc, dieMeasure_def,
        Measure.map_apply measurable_ofDigits measurableSet_Ioo]
      exact measure_mono hIoo_sub
    · rw [hIoc_eq_Icc, dieMeasure_def, Measure.map_apply measurable_ofDigits measurableSet_Icc]
      exact measure_mono hcyl_sub
  have hreal := congrArg ENNReal.toReal hmeas_eq
  rw [dieMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_dieCdf p hab)),
    ← measureReal_def, dieSpaceMeasure_real_prefixCylinder] at hreal
  exact hreal

/-- Rank-`n` base-`q` CDF increment indexed directly by a length-`n` word `w : Fin n → Fin q`. -/
theorem dieCdf_rank_interval_sub_word {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) {n : ℕ} (w : Fin n → Fin q) :
    dieCdf p (((Fin.radixBlockToNat w : ℝ) + 1) / (q : ℝ) ^ n) -
      dieCdf p ((Fin.radixBlockToNat w : ℝ) / (q : ℝ) ^ n) = tupleProd p w := by
  have : NeZero q := ⟨by omega⟩
  simpa [Fin.val_radixBlockEquiv_apply] using
    dieCdf_rank_interval_sub hq p hp n (Fin.radixBlockEquiv q n w)

end AtomlessnessAndIntervals

/-! ### Continuity, Strict Monotonicity, and Weight-One Counterexample -/

section MainTheorem1

private lemma dieSpaceMeasure_const_singleton_eq_one {q : ℕ} (z : Fin q) :
    dieSpaceMeasure (PMF.pure z) {fun _ : ℕ ↦ z} = 1 := by
  have hset : ({fun _ : ℕ ↦ z} : Set (ℕ → Fin q)) =
      ⋂ n : ℕ, prefixCylinder (fun _ : Fin n ↦ z) := by
    ext ω
    simp only [Set.mem_singleton_iff, Set.mem_iInter, mem_prefixCylinder_iff]
    exact ⟨fun h _ _ ↦ by rw [h], fun h ↦ funext fun n ↦ h (n + 1) ⟨n, Nat.lt_succ_self n⟩⟩
  have hanti : Antitone (fun n : ℕ ↦ prefixCylinder (fun _ : Fin n ↦ z)) :=
    fun _ _ hmn _ hω ↦ mem_prefixCylinder_iff.mpr fun i ↦
      mem_prefixCylinder_iff.mp hω ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩
  have hlim := tendsto_measure_iInter_atTop (μ := dieSpaceMeasure (PMF.pure z))
    (fun _ ↦ (measurableSet_prefixCylinder _).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hlim1 : Tendsto (fun n : ℕ ↦ dieSpaceMeasure (PMF.pure z)
      (prefixCylinder (fun _ : Fin n ↦ z))) atTop (𝓝 1) := by
    simp_rw [dieSpaceMeasure_prefixCylinder, PMF.pure_apply_self, Finset.prod_const_one]
    exact tendsto_const_nhds
  rw [hset]
  exact tendsto_nhds_unique hlim hlim1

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

/-- Under `HasSubunitWeights p`, `dieCdf p` is everywhere continuous on `ℝ`. -/
theorem continuous_dieCdf {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    Continuous (dieCdf p) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hsing : dieMeasure p {x} = 0 := dieMeasure_singleton_eq_zero hq p hp x
  rw [dieMeasure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hleft_eq : Function.leftLim (dieCdf p) x = dieCdf p x :=
    le_antisymm ((monotone_dieCdf p).leftLim_le le_rfl) (by linarith)
  have hleft : Tendsto (dieCdf p) (𝓝[<] x) (𝓝 (dieCdf p x)) := by
    rw [← hleft_eq]
    exact (monotone_dieCdf p).tendsto_leftLim x
  have hright : Tendsto (dieCdf p) (𝓝[≥] x) (𝓝 (dieCdf p x)) :=
    continuousWithinAt_Ici_dieCdf p x
  have hsup : 𝓝[<] x ⊔ 𝓝[≥] x = 𝓝 x := by
    rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
  change Tendsto (dieCdf p) (𝓝 x) (𝓝 (dieCdf p x))
  rw [← hsup]
  exact Filter.Tendsto.sup hleft hright

/-- Under `HasSubunitWeights p`, `dieCdf p` is strictly increasing on `[0, 1]` if and only if
every face has strictly positive probability. -/
theorem strictMonoOn_dieCdf_Icc_iff {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    StrictMonoOn (dieCdf p) (Set.Icc 0 1) ↔ ∀ j : Fin q, 0 < (p j).toReal := by
  have : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  constructor
  · intro hstrict j
    have ha_mem : ((j : ℝ) / (q : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hqR).mpr (by exact_mod_cast j.isLt.le)⟩
    have hb_mem : (((j : ℝ) + 1) / (q : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hqR).mpr (by exact_mod_cast (show (j : ℕ) + 1 ≤ q from j.isLt))⟩
    have hlt : (j : ℝ) / (q : ℝ) < ((j : ℝ) + 1) / (q : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hqR
    have hdiff := dieCdf_rank_interval_sub_word hq p hp (fun _ : Fin 1 ↦ j)
    have hval : Fin.radixBlockToNat (fun _ : Fin 1 ↦ j) = j.1 := by
      simp [Fin.radixBlockToNat_def]
    have hprod : tupleProd p (fun _ : Fin 1 ↦ j) = (p j).toReal := by simp [tupleProd_def]
    rw [hval, hprod, pow_one] at hdiff
    linarith [hstrict ha_mem hb_mem hlt]
  · intro hpos x hx y hy hxy
    have hinv_lt : ((q : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (y - x) / 2 by linarith) hinv_lt
    have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
    have htwo_lt : (2 : ℝ) < (q : ℝ) ^ n * (y - x) := by
      rw [inv_pow] at hn
      have h1 := mul_lt_mul_of_pos_right hn hqn_pos
      rw [inv_mul_cancel₀ hqn_pos.ne'] at h1
      linarith
    set k : ℕ := ⌊(q : ℝ) ^ n * x⌋₊ + 1
    have hx_lt_k : x < (k : ℝ) / (q : ℝ) ^ n := by
      rw [lt_div_iff₀' hqn_pos]
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((q : ℝ) ^ n * x)
    have hk1_lt_y : ((k : ℝ) + 1) / (q : ℝ) ^ n < y := by
      rw [div_lt_iff₀' hqn_pos]
      have hfl_le : (⌊(q : ℝ) ^ n * x⌋₊ : ℝ) ≤ (q : ℝ) ^ n * x :=
        Nat.floor_le (mul_nonneg hqn_pos.le hx.1)
      have hk_cast : (k : ℝ) = (⌊(q : ℝ) ^ n * x⌋₊ : ℝ) + 1 := by simp [k]
      linarith
    have hk_lt_qn : k < q ^ n := by
      have h1 : ((k : ℝ) + 1) / (q : ℝ) ^ n < 1 := hk1_lt_y.trans_le hy.2
      rw [div_lt_one hqn_pos] at h1
      exact_mod_cast (show (k : ℝ) < (q : ℝ) ^ n by linarith)
    let kFin : Fin (q ^ n) := ⟨k, hk_lt_qn⟩
    have hsub := dieCdf_rank_interval_sub hq p hp n kFin
    have hprod_pos : 0 < tupleProd p ((Fin.radixBlockEquiv q n).symm kFin) := by
      rw [tupleProd_def]
      exact Finset.prod_pos fun _ _ ↦ hpos _
    have h1 : dieCdf p x ≤ dieCdf p ((kFin : ℝ) / (q : ℝ) ^ n) := monotone_dieCdf p hx_lt_k.le
    have h3 : dieCdf p (((kFin : ℝ) + 1) / (q : ℝ) ^ n) ≤ dieCdf p y :=
      monotone_dieCdf p hk1_lt_y.le
    linarith

/-- The induced CDF `dieCdf p` is differentiable Lebesgue-almost everywhere on `[0, 1]`. -/
theorem ae_differentiableAt_dieCdf_Icc {q : ℕ} (p : PMF (Fin q)) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), DifferentiableAt ℝ (dieCdf p) x :=
  ae_restrict_of_ae (monotone_dieCdf p).ae_differentiableAt

/-- Under `HasSubunitWeights p`, the induced CDF `dieCdf p` is everywhere continuous, strictly
increasing on `[0, 1]` iff `∀ j, 0 < (p j).toReal`, and differentiable almost everywhere on
`[0, 1]`. -/
theorem maintheorem1 {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hp : HasSubunitWeights p) :
    Continuous (dieCdf p) ∧
      (StrictMonoOn (dieCdf p) (Set.Icc 0 1) ↔ ∀ j : Fin q, 0 < (p j).toReal) ∧
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), DifferentiableAt ℝ (dieCdf p) x :=
  ⟨continuous_dieCdf hq p hp, strictMonoOn_dieCdf_Icc_iff hq p hp,
    ae_differentiableAt_dieCdf_Icc p⟩

/-- Continuity, strict monotonicity criterion, and almost-everywhere differentiability of the
radix-encoded CDF for any i.i.d. sequence `x : ℕ → Ω → Fin q` with marginal `p.toMeasure` under
`HasSubunitWeights p`. -/
theorem maintheorem1_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    let F := ProbabilityTheory.cdf (P.map fun ω ↦ Real.ofDigits (fun i ↦ x i ω))
    Continuous F ∧
      (StrictMonoOn F (Set.Icc 0 1) ↔ ∀ j : Fin q, 0 < (p j).toReal) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), DifferentiableAt ℝ F t := by
  dsimp only
  rw [cdf_map_ofDigits_eq_dieCdf p hx_meas hx_indep hx_law]
  exact maintheorem1 hq p hp

/-- Sharpness counterexample for `HasSubunitWeights`: for every `q > 1`, the degenerate die
`p = PMF.pure 0` has weight `1` at `0` and induces a discontinuous CDF with a jump of size `1`
at `0`. -/
theorem exists_discontinuous_dieCdf_of_weight_one {q : ℕ} (hq : 1 < q) :
    ∃ p : PMF (Fin q), (∃ j : Fin q, (p j).toReal = 1) ∧ ¬ Continuous (dieCdf p) := by
  let z : Fin q := ⟨0, by omega⟩
  refine ⟨PMF.pure z, ⟨z, by simp⟩, fun hcont ↦ ?_⟩
  have hset : {ω : ℕ → Fin q | Real.ofDigits ω ≤ 0} = {fun _ : ℕ ↦ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 : ∀ n, (ω n : ℕ) = 0 :=
        Real.ofDigits_eq_zero_iff.mp (le_antisymm h (Real.ofDigits_nonneg ω))
      exact funext fun n ↦ Fin.ext (h0 n)
    · rintro rfl
      exact (Real.ofDigits_eq_zero_iff.mpr fun _ ↦ rfl).le
  have hcdf0 : dieCdf (PMF.pure z) 0 = 1 := by
    rw [dieCdf_eq_prob_le, hset, measureReal_def, dieSpaceMeasure_const_singleton_eq_one z,
      ENNReal.toReal_one]
  have htend_arg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have htend_val : Tendsto (fun n : ℕ ↦ dieCdf (PMF.pure z) (-(1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (dieCdf (PMF.pure z) 0)) :=
    (hcont.tendsto 0).comp htend_arg
  have hzero_seq : (fun n : ℕ ↦ dieCdf (PMF.pure z) (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 :=
    funext fun n ↦ dieCdf_of_lt_zero (PMF.pure z) (neg_lt_zero.mpr (by positivity))
  rw [hzero_seq, hcdf0] at htend_val
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds htend_val)

end MainTheorem1

/-! ### Borel's Law of Large Numbers and Normal Number Theorem -/

section DigitFrequencyLemmas

private lemma measurable_digitFreqCount_div {q : ℕ} {d : ℝ → ℕ → Fin q}
    (hd : ∀ i, Measurable fun x : ℝ ↦ d x i) (j : Fin q) (n : ℕ) :
    Measurable (fun x : ℝ ↦ (digitFreqCount (d x) j n : ℝ) / (n : ℝ)) := by
  have hsum : (fun x : ℝ ↦ (digitFreqCount (d x) j n : ℝ)) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range n, if d x i = j then (1 : ℝ) else 0 :=
    funext fun x ↦ digitFreqCount_cast_eq_sum (d x) j n
  have hmeas : Measurable (fun x : ℝ ↦ (digitFreqCount (d x) j n : ℝ)) := by
    rw [hsum]
    refine Finset.measurable_sum (Finset.range n) fun i _ ↦
      Measurable.ite ((measurableSet_singleton j).preimage (hd i))
        measurable_const measurable_const
  exact hmeas.div_const (n : ℝ)

private lemma measurableSet_tendsto_real_atTop {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, Measurable (g n)) (c : ℝ) :
    MeasurableSet {x : ℝ | Tendsto (fun n ↦ g n x) atTop (𝓝 c)} := by
  have heq : {x : ℝ | Tendsto (fun n ↦ g n x) atTop (𝓝 c)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : ℝ | |g n x - c| < ((k : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq]
    refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn ↦ (hN n hn).trans (by simpa [one_div] using hk)⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_Iio.preimage (continuous_abs.measurable.comp ((hg n).sub measurable_const))

private lemma countable_isTerminatingDigits (q : ℕ) [NeZero q] :
    {ω : ℕ → Fin q | Real.IsTerminatingDigits ω}.Countable := by
  let pad : ∀ N : ℕ, (Fin N → Fin q) → (ℕ → Fin q) := fun N w n ↦
    if h : n < N then w ⟨n, h⟩ else 0
  have hsub : {ω : ℕ → Fin q | Real.IsTerminatingDigits ω} ⊆
      ⋃ N : ℕ, Set.range (pad N) := by
    rintro ω ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, ⟨fun i : Fin N ↦ ω i.1, funext fun n ↦ ?_⟩⟩
    dsimp only [pad]
    split_ifs with h
    · rfl
    · exact Fin.ext (hN n (Nat.le_of_not_lt h)).symm
  exact (Set.countable_iUnion fun N ↦ (Set.finite_range (pad N)).countable).mono hsub

/-- Under `HasSubunitWeights p`, for every face `j : Fin q`, the set of `x ∈ (0, 1]` whose
non-terminating base-`q` digit frequency of `j` converges to `(p j).toReal` has full
`dieMeasure p`-measure `1`. -/
theorem lemma_blln {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) (j : Fin q) :
    dieMeasure p {x ∈ Set.Ioc (0 : ℝ) 1 |
      Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
        atTop (𝓝 (p j).toReal)} = 1 := by
  let S : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 |
    Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
      atTop (𝓝 (p j).toReal)}
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.inter (measurableSet_tendsto_real_atTop
      (measurable_digitFreqCount_div (measurable_nonTerminatingDigits_apply q) j) (p j).toReal)
  let f : Fin q → ℝ := Set.indicator ({j} : Set (Fin q)) 1
  have hf_mean : ∫ y, f y ∂p.toMeasure = (p j).toReal := by
    rw [integral_indicator_one (measurableSet_singleton j), measureReal_def,
      PMF.toMeasure_apply_singleton p j (measurableSet_singleton j)]
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi p.toMeasure
    (Integrable.of_finite (f := f) (μ := p.toMeasure))
  rw [hf_mean, ← dieSpaceMeasure_def] at hslln
  have hterm_null : dieSpaceMeasure p {ω : ℕ → Fin q | Real.IsTerminatingDigits ω} = 0 := by
    rw [← Set.biUnion_of_singleton {ω : ℕ → Fin q | Real.IsTerminatingDigits ω},
      measure_biUnion_null_iff (countable_isTerminatingDigits q)]
    exact fun u _ ↦ dieSpaceMeasure_singleton_eq_zero hq p hp u
  have hzero_null : dieSpaceMeasure p {ω : ℕ → Fin q | Real.ofDigits ω = 0} = 0 := by
    have h := dieMeasure_singleton_eq_zero hq p hp 0
    rwa [dieMeasure_def, Measure.map_apply measurable_ofDigits (measurableSet_singleton 0)] at h
  have h_ae_nt : ∀ᵐ ω ∂(dieSpaceMeasure p), ¬ Real.IsTerminatingDigits ω :=
    mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hterm_null)
  have h_ae_nz : ∀ᵐ ω ∂(dieSpaceMeasure p), Real.ofDigits ω ≠ 0 :=
    mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hzero_null)
  have h_ae_mem : ∀ᵐ ω ∂(dieSpaceMeasure p), Real.ofDigits ω ∈ S := by
    filter_upwards [hslln, h_ae_nt, h_ae_nz] with ω hlim hnt hnz
    have hIoc : Real.ofDigits ω ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (Real.ofDigits_nonneg ω) hnz.symm, Real.ofDigits_le_one ω⟩
    refine ⟨hIoc, ?_⟩
    rw [← eq_nonTerminatingDigits_of_ofDigits_eq hq hIoc rfl hnt]
    refine hlim.congr fun n ↦ ?_
    rw [digitFreqCount_cast_eq_sum, smul_eq_mul, div_eq_inv_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [f, Pi.single_apply]
  have hcompl : dieMeasure p Sᶜ = 0 := by
    rw [dieMeasure_def, Measure.map_apply measurable_ofDigits hS_meas.compl]
    exact mem_ae_iff.mp h_ae_mem
  exact (prob_compl_eq_zero_iff hS_meas).mp hcompl

/-- Sharpness counterexample for `HasSubunitWeights` in `lemma_blln`: for every `q > 1`, the
degenerate die `p = PMF.pure 0` concentrates all mass at `0 ∉ (0, 1]`, so the digit-frequency set
in `(0, 1]` has `dieMeasure p`-measure `0 ≠ 1`. -/
theorem exists_not_lemma_blln_of_weight_one {q : ℕ} [NeZero q] (hq : 1 < q) :
    ∃ (p : PMF (Fin q)) (j : Fin q), (p j).toReal = 1 ∧
      dieMeasure p {x ∈ Set.Ioc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (p j).toReal)} ≠ 1 := by
  let z : Fin q := ⟨0, by omega⟩
  refine ⟨PMF.pure z, z, by simp, ?_⟩
  have h0 : Real.ofDigits (fun _ : ℕ ↦ z) = 0 := Real.ofDigits_eq_zero_iff.mpr fun _ ↦ rfl
  have hcompl := dieMeasure_compl_singleton_eq_zero_of_eq_one (p := PMF.pure z) (j := z) (by simp)
  rw [h0] at hcompl
  have hIoc : dieMeasure (PMF.pure z) (Set.Ioc (0 : ℝ) 1) = 0 :=
    measure_mono_null (t := ({0} : Set ℝ)ᶜ)
      (fun _ hx hmem0 ↦ hx.1.ne' (Set.mem_singleton_iff.mp hmem0)) hcompl
  exact ne_of_eq_of_ne (measure_mono_null (fun _ hx ↦ hx.1) hIoc) zero_ne_one

private lemma volume_restrict_eq_one_of_ae_Ioo {A B : Set ℝ} (hAB : Set.Ioo (0 : ℝ) 1 =ᵐ[volume] A)
    (hB : MeasurableSet B) (h_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), x ∈ B) :
    volume.restrict A B = 1 := by
  have hA_ae : ∀ᵐ x ∂(volume.restrict A), x ∈ B := by
    rwa [Measure.restrict_congr_set hAB.symm]
  have hcompl : volume.restrict A Bᶜ = 0 := mem_ae_iff.mp hA_ae
  have htot : volume.restrict A Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, ← measure_congr hAB, Real.volume_Ioo]
    simp
  have hadd := measure_add_measure_compl (μ := volume.restrict A) hB
  rw [hcompl, add_zero, htot] at hadd
  exact hadd

private lemma ae_Ioo_tendsto_digitFreqCount {b : ℕ} [NeZero b] (hb : 1 < b) (j : Fin b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      x ∈ Set.Ioo (0 : ℝ) 1 ∧
        nonTerminatingDigits b x = Real.digits x b ∧
        Tendsto (fun n : ℕ ↦ (digitFreqCount (Real.digits x b) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (b : ℝ))) := by
  filter_upwards [Real.ae_restrict_Ioo_isNormalInBase hb, ae_restrict_mem measurableSet_Ioo]
    with x hnorm hx
  have hnq : ¬ ∃ m N : ℕ, x = (m : ℝ) / (b : ℝ) ^ N := by
    rintro ⟨m, N, rfl⟩
    exact Real.not_isNormalInBase_intCast_div_pow b (m : ℤ) N (by simpa using hnorm)
  refine ⟨hx, nonTerminatingDigits_eq_digits_of_not_qadic hb hx hnq, ?_⟩
  refine (hnorm.isSimplyNormal.tendsto_digitCount_div j.isLt).congr fun n ↦ ?_
  rw [Real.digitCount_Ico_eq ⟨hx.1.le, hx.2⟩ j n, digitFreqCount_def]

/-- Normal number theorem on `[0, 1]`: for every integer base `b > 1` and digit `j : Fin b`,
Lebesgue-almost every `x ∈ [0, 1]` has non-terminating base-`b` digit frequency of `j` tending to
`1 / b`. -/
theorem lemma_bnnt {b : ℕ} [NeZero b] (hb : 1 < b) (j : Fin b) :
    volume.restrict (Set.Icc (0 : ℝ) 1)
      {x ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits b x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (b : ℝ)))} = 1 :=
  volume_restrict_eq_one_of_ae_Ioo Ioo_ae_eq_Icc
    (measurableSet_Icc.inter (measurableSet_tendsto_real_atTop
      (measurable_digitFreqCount_div (measurable_nonTerminatingDigits_apply b) j) (1 / (b : ℝ))))
    ((ae_Ioo_tendsto_digitFreqCount hb j).mono fun _ ⟨hx, hdig, hlim⟩ ↦
      ⟨⟨hx.1.le, hx.2.le⟩, hdig.symm ▸ hlim⟩)

/-- Normal number theorem on `(0, 1]`: for every integer base `b > 1` and digit `j : Fin b`,
Lebesgue-almost every `x ∈ (0, 1]` has non-terminating base-`b` digit frequency of `j` tending to
`1 / b`. -/
theorem lemma_bnnt_Ioc {b : ℕ} [NeZero b] (hb : 1 < b) (j : Fin b) :
    volume.restrict (Set.Ioc (0 : ℝ) 1)
      {x ∈ Set.Ioc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits b x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (b : ℝ)))} = 1 :=
  volume_restrict_eq_one_of_ae_Ioo Ioo_ae_eq_Ioc
    (measurableSet_Ioc.inter (measurableSet_tendsto_real_atTop
      (measurable_digitFreqCount_div (measurable_nonTerminatingDigits_apply b) j) (1 / (b : ℝ))))
    ((ae_Ioo_tendsto_digitFreqCount hb j).mono fun _ ⟨hx, hdig, hlim⟩ ↦
      ⟨⟨hx.1, hx.2.le⟩, hdig.symm ▸ hlim⟩)

/-- Normal number theorem on `[0, 1]` stated using the proper digit expansion `Real.digits x b`. -/
theorem lemma_bnnt_digits {b : ℕ} [NeZero b] (hb : 1 < b) (j : Fin b) :
    volume.restrict (Set.Icc (0 : ℝ) 1)
      {x ∈ Set.Icc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (Real.digits x b) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (b : ℝ)))} = 1 :=
  volume_restrict_eq_one_of_ae_Ioo Ioo_ae_eq_Icc
    (measurableSet_Icc.inter (measurableSet_tendsto_real_atTop
      (measurable_digitFreqCount_div (measurable_digits_apply b) j) (1 / (b : ℝ))))
    ((ae_Ioo_tendsto_digitFreqCount hb j).mono fun _ ⟨hx, _, hlim⟩ ↦
      ⟨⟨hx.1.le, hx.2.le⟩, hlim⟩)

end DigitFrequencyLemmas

/-! ### Disjoint Supports and Almost-Everywhere Zero Derivative -/

section DisjointSupportsProp

private noncomputable def unitClampedStieltjes {μ : Measure ℝ} {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Icc 0 1))
    (hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Ioc a b) = ENNReal.ofReal (F b - F a)) :
    StieltjesFunction ℝ where
  toFun t := F (max 0 (min 1 t))
  mono' _ _ hxy :=
    hmono ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      (max_le_max_left 0 (min_le_min_left 1 hxy))
  right_continuous' x := by
    let g : ℝ → ℝ := fun t ↦ F (max 0 (min 1 t))
    change ContinuousWithinAt g (Set.Ici x) x
    by_cases hx0 : x < 0
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ F 0 := by
        filter_upwards [Iio_mem_nhds hx0] with t (ht : t < 0)
        simp [g, min_eq_right (ht.le.trans zero_le_one), max_eq_left ht.le]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · by_cases hx1 : 1 ≤ x
      · have hev : g =ᶠ[𝓝[≥] x] fun _ ↦ F 1 := by
          filter_upwards [self_mem_nhdsWithin] with t ht; simp [g, min_eq_left (hx1.trans ht)]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [g, min_eq_left hx1])
      · have hx_ge : 0 ≤ x := not_lt.mp hx0
        have hx_lt : x < 1 := not_le.mp hx1
        have hgx : g x = F x := by simp [g, min_eq_right hx_lt.le, max_eq_right hx_ge]
        rw [Metric.continuousWithinAt_iff]; intro ε hε
        let u : ℕ → ℝ := fun n ↦ min 1 (x + 1 / ((n : ℝ) + 1))
        have hu_anti : Antitone u := fun m n hmn ↦
          min_le_min_left 1 (add_le_add_right (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)) x)
        have hinter : (⋂ n : ℕ, Set.Ioc x (u n)) = ∅ := by
          ext t; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false,
            not_forall]
          by_cases hxt : x < t
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxt)
            exact ⟨n, fun h ↦ by linarith [h.2.trans (min_le_right 1 (x + 1 / ((n : ℝ) + 1)))]⟩
          · exact ⟨0, fun h ↦ hxt h.1⟩
        have hfin : μ (Set.Ioc x (u 0)) ≠ ⊤ := by
          rw [hμ x (u 0) hx_ge (le_min hx_lt.le (by linarith)) (min_le_left _ _)]
          exact ENNReal.ofReal_ne_top
        have hlim := tendsto_measure_iInter_atTop (μ := μ)
          (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
          (fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (hu_anti hmn)) ⟨0, hfin⟩
        rw [hinter, measure_empty] at hlim
        have hreal_lim : Tendsto (fun n : ℕ ↦ F (u n) - F x) atTop (𝓝 0) := by
          have h1 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
          rw [ENNReal.toReal_zero] at h1
          refine h1.congr fun n ↦ ?_
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hxu : x ≤ u n := le_min hx_lt.le (by linarith)
          have hnn : 0 ≤ F (u n) - F x :=
            sub_nonneg.mpr (hmono ⟨hx_ge, hx_lt.le⟩ ⟨hx_ge.trans hxu, min_le_left _ _⟩ hxu)
          simp only [Function.comp_apply, hμ x (u n) hx_ge hxu (min_le_left _ _),
            ENNReal.toReal_ofReal hnn]
        obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hreal_lim ε hε
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hxu_lt : x < u n := lt_min hx_lt (by linarith)
        have hlt_eps : F (u n) - F x < ε := by
          have hdist := hn n le_rfl; rw [Real.dist_eq, sub_zero] at hdist
          exact (le_abs_self _).trans_lt hdist
        refine ⟨u n - x, sub_pos.mpr hxu_lt, fun y (hy_ge : x ≤ y) hdist ↦ ?_⟩
        have hy_lt : y < u n := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)] at hdist; linarith
        have hgy_eq : g y = F y := by
          simp [g, min_eq_right (hy_lt.le.trans (min_le_left _ _)),
            max_eq_right (hx_ge.trans hy_ge)]
        have hgx_le : F x ≤ F y :=
          hmono ⟨hx_ge, hx_lt.le⟩ ⟨hx_ge.trans hy_ge, hy_lt.le.trans (min_le_left _ _)⟩ hy_ge
        have hgy_le : F y ≤ F (u n) :=
          hmono ⟨hx_ge.trans hy_ge, hy_lt.le.trans (min_le_left _ _)⟩
            ⟨hx_ge.trans hxu_lt.le, min_le_left _ _⟩ hy_lt.le
        rw [hgx, hgy_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgx_le)]; linarith

private lemma unitClampedStieltjes_measure_eq_restrict {μ : Measure ℝ} {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Icc 0 1))
    (hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Ioc a b) = ENNReal.ofReal (F b - F a)) :
    (unitClampedStieltjes hmono hμ).measure = μ.restrict (Set.Ioc (0 : ℝ) 1) := by
  let S := unitClampedStieltjes hmono hμ
  have hS_val : ∀ x ∈ Set.Icc (0 : ℝ) 1, S x = F x := fun x hx ↦ by
    change F (max 0 (min 1 x)) = F x; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hS_neg : ∀ x ≤ (0 : ℝ), S x = F 0 := fun x hx ↦ by
    change F (max 0 (min 1 x)) = F 0; rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx]
  have hS_ge1 : ∀ x ≥ (1 : ℝ), S x = F 1 := fun x hx ↦ by
    change F (max 0 (min 1 x)) = F 1; rw [min_eq_left hx, max_eq_right zero_le_one]
  have hS_Iic0 : S.measure (Set.Iic 0) = 0 := by
    have hunion : Set.Iic (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (-(n : ℝ)) 0 := by
      ext x; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt (-x); ⟨n, by linarith, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    rw [hunion]; refine measure_iUnion_null fun n ↦ ?_
    rw [StieltjesFunction.measure_Ioc, hS_neg 0 le_rfl, hS_neg (-(n : ℝ)) (by linarith), sub_self,
      ENNReal.ofReal_zero]
  have hS_Ioi1 : S.measure (Set.Ioi 1) = 0 := by
    have hunion : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc 1 (1 + (n : ℝ)) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt (x - 1); ⟨n, hx, by linarith⟩,
        fun ⟨_, hx, _⟩ ↦ hx⟩
    rw [hunion]; refine measure_iUnion_null fun n ↦ ?_
    rw [StieltjesFunction.measure_Ioc, hS_ge1 1 le_rfl, hS_ge1 (1 + (n : ℝ)) (by linarith),
      sub_self, ENNReal.ofReal_zero]
  have hS_compl : S.measure (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    have heq : (Set.Ioc (0 : ℝ) 1)ᶜ = Set.Iic 0 ∪ Set.Ioi 1 := by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun h ↦ (le_or_gt x 0).imp_right fun h0 ↦ not_le.mp fun h1 ↦ h ⟨h0, h1⟩,
        fun h ⟨h0, h1⟩ ↦ h.elim h0.not_ge h1.not_gt⟩
    rw [heq]; exact measure_union_null hS_Iic0 hS_Ioi1
  have hS_univ : S.measure Set.univ = ENNReal.ofReal (F 1 - F 0) := by
    have h := measure_add_measure_compl (μ := S.measure) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    rw [hS_compl, add_zero, StieltjesFunction.measure_Ioc, hS_val 1 ⟨zero_le_one, le_rfl⟩,
      hS_val 0 ⟨le_rfl, zero_le_one⟩] at h; exact h.symm
  have hS_fin : IsFiniteMeasure S.measure := ⟨by rw [hS_univ]; exact ENNReal.ofReal_lt_top⟩
  have hμ_fin : IsFiniteMeasure (μ.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, hμ 0 1 le_rfl zero_le_one le_rfl]; exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Ioc_finite S.measure (μ.restrict (Set.Ioc (0 : ℝ) 1)) ?_ fun a b _ ↦ ?_
  · rw [hS_univ, Measure.restrict_apply_univ, hμ 0 1 le_rfl zero_le_one le_rfl]
  · have hS_restrict : S.measure (Set.Ioc a b) = S.measure (Set.Ioc a b ∩ Set.Ioc 0 1) := by
      have h := measure_inter_add_sdiff (μ := S.measure) (Set.Ioc a b)
        (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
      have hd : S.measure (Set.Ioc a b \ Set.Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hS_compl
      rw [hd, add_zero] at h
      exact h.symm
    rw [hS_restrict, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc]
    by_cases hle : max a 0 ≤ min b 1
    · rw [StieltjesFunction.measure_Ioc, hS_val _ ⟨le_max_right _ _, hle.trans (min_le_right _ _)⟩,
        hS_val _ ⟨(le_max_right _ _).trans hle, min_le_right _ _⟩,
        hμ _ _ (le_max_right _ _) hle (min_le_right _ _)]
    · rw [Set.Ioc_eq_empty_of_le (le_of_lt (not_le.mp hle)), measure_empty, measure_empty]

private lemma disjointSupports_iff_restrict_Ioc (μ : Measure ℝ) :
    DisjointSupports μ volume ↔
      μ.restrict (Set.Ioc (0 : ℝ) 1) ⟂ₘ volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  rw [disjointSupports_iff_mutuallySingular_restrict, hvol]
  refine ⟨fun h ↦ h.mono_ac
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl).absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl, fun h ↦ ?_⟩
  refine Measure.MutuallySingular.mk (s := h.nullSet \ {0}) (t := (h.nullSet \ {0})ᶜ) ?_ ?_
    (Set.union_compl_self _).ge
  · rw [Measure.restrict_apply (h.measurableSet_nullSet.diff (measurableSet_singleton 0))]
    have hsub : (h.nullSet \ {0}) ∩ Set.Icc (0 : ℝ) 1 ⊆ h.nullSet ∩ Set.Ioc (0 : ℝ) 1 := by
      rintro x ⟨⟨hx1, hx0⟩, hx_ge, hx_le⟩
      exact ⟨hx1, lt_of_le_of_ne hx_ge (Ne.symm hx0), hx_le⟩
    refine measure_mono_null hsub ?_
    simpa [Measure.restrict_apply h.measurableSet_nullSet] using h.measure_nullSet
  · rw [Measure.restrict_apply (h.measurableSet_nullSet.diff (measurableSet_singleton 0)).compl]
    have hsub : (h.nullSet \ {0})ᶜ ∩ Set.Ioc (0 : ℝ) 1 ⊆ h.nullSetᶜ ∩ Set.Ioc (0 : ℝ) 1 := by
      rintro x ⟨hx1, hx_gt, hx_le⟩
      exact ⟨fun hm ↦ hx1 ⟨hm, hx_gt.ne'⟩, hx_gt, hx_le⟩
    refine measure_mono_null hsub ?_
    simpa [Measure.restrict_apply h.measurableSet_nullSet.compl] using h.measure_compl_nullSet

/-- For any Borel measure `μ` and function `F : ℝ → ℝ` monotone on `[0, 1]` satisfying
`μ (a, b] = F b - F a` on `[0, 1]`, `μ` and Lebesgue measure have disjoint supports on `[0, 1]` if
and only if `F` has derivative `0` Lebesgue-almost everywhere on `[0, 1]`. -/
theorem prop_disjointsupports_hasDerivAt {μ : Measure ℝ} {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Icc 0 1))
    (hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Ioc a b) = ENNReal.ofReal (F b - F a)) :
    DisjointSupports μ volume ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt F 0 x := by
  let S := unitClampedStieltjes hmono hμ
  have hS_meas : S.measure = μ.restrict (Set.Ioc (0 : ℝ) 1) :=
    unitClampedStieltjes_measure_eq_restrict hmono hμ
  have hS_fin : IsFiniteMeasure S.measure := by
    rw [hS_meas]
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hμ 0 1 le_rfl zero_le_one le_rfl]
    exact ENNReal.ofReal_lt_top
  have hS_compl : S.measure (Set.Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hS_meas, Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self,
      measure_empty]
  have hsing_iff : DisjointSupports μ volume ↔ S.measure ⟂ₘ volume := by
    rw [disjointSupports_iff_restrict_Ioc, ← hS_meas]
    refine ⟨fun h ↦ Measure.MutuallySingular.mk (s := h.nullSet ∪ (Set.Ioc (0 : ℝ) 1)ᶜ)
        (t := (h.nullSet ∪ (Set.Ioc (0 : ℝ) 1)ᶜ)ᶜ)
        (measure_union_null h.measure_nullSet hS_compl) ?_ (Set.union_compl_self _).ge,
      fun h ↦ h.mono_ac Measure.AbsolutelyContinuous.rfl
        Measure.restrict_le_self.absolutelyContinuous⟩
    rw [Set.compl_union, compl_compl]
    simpa [Measure.restrict_apply h.measurableSet_nullSet.compl] using h.measure_compl_nullSet
  have hrn_iff : S.measure ⟂ₘ volume ↔ ∀ᵐ x ∂volume, HasDerivAt S 0 x := by
    rw [← Measure.rnDeriv_eq_zero S.measure volume]
    refine ⟨fun hrn ↦ by filter_upwards [S.ae_hasDerivAt, hrn] with x hd h0; simpa [h0] using hd,
      fun hd0 ↦ by
        filter_upwards [S.ae_hasDerivAt, S.measure.rnDeriv_lt_top volume, hd0] with x hd hlt h0
        exact (ENNReal.toReal_eq_zero_iff _).mp (hd.unique h0) |>.resolve_right hlt.ne⟩
  have h_ae_Ioo : (∀ᵐ x ∂volume, HasDerivAt S 0 x) ↔
      ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt S 0 x := by
    refine ⟨fun h ↦ ae_restrict_of_ae h, fun h ↦ ?_⟩
    have h01 : ∀ᵐ x ∂volume, x ∉ ({0, 1} : Set ℝ) := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ x ∉ ({0, 1} : Set ℝ)} = ({0, 1} : Set ℝ) := by
        ext x; simp only [Set.mem_ofPred_eq, not_not]
      rw [hset]
      exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, h01] with x hxIoo hx01
    by_cases hx0 : x < 0
    · have hev : (S : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ F 0 := by
        filter_upwards [Iio_mem_nhds hx0] with t ht
        have ht0 : t < 0 := ht
        change F (max 0 (min 1 t)) = F 0
        rw [min_eq_right (ht0.le.trans zero_le_one), max_eq_left ht0.le]
      exact (hasDerivAt_const x (F 0)).congr_of_eventuallyEq hev
    · by_cases hx1 : 1 < x
      · have hev : (S : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ F 1 := by
          filter_upwards [Ioi_mem_nhds hx1] with t ht
          have ht1 : 1 < t := ht
          change F (max 0 (min 1 t)) = F 1
          rw [min_eq_left ht1.le, max_eq_right zero_le_one]
        exact (hasDerivAt_const x (F 1)).congr_of_eventuallyEq hev
      · exact hxIoo ⟨lt_of_le_of_ne (not_lt.mp hx0) (fun h0 ↦ hx01 (Or.inl h0.symm)),
          lt_of_le_of_ne (not_lt.mp hx1) (fun h1 ↦ hx01 (Or.inr h1))⟩
  have hcongr : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasDerivAt S 0 x ↔ HasDerivAt F 0 x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hev : (S : ℝ → ℝ) =ᶠ[𝓝 x] F := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      change F (max 0 (min 1 t)) = F t
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    exact hev.hasDerivAt_iff
  rw [hsing_iff, hrn_iff, h_ae_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact eventually_congr hcongr

/-- For any Borel measure `μ` and function `F : ℝ → ℝ` monotone on `[0, 1]` satisfying
`μ (a, b] = F b - F a` on `[0, 1]`, `μ` and Lebesgue measure have disjoint supports on `[0, 1]` if
and only if `deriv F x = 0` Lebesgue-almost everywhere on `[0, 1]`. -/
theorem prop_disjointsupports {μ : Measure ℝ} {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Icc 0 1))
    (hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ (Set.Ioc a b) = ENNReal.ofReal (F b - F a)) :
    DisjointSupports μ volume ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), deriv F x = 0 := by
  rw [prop_disjointsupports_hasDerivAt hmono hμ]
  let S := unitClampedStieltjes hmono hμ
  have hdiff_F : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), DifferentiableAt ℝ F x := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_of_ae S.mono.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioo] with x hdiff hx
    have hev : (S : ℝ → ℝ) =ᶠ[𝓝 x] F := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      change F (max 0 (min 1 t)) = F t
      rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
    exact hdiff.congr_of_eventuallyEq hev.symm
  exact eventually_congr (hdiff_F.mono fun _ hdiff ↦
    ⟨fun h ↦ h.deriv, fun h ↦ h ▸ hdiff.hasDerivAt⟩)

/-- For any Borel measure `μ` finite on `(0, 1]` and any function `F : ℝ → ℝ` satisfying
`μ.real (a, b] = F b - F a` for `0 ≤ a ≤ b ≤ 1` (which automatically entails monotonicity of `F`),
`μ` and Lebesgue measure have disjoint supports on `[0, 1]` if and only if `deriv F x = 0`
Lebesgue-almost everywhere on `[0, 1]`. -/
theorem prop_disjointsupports_measureReal {μ : Measure ℝ} {F : ℝ → ℝ}
    (hfin : μ (Set.Ioc 0 1) ≠ ⊤)
    (hμ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → μ.real (Set.Ioc a b) = F b - F a) :
    DisjointSupports μ volume ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), deriv F x = 0 := by
  have hmono : MonotoneOn F (Set.Icc 0 1) := fun a ha b hb hab ↦ by
    have h := hμ a b ha.1 hab hb.2
    linarith [measureReal_nonneg (μ := μ) (s := Set.Ioc a b)]
  refine prop_disjointsupports hmono fun a b ha hab hb ↦ ?_
  have hlt : μ (Set.Ioc a b) < ⊤ :=
    (measure_mono (Set.Ioc_subset_Ioc ha hb)).trans_lt hfin.lt_top
  rw [← hμ a b ha hab hb, measureReal_def, ENNReal.ofReal_toReal hlt.ne]

/-- Disjoint-supports characterization specialized to any `StieltjesFunction ℝ`. -/
theorem prop_disjointsupports_stieltjes (F : StieltjesFunction ℝ) :
    DisjointSupports F.measure volume ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt F 0 x :=
  prop_disjointsupports_hasDerivAt (F.mono.monotoneOn _) fun a b _ _ _ ↦ F.measure_Ioc a b

/-- Disjoint-supports characterization specialized to `dieMeasure p` and `dieCdf p`. -/
theorem disjointSupports_dieMeasure_iff_ae_hasDerivAt_zero {q : ℕ} (p : PMF (Fin q)) :
    DisjointSupports (dieMeasure p) volume ↔
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x :=
  prop_disjointsupports_hasDerivAt ((monotone_dieCdf p).monotoneOn _)
    fun a b _ _ _ ↦ dieMeasure_Ioc p a b

end DisjointSupportsProp

/-! ### Uniform/Singular Dichotomy, Recursion, and Billingsley Characterization -/

section MainTheorem2

private lemma dieSpaceMeasure_first_eq_and_shift_le {q : ℕ} (p : PMF (Fin q)) (k : Fin q)
    (y : ℝ) :
    dieSpaceMeasure p {ω : ℕ → Fin q | ω 0 = k ∧ Real.ofDigits (fun i ↦ ω (i + 1)) ≤ y} =
      p k * dieSpaceMeasure p {ω : ℕ → Fin q | Real.ofDigits ω ≤ y} := by
  have hdisj : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) :=
    Set.disjoint_singleton_left.mpr fun ⟨n, hn⟩ ↦ Nat.succ_ne_zero n hn
  have hind : IndepFun (fun ω : ℕ → Fin q ↦ ω 0) (fun ω : ℕ → Fin q ↦ fun i ↦ ω (i + 1))
      (dieSpaceMeasure p) := by
    rw [dieSpaceMeasure_def]
    have hφ : Measurable (fun f : ↥({0} : Set ℕ) → Fin q ↦ f ⟨0, rfl⟩) :=
      measurable_pi_apply _
    have hψ : Measurable (fun f : ↥(Set.range Nat.succ) → Fin q ↦ fun i : ℕ ↦ f ⟨i + 1, i, rfl⟩) :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ p.toMeasure)
      hdisj).comp hφ hψ
  have hmeas_le : MeasurableSet {ω : ℕ → Fin q | Real.ofDigits ω ≤ y} :=
    measurableSet_Iic.preimage measurable_ofDigits
  have hinter : {ω : ℕ → Fin q | ω 0 = k ∧ Real.ofDigits (fun i ↦ ω (i + 1)) ≤ y} =
      (fun ω : ℕ → Fin q ↦ ω 0) ⁻¹' {k} ∩
        (fun ω : ℕ → Fin q ↦ fun i ↦ ω (i + 1)) ⁻¹' {ω : ℕ → Fin q | Real.ofDigits ω ≤ y} := rfl
  rw [hinter, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k) hmeas_le]
  have hfirst : dieSpaceMeasure p ((fun ω : ℕ → Fin q ↦ ω 0) ⁻¹' {k}) = p k := by
    have heq : (fun ω : ℕ → Fin q ↦ ω 0) ⁻¹' {k} = prefixCylinder (fun _ : Fin 1 ↦ k) := by
      ext ω; simp
    rw [heq, dieSpaceMeasure_prefixCylinder]; simp
  have hshift_meas : Measurable (fun ω : ℕ → Fin q ↦ fun i ↦ ω (i + 1)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i + 1)
  have hshift_law : (dieSpaceMeasure p).map (fun ω : ℕ → Fin q ↦ fun i ↦ ω (i + 1)) =
      dieSpaceMeasure p := by
    rw [dieSpaceMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  rw [hfirst, ← Measure.map_apply hshift_meas hmeas_le, hshift_law]

private lemma dieSpaceMeasure_gt_and_ofDigits_le_eq_zero {q : ℕ} (hq : 0 < q) (p : PMF (Fin q))
    (k : Fin q) {x : ℝ} (hx2 : x ≤ ((k : ℝ) + 1) / q) :
    dieSpaceMeasure p {ω : ℕ → Fin q | k < ω 0 ∧ Real.ofDigits ω ≤ x} = 0 := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hk1 : (k : ℕ) + 1 < q
  · let c1 : Fin q := ⟨(k : ℕ) + 1, hk1⟩
    let c0 : Fin q := ⟨0, hq⟩
    have hc_ne : c1 ≠ c0 := fun h ↦ by have := congrArg Fin.val h; simp [c1, c0] at this
    have hsub : ∀ n : ℕ, {ω : ℕ → Fin q | k < ω 0 ∧ Real.ofDigits ω ≤ x} ⊆
        prefixCylinder (Fin.cons c1 fun _ : Fin n ↦ c0) := by
      intro n ω ⟨hgt, hle⟩
      have hmul := Real.mul_ofDigits_eq_add_ofDigits_shift ω
      have hqx_le : (q : ℝ) * x ≤ (k : ℝ) + 1 := (le_div_iff₀' hqR).mp hx2
      have hω0_ge : (k : ℝ) + 1 ≤ (ω 0 : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
      have hqof_le : (q : ℝ) * Real.ofDigits ω ≤ (q : ℝ) * x :=
        mul_le_mul_of_nonneg_left hle hqR.le
      have hshift_zero : Real.ofDigits (fun i ↦ ω (i + 1)) = 0 := by
        linarith [Real.ofDigits_nonneg (fun i ↦ ω (i + 1))]
      have hω0_fin : ω 0 = c1 := Fin.ext (by exact_mod_cast (show (ω 0 : ℝ) = (k : ℝ) + 1 by
        linarith))
      have htail_zero : ∀ i : ℕ, (ω (i + 1) : ℕ) = 0 := Real.ofDigits_eq_zero_iff.mp hshift_zero
      exact mem_prefixCylinder_iff.mpr fun i ↦ Fin.cases (by simpa using hω0_fin)
        (fun j ↦ by simpa [c0] using Fin.ext (htail_zero j.1)) i
    have hle_prod : ∀ n : ℕ,
        dieSpaceMeasure p {ω : ℕ → Fin q | k < ω 0 ∧ Real.ofDigits ω ≤ x} ≤
          p c1 * (p c0) ^ n := fun n ↦ by
      have hm := measure_mono (μ := dieSpaceMeasure p) (hsub n)
      rw [dieSpaceMeasure_prefixCylinder, Fin.prod_univ_succ] at hm
      simpa using hm
    by_cases hlt1 : (p c0).toReal < 1
    · have htend : Tendsto (fun n : ℕ ↦ p c1 * (p c0) ^ n) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ p c1 * (p c0) ^ n) =
            fun n : ℕ ↦ ENNReal.ofReal ((p c1).toReal * (p c0).toReal ^ n) := funext fun n ↦ by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (p.apply_ne_top c1), ENNReal.ofReal_toReal (p.apply_ne_top c0)]
        rw [heq, ← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hlt1).const_mul
            (p c1).toReal)
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle_prod) bot_le
    · have hc0_one : (p c0).toReal = 1 := le_antisymm (toReal_pmf_le_one p c0) (not_lt.mp hlt1)
      have hc1_zero_real : (p c1).toReal = 0 := by
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun l : Fin q ↦ (p l).toReal)
          (Finset.subset_univ ({c1, c0})) (fun _ _ _ ↦ ENNReal.toReal_nonneg)
        rw [Finset.sum_pair hc_ne, sum_toReal_pmf] at hsum
        linarith [ENNReal.toReal_nonneg (a := p c1)]
      have hc1_zero : p c1 = 0 :=
        (ENNReal.toReal_eq_zero_iff (p c1)).mp hc1_zero_real |>.resolve_right (p.apply_ne_top c1)
      exact le_antisymm (by simpa [hc1_zero] using hle_prod 0) bot_le
  · have hempty : {ω : ℕ → Fin q | k < ω 0 ∧ Real.ofDigits ω ≤ x} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hgt; have := (ω 0).isLt; have := Fin.lt_def.mp hgt; omega
    rw [hempty, measure_empty]

/-- For every face `k : Fin q` and every `x ∈ [k / q, (k + 1) / q]`, the induced CDF satisfies the
piecewise-affine recursion `F(x) = (∑ j < k, p_j) + p_k * F(q * x - k)`. -/
theorem dieCdf_recursion {q : ℕ} (hq : 0 < q) (p : PMF (Fin q)) (k : Fin q) {x : ℝ}
    (hx : x ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q)) :
    dieCdf p x = (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
      (p k).toReal * dieCdf p ((q : ℝ) * x - (k : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let E : Set (ℕ → Fin q) := {ω | Real.ofDigits ω ≤ x}
  let E_lt : Set (ℕ → Fin q) := {ω | ω 0 < k}
  let E_eq : Set (ℕ → Fin q) :=
    {ω | ω 0 = k ∧ Real.ofDigits (fun i ↦ ω (i + 1)) ≤ (q : ℝ) * x - k}
  let E_gt : Set (ℕ → Fin q) := {ω | k < ω 0 ∧ Real.ofDigits ω ≤ x}
  have hE_eq : E = E_lt ∪ E_eq ∪ E_gt := by
    ext ω
    simp only [E, E_lt, E_eq, E_gt, Set.mem_ofPred_eq, Set.mem_union]
    rcases lt_trichotomy (ω 0) k with hlt | heq | hgt
    · have hle : Real.ofDigits ω ≤ x := by
        have hmul := Real.mul_ofDigits_eq_add_ofDigits_shift ω
        have h1 : (ω 0 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
        have h3 : (k : ℝ) ≤ (q : ℝ) * x := (div_le_iff₀' hqR).mp hx.1
        exact le_of_mul_le_mul_left (by linarith [Real.ofDigits_le_one (fun i ↦ ω (i + 1))]) hqR
      simp [hlt, hle]
    · have hiff : Real.ofDigits ω ≤ x ↔ Real.ofDigits (fun i ↦ ω (i + 1)) ≤ (q : ℝ) * x - k := by
        have hmul := Real.mul_ofDigits_eq_add_ofDigits_shift ω
        rw [heq] at hmul
        exact ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hqR.le],
          fun h ↦ le_of_mul_le_mul_left (by linarith) hqR⟩
      simp [heq, hiff]
    · simp [hgt, hgt.not_gt, hgt.ne']
  have hElt_eq : E_lt = ⋃ j ∈ Finset.univ.filter (· < k), prefixCylinder (fun _ : Fin 1 ↦ j) := by
    ext ω; simp [E_lt]
  have hEeq_meas : MeasurableSet E_eq :=
    ((measurableSet_singleton k).preimage (measurable_pi_apply 0)).inter
      (measurableSet_Iic.preimage (measurable_ofDigits.comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply (i + 1))))
  have hEgt_meas : MeasurableSet E_gt :=
    ((measurableSet_Ioi (a := k)).preimage (measurable_pi_apply 0)).inter
      (measurableSet_Iic.preimage measurable_ofDigits)
  have hdisj1 : Disjoint E_lt E_eq := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.ne h2.1
  have hdisj2 : Disjoint (E_lt ∪ E_eq) E_gt :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      h1.elim (fun h ↦ (h.trans h2.1).false) (fun h ↦ h2.1.ne' h.1)
  have hμ_E : dieSpaceMeasure p E = dieSpaceMeasure p E_lt + dieSpaceMeasure p E_eq := by
    rw [hE_eq, measure_union hdisj2 hEgt_meas, measure_union hdisj1 hEeq_meas,
      dieSpaceMeasure_gt_and_ofDigits_le_eq_zero hq p k hx.2, add_zero]
  have hμ_lt : dieSpaceMeasure p E_lt = ∑ j ∈ Finset.univ.filter (· < k), p j := by
    rw [hElt_eq, measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun _ _ ↦ by simp [dieSpaceMeasure_prefixCylinder]
    · intro _ _ _ _ hne
      exact Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_prefixCylinder_iff.mp h1 0).symm.trans (mem_prefixCylinder_iff.mp h2 0))
    · exact fun _ _ ↦ measurableSet_prefixCylinder _
  rw [dieCdf_eq_prob_le, dieCdf_eq_prob_le, measureReal_def, measureReal_def]
  change (dieSpaceMeasure p E).toReal = _
  rw [hμ_E, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hμ_lt,
    dieSpaceMeasure_first_eq_and_shift_le p k ((q : ℝ) * x - k),
    ENNReal.toReal_sum (fun j _ ↦ p.apply_ne_top j), ENNReal.toReal_mul]

/-- Two-branch recursion formula for the CDF of a `2`-sided coin on `[0, 1]`. -/
theorem dieCdf_coin_recursion (p : PMF (Fin 2)) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), dieCdf p x = (p 0).toReal * dieCdf p (2 * x)) ∧
      (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1,
        dieCdf p x = (p 0).toReal + (p 1).toReal * dieCdf p (2 * x - 1)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := dieCdf_recursion (by norm_num : 0 < 2) p (0 : Fin 2) (by simpa using hx)
    have hfilt : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [hfilt] at h; simpa using h
  · have h := dieCdf_recursion (by norm_num : 0 < 2) p (1 : Fin 2) (by
      simpa [show ((1 : Fin 2) : ℝ) = 1 by simp, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using hx)
    have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [hfilt] at h; simpa using h

/-- If every face of a `q`-sided die (`1 < q`) has probability `1 / q`, then `dieCdf p x = x` on
`[0, 1]` and `dieMeasure p = volume.restrict [0, 1]`. -/
theorem maintheorem2_uniform {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hunif : ∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, dieCdf p x = x) ∧
      dieMeasure p = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have : NeZero q := ⟨by omega⟩
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp : HasSubunitWeights p := (hasSubunitWeights_iff p).mpr fun j ↦ by
    rw [hunif j, div_lt_one (by positivity)]; exact hqR
  have hgrid : ∀ n k : ℕ, k ≤ q ^ n →
      dieCdf p ((k : ℝ) / (q : ℝ) ^ n) = (k : ℝ) / (q : ℝ) ^ n := by
    intro n k
    induction k with
    | zero => intro _; simpa using dieCdf_zero hq p hp
    | succ k ih =>
      intro hk
      have hk_lt : k < q ^ n := Nat.lt_of_succ_le hk
      have hsub := dieCdf_rank_interval_sub hq p hp n ⟨k, hk_lt⟩
      have hprod : tupleProd p ((Fin.radixBlockEquiv q n).symm ⟨k, hk_lt⟩) = 1 / (q : ℝ) ^ n := by
        rw [tupleProd_def]; simp_rw [hunif]; simp [one_div]
      rw [hprod] at hsub
      have hih := ih hk_lt.le
      have hstep : (((k + 1 : ℕ) : ℝ) / (q : ℝ) ^ n) = ((k : ℝ) + 1) / (q : ℝ) ^ n := by
        push_cast; rfl
      rw [hstep]
      have hdiff : ((k : ℝ) + 1) / (q : ℝ) ^ n - (k : ℝ) / (q : ℝ) ^ n = 1 / (q : ℝ) ^ n := by
        ring
      change dieCdf p (((k : ℝ) + 1) / (q : ℝ) ^ n) - dieCdf p ((k : ℝ) / (q : ℝ) ^ n) =
        1 / (q : ℝ) ^ n at hsub
      linarith
  have hcdf_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, dieCdf p x = x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · exact dieCdf_one p
    · have hle_inv : ∀ n : ℕ, |dieCdf p x - x| ≤ ((q : ℝ)⁻¹) ^ n := fun n ↦ by
        have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
        set k : ℕ := ⌊(q : ℝ) ^ n * x⌋₊
        have hqx_nn : 0 ≤ (q : ℝ) ^ n * x := mul_nonneg hqn_pos.le hx.1
        have hk_le_x : (k : ℝ) / (q : ℝ) ^ n ≤ x :=
          (div_le_iff₀' hqn_pos).mpr (Nat.floor_le hqx_nn)
        have hx_le_k1 : x ≤ ((k + 1 : ℕ) : ℝ) / (q : ℝ) ^ n :=
          (le_div_iff₀' hqn_pos).mpr (by
            simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((q : ℝ) ^ n * x)).le)
        have hk_lt_qn : k < q ^ n := by
          rw [Nat.floor_lt hqx_nn]
          calc (q : ℝ) ^ n * x < (q : ℝ) ^ n * 1 := mul_lt_mul_of_pos_left hx1 hqn_pos
            _ = ((q ^ n : ℕ) : ℝ) := by simp
        have hlo : (k : ℝ) / (q : ℝ) ^ n ≤ dieCdf p x :=
          hgrid n k hk_lt_qn.le ▸ monotone_dieCdf p hk_le_x
        have hhi : dieCdf p x ≤ ((k + 1 : ℕ) : ℝ) / (q : ℝ) ^ n :=
          hgrid n (k + 1) (Nat.succ_le_of_lt hk_lt_qn) ▸ monotone_dieCdf p hx_le_k1
        have hwidth : ((k + 1 : ℕ) : ℝ) / (q : ℝ) ^ n - (k : ℝ) / (q : ℝ) ^ n =
            ((q : ℝ)⁻¹) ^ n := by push_cast; rw [inv_pow, ← one_div]; ring
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : |dieCdf p x - x| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hqR)) hle_inv
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  refine ⟨hcdf_Icc, ?_⟩
  have hp_eq : p = Real.radixUniformPMF q := by
    ext j
    rw [Real.radixUniformPMF_apply, ← ENNReal.ofReal_toReal (p.apply_ne_top j), hunif j,
      one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [dieMeasure_def, dieSpaceMeasure_def, hp_eq, ← Real.radixUniformMeasure_def,
    Real.map_ofDigits_radixUniformMeasure hq, Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- Explicit piecewise formula for the CDF of the uniform `q`-sided die on all of `ℝ`. -/
theorem dieCdf_uniform_piecewise {q : ℕ} [NeZero q] (hq : 1 < q) (x : ℝ) :
    dieCdf (uniformDiePMF q) x = if x < 0 then 0 else if x ≤ 1 then x else 1 := by
  split_ifs with hx0 hx1
  · exact dieCdf_of_lt_zero (uniformDiePMF q) hx0
  · exact (maintheorem2_uniform hq (uniformDiePMF q) (toReal_uniformDiePMF q)).1 x
      ⟨not_lt.mp hx0, hx1⟩
  · exact dieCdf_of_one_le (uniformDiePMF q) (not_le.mp hx1).le

/-- For any unfair `q`-sided die (`1 < q`), `dieMeasure p` and Lebesgue measure have disjoint
supports on `[0, 1]`, are mutually singular, and `dieCdf p` has derivative `0` almost everywhere
on `[0, 1]`. -/
theorem maintheorem2_singular {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) (hunfair : IsUnfairDie p) :
    DisjointSupports (dieMeasure p) volume ∧
      dieMeasure p ⟂ₘ volume ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), deriv (dieCdf p) x = 0) := by
  have : NeZero q := ⟨by omega⟩
  have hDS : DisjointSupports (dieMeasure p) volume := by
    by_cases hp : HasSubunitWeights p
    · obtain ⟨k, hk⟩ := (isUnfairDie_iff p).mp hunfair
      let S : Fin q → Set ℝ := fun j ↦ {x ∈ Set.Ioc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (p j).toReal)}
      let T : Fin q → Set ℝ := fun j ↦ {x ∈ Set.Ioc (0 : ℝ) 1 |
        Tendsto (fun n : ℕ ↦ (digitFreqCount (nonTerminatingDigits q x) j n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 / (q : ℝ)))}
      let Stilde : Set ℝ := ⋂ j : Fin q, S j
      let Ttilde : Set ℝ := ⋂ j : Fin q, T j
      have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦
        measurableSet_Ioc.inter (measurableSet_tendsto_real_atTop
          (measurable_digitFreqCount_div (measurable_nonTerminatingDigits_apply q) j) (p j).toReal)
      have hT_meas : ∀ j, MeasurableSet (T j) := fun j ↦
        measurableSet_Ioc.inter (measurableSet_tendsto_real_atTop
          (measurable_digitFreqCount_div (measurable_nonTerminatingDigits_apply q) j) (1 / (q : ℝ)))
      have hSt_meas : MeasurableSet Stilde := MeasurableSet.iInter hS_meas
      have hTt_meas : MeasurableSet Ttilde := MeasurableSet.iInter hT_meas
      have hμ_St_compl : dieMeasure p Stildeᶜ = 0 := by
        rw [show Stildeᶜ = ⋃ j : Fin q, (S j)ᶜ by simp [Stilde, Set.compl_iInter]]
        exact measure_iUnion_null fun j ↦
          (prob_compl_eq_zero_iff (hS_meas j)).mpr (lemma_blln hq p hp j)
      have hvol_Tt_compl : (volume.restrict (Set.Ioc (0 : ℝ) 1)) Ttildeᶜ = 0 := by
        rw [show Ttildeᶜ = ⋃ j : Fin q, (T j)ᶜ by simp [Ttilde, Set.compl_iInter]]
        refine measure_iUnion_null fun j ↦ ?_
        have hadd := measure_add_measure_compl (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
          (hT_meas j)
        have htot : (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ = 1 := by simp [Real.volume_Ioc]
        rw [lemma_bnnt_Ioc hq j, htot] at hadd
        have h1 : (1 : ENNReal) + (volume.restrict (Set.Ioc (0 : ℝ) 1)) (T j)ᶜ = 1 + 0 := by
          simpa using hadd
        exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp h1
      have hdisj_ST : Disjoint Stilde Ttilde := Set.disjoint_left.mpr fun _ hxS hxT ↦
        hk (tendsto_nhds_unique (Set.mem_iInter.mp hxS k).2 (Set.mem_iInter.mp hxT k).2)
      rw [disjointSupports_iff]
      refine ⟨Stilde, Ttilde, hSt_meas, hTt_meas,
        measure_mono_null (fun _ hx ↦ hx.2) hμ_St_compl, ?_, hdisj_ST⟩
      have h1 : volume (Set.Icc (0 : ℝ) 1 \ Ttilde) =
          (volume.restrict (Set.Icc (0 : ℝ) 1)) Ttildeᶜ := by
        rw [Measure.restrict_apply hTt_meas.compl, Set.sdiff_eq, Set.inter_comm]
      rw [h1, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      exact hvol_Tt_compl
    · rw [hasSubunitWeights_iff, not_forall] at hp
      obtain ⟨j, hj⟩ := hp
      have hj1 : (p j).toReal = 1 := le_antisymm (toReal_pmf_le_one p j) (not_lt.mp hj)
      let x0 : ℝ := Real.ofDigits (fun _ : ℕ ↦ j)
      rw [disjointSupports_iff]
      exact ⟨{x0}, ({x0} : Set ℝ)ᶜ, measurableSet_singleton x0,
        (measurableSet_singleton x0).compl,
        measure_mono_null (fun _ hx ↦ hx.2) (dieMeasure_compl_singleton_eq_zero_of_eq_one hj1),
        measure_mono_null (fun _ hx ↦ by simpa using hx.2) Real.volume_singleton,
        disjoint_compl_right⟩
  have hmut : dieMeasure p ⟂ₘ volume := by
    have hr := (disjointSupports_iff_mutuallySingular_restrict (dieMeasure p) volume).mp hDS
    refine Measure.MutuallySingular.mk (s := hr.nullSet ∪ (Set.Icc (0 : ℝ) 1)ᶜ)
      (t := (hr.nullSet ∪ (Set.Icc (0 : ℝ) 1)ᶜ)ᶜ) ?_ ?_ (Set.union_compl_self _).ge
    · have h1 : dieMeasure p hr.nullSet =
          (dieMeasure p).restrict (Set.Icc (0 : ℝ) 1) hr.nullSet := by
        rw [Measure.restrict_apply hr.measurableSet_nullSet]
        have h := measure_inter_add_sdiff (μ := dieMeasure p) hr.nullSet
          (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
        have hd : dieMeasure p (hr.nullSet \ Set.Icc (0 : ℝ) 1) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) (dieMeasure_compl_Icc_zero_one p)
        rw [hd, add_zero] at h
        exact h.symm
      exact measure_union_null (h1.trans hr.measure_nullSet) (dieMeasure_compl_Icc_zero_one p)
    · rw [Set.compl_union, compl_compl]
      simpa [Measure.restrict_apply hr.measurableSet_nullSet.compl] using hr.measure_compl_nullSet
  have hhasDeriv : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x :=
    (disjointSupports_dieMeasure_iff_ae_hasDerivAt_zero p).mp hDS
  exact ⟨hDS, hmut, hhasDeriv, hhasDeriv.mono fun _ hx ↦ hx.deriv⟩

/-- Combined characterization of the uniform and singular regimes for any `q`-sided die (`1 < q`)
together with the rank-`1` piecewise-affine recursion formula on `[0, 1]`. -/
theorem maintheorem2 {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) :
    ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, dieCdf p x = x) ∧
        dieMeasure p = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (IsUnfairDie p →
        DisjointSupports (dieMeasure p) volume ∧
          dieMeasure p ⟂ₘ volume ∧
          (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x)) ∧
      (∀ k : Fin q, ∀ x ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q),
        dieCdf p x = (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
          (p k).toReal * dieCdf p ((q : ℝ) * x - (k : ℝ))) :=
  ⟨fun hu ↦ maintheorem2_uniform hq p hu,
    fun huf ↦ let h := maintheorem2_singular hq p huf; ⟨h.1, h.2.1, h.2.2.1⟩,
    fun k _ hx ↦ dieCdf_recursion (by omega) p k hx⟩

/-- Uniform/singular dichotomy and rank-`1` recursion formula stated directly for an arbitrary
probability space `(Ω, P)` and i.i.d. sequence `x : ℕ → Ω → Fin q` with marginal `p.toMeasure`. -/
theorem maintheorem2_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 1 < q) (p : PMF (Fin q)) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    let μ := P.map fun ω ↦ Real.ofDigits (fun i ↦ x i ω)
    let F := ProbabilityTheory.cdf μ
    ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, F t = t) ∧ μ = volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (IsUnfairDie p →
        DisjointSupports μ volume ∧ μ ⟂ₘ volume ∧
          (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt F 0 t)) ∧
      (∀ k : Fin q, ∀ t ∈ Set.Icc ((k : ℝ) / q) (((k : ℝ) + 1) / q),
        F t = (∑ j ∈ Finset.univ.filter (· < k), (p j).toReal) +
          (p k).toReal * F ((q : ℝ) * t - (k : ℝ))) := by
  dsimp only
  rw [map_ofDigits_eq_dieMeasure p hx_meas hx_indep hx_law, ← dieCdf_def]
  exact maintheorem2 hq p

/-- Among all `q`-sided Bernoulli die distributions (`1 < q`), `dieMeasure p` is absolutely
continuous with respect to Lebesgue measure if and only if `p = uniformDiePMF q`. -/
theorem folklore2_characterization {q : ℕ} [NeZero q] (hq : 1 < q) (p : PMF (Fin q)) :
    dieMeasure p ≪ volume ↔ p = uniformDiePMF q := by
  refine ⟨fun hac ↦ ?_, fun h ↦ by
    rw [h, (maintheorem2_uniform hq (uniformDiePMF q) (toReal_uniformDiePMF q)).2]
    exact Measure.restrict_le_self.absolutelyContinuous⟩
  by_contra hne
  have hmut := (maintheorem2_singular hq p ((isUnfairDie_iff_ne_uniform p).mpr hne)).2.1
  have hzero := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hmut
  have h1 : (dieMeasure p) Set.univ = 1 := measure_univ
  rw [hzero] at h1; simp at h1

/-- Complete four-part characterization of the induced `q`-sided die CDF under `HasSubunitWeights`:
continuity, strict monotonicity criterion, uniform identity, and singularity in the unfair case. -/
theorem conjecture_billingsley_dice {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) :
    Continuous (dieCdf p) ∧
      (StrictMonoOn (dieCdf p) (Set.Icc 0 1) ↔ ∀ j : Fin q, 0 < (p j).toReal) ∧
      ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) → ∀ x ∈ Set.Icc (0 : ℝ) 1, dieCdf p x = x) ∧
      (IsUnfairDie p →
        dieMeasure p ⟂ₘ volume ∧
          ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (dieCdf p) 0 x) :=
  ⟨continuous_dieCdf hq p hp, strictMonoOn_dieCdf_Icc_iff hq p hp,
    fun hu ↦ (maintheorem2_uniform hq p hu).1,
    fun huf ↦ let h := maintheorem2_singular hq p huf; ⟨h.2.1, h.2.2.1⟩⟩

/-- Complete four-part die CDF characterization stated directly for an arbitrary probability space
`(Ω, P)` and i.i.d. sequence `x : ℕ → Ω → Fin q` with marginal `p.toMeasure`. -/
theorem conjecture_billingsley_dice_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℕ} (hq : 1 < q) (p : PMF (Fin q))
    (hp : HasSubunitWeights p) {x : ℕ → Ω → Fin q}
    (hx_meas : ∀ i, Measurable (x i)) (hx_indep : iIndepFun x P)
    (hx_law : ∀ i, P.map (x i) = p.toMeasure) :
    let μ := P.map fun ω ↦ Real.ofDigits (fun i ↦ x i ω)
    let F := ProbabilityTheory.cdf μ
    Continuous F ∧
      (StrictMonoOn F (Set.Icc 0 1) ↔ ∀ j : Fin q, 0 < (p j).toReal) ∧
      ((∀ j : Fin q, (p j).toReal = 1 / (q : ℝ)) → ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = t) ∧
      (IsUnfairDie p →
        μ ⟂ₘ volume ∧
          ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt F 0 t) := by
  dsimp only
  rw [map_ofDigits_eq_dieMeasure p hx_meas hx_indep hx_law, ← dieCdf_def]
  exact conjecture_billingsley_dice hq p hp

end MainTheorem2

/-! ### Cantor Distribution Specialization -/

section CantorRemark

/-- The `3`-sided unfair die distribution `p = (1/2, 0, 1/2)` generating the Cantor distribution. -/
noncomputable def cantorPMF : PMF (Fin 3) :=
  pmfOfWeights ![1 / 2, 0, 1 / 2] (fun j ↦ by fin_cases j <;> norm_num) (by
    simp [Fin.sum_univ_three]; norm_num)

/-- Definitional expansion of `cantorPMF`. -/
theorem cantorPMF_def :
    cantorPMF = pmfOfWeights ![1 / 2, 0, 1 / 2] (fun j ↦ by fin_cases j <;> norm_num) (by
      simp [Fin.sum_univ_three]; norm_num) :=
  (rfl)

/-- Real weight of `cantorPMF` at face `0`. -/
@[simp]
theorem toReal_cantorPMF_zero : (cantorPMF 0).toReal = 1 / 2 := by
  rw [cantorPMF_def, toReal_pmfOfWeights]; rfl

/-- Real weight of `cantorPMF` at face `1`. -/
theorem toReal_cantorPMF_one : (cantorPMF 1).toReal = 0 := by
  rw [cantorPMF_def, toReal_pmfOfWeights]; rfl

/-- Real weight of `cantorPMF` at face `2`. -/
@[simp]
theorem toReal_cantorPMF_two : (cantorPMF 2).toReal = 1 / 2 := by
  rw [cantorPMF_def, toReal_pmfOfWeights]; rfl

/-- `cantorPMF` assigns zero probability to face `1`. -/
@[simp]
theorem cantorPMF_one : cantorPMF 1 = 0 := by
  rw [cantorPMF_def, pmfOfWeights_apply]; simp

/-- `cantorPMF` satisfies `HasSubunitWeights`. -/
theorem hasSubunitWeights_cantorPMF : HasSubunitWeights cantorPMF :=
  (hasSubunitWeights_iff cantorPMF).mpr fun j ↦ by fin_cases j <;> simp <;> norm_num

/-- `cantorPMF` is an unfair `3`-sided die. -/
theorem isUnfairDie_cantorPMF : IsUnfairDie cantorPMF :=
  (isUnfairDie_iff cantorPMF).mpr ⟨1, by norm_num⟩

/-- Three-piece recursion satisfied by `dieCdf cantorPMF` on `[0, 1]`. -/
theorem dieCdf_cantorPMF_recursion :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 3), dieCdf cantorPMF x = (1 / 2) * dieCdf cantorPMF (3 * x)) ∧
      (∀ x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), dieCdf cantorPMF x = 1 / 2) ∧
      (∀ x ∈ Set.Icc (2 / 3 : ℝ) 1,
        dieCdf cantorPMF x = 1 / 2 + (1 / 2) * dieCdf cantorPMF (3 * x - 2)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := dieCdf_recursion (by norm_num : 0 < 3) cantorPMF (0 : Fin 3) (by simpa using hx)
    have hfilt : Finset.univ.filter (· < (0 : Fin 3)) = ∅ := by decide
    rw [hfilt] at h; simpa using h
  · have h := dieCdf_recursion (by norm_num : 0 < 3) cantorPMF (1 : Fin 3) (by
      simpa [show ((1 : Fin 3) : ℝ) = 1 by simp, show ((1 : ℝ) + 1) / 3 = 2 / 3 by norm_num]
        using hx)
    have hfilt : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [hfilt] at h; simpa using h
  · have h := dieCdf_recursion (by norm_num : 0 < 3) cantorPMF (2 : Fin 3) (by
      simpa [show ((2 : Fin 3) : ℝ) = 2 by simp, show ((2 : ℝ) + 1) / 3 = 1 by norm_num] using hx)
    have hfilt : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    rw [hfilt] at h; simpa using h

private lemma dieCdf_cantorPMF_ternary (s : ℕ → Bool) :
    dieCdf cantorPMF (cantorSetEquivNatToBool.symm s : ℝ) =
      Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0 := by
  have hval : ∀ u : ℕ → Bool,
      (cantorSetEquivNatToBool.symm u : ℝ) =
        Real.ofDigits (fun i ↦ cond (u i) (2 : Fin 3) 0) := fun _ ↦ rfl
  have hbound : ∀ n : ℕ, ∀ t : ℕ → Bool,
      |dieCdf cantorPMF (cantorSetEquivNatToBool.symm t : ℝ) -
        Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0)| ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      intro t; rw [pow_zero, abs_le]
      exact ⟨by linarith [dieCdf_nonneg cantorPMF (cantorSetEquivNatToBool.symm t : ℝ),
          Real.ofDigits_le_one (fun i ↦ cond (t i) (1 : Fin 2) 0)],
        by linarith [dieCdf_le_one cantorPMF (cantorSetEquivNatToBool.symm t : ℝ),
          Real.ofDigits_nonneg (fun i ↦ cond (t i) (1 : Fin 2) 0)]⟩
    | succ n ih =>
      intro t
      let t' : ℕ → Bool := fun i ↦ t (i + 1)
      have h3 := Real.mul_ofDigits_eq_add_ofDigits_shift (fun i ↦ cond (t i) (2 : Fin 3) 0)
      have h2 := Real.mul_ofDigits_eq_add_ofDigits_shift (fun i ↦ cond (t i) (1 : Fin 2) 0)
      have hmem_t' := cantorSet_subset_unitInterval (cantorSetEquivNatToBool.symm t').2
      cases ht0 : t 0
      · have h3eq : (3 : ℝ) * (cantorSetEquivNatToBool.symm t : ℝ) =
            (cantorSetEquivNatToBool.symm t' : ℝ) := by
          rw [hval t, hval t']
          simpa [t', ht0] using h3
        have h2eq : Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) =
            (1 / 2 : ℝ) * Real.ofDigits (fun i ↦ cond (t' i) (1 : Fin 2) 0) := by
          linarith [show (2 : ℝ) * Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) =
            Real.ofDigits (fun i ↦ cond (t' i) (1 : Fin 2) 0) by simpa [t', ht0] using h2]
        have hrec := dieCdf_cantorPMF_recursion.1 (cantorSetEquivNatToBool.symm t : ℝ)
          ⟨by linarith [hmem_t'.1], by linarith [hmem_t'.2]⟩
        rw [hrec, h3eq, h2eq, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          pow_succ']
        exact mul_le_mul_of_nonneg_left (ih t') (by norm_num)
      · have h3eq : (3 : ℝ) * (cantorSetEquivNatToBool.symm t : ℝ) - 2 =
            (cantorSetEquivNatToBool.symm t' : ℝ) := by
          have h3' : (3 : ℝ) * (cantorSetEquivNatToBool.symm t : ℝ) =
              2 + (cantorSetEquivNatToBool.symm t' : ℝ) := by
            rw [hval t, hval t']
            simpa [t', ht0] using h3
          linarith
        have h2eq : Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) =
            1 / 2 + (1 / 2 : ℝ) * Real.ofDigits (fun i ↦ cond (t' i) (1 : Fin 2) 0) := by
          linarith [show (2 : ℝ) * Real.ofDigits (fun i ↦ cond (t i) (1 : Fin 2) 0) =
            1 + Real.ofDigits (fun i ↦ cond (t' i) (1 : Fin 2) 0) by simpa [t', ht0] using h2]
        have hrec := dieCdf_cantorPMF_recursion.2.2 (cantorSetEquivNatToBool.symm t : ℝ)
          ⟨by linarith [hmem_t'.1], by linarith [hmem_t'.2]⟩
        rw [hrec, h3eq, h2eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left (ih t') (by norm_num)
  have h0 : |dieCdf cantorPMF (cantorSetEquivNatToBool.symm s : ℝ) -
      Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0)| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) fun n ↦ hbound n s
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

private lemma dieMeasure_cantorPMF_compl_cantorSet : dieMeasure cantorPMF cantorSetᶜ = 0 := by
  rw [dieMeasure_def, Measure.map_apply measurable_ofDigits isClosed_cantorSet.measurableSet.compl]
  have hsub : (Real.ofDigits (b := 3)) ⁻¹' cantorSetᶜ ⊆ ⋃ i : ℕ, {ω : ℕ → Fin 3 | ω i = 1} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    exact hω (ofDigits_zero_two_sequence_mem_cantorSet hnot)
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hmap : (dieSpaceMeasure cantorPMF).map (fun ω : ℕ → Fin 3 ↦ ω i) = cantorPMF.toMeasure := by
    rw [dieSpaceMeasure_def]
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ cantorPMF.toMeasure) i
  have h1 := congrArg (fun ν : Measure (Fin 3) ↦ ν ({1} : Set (Fin 3))) hmap
  rwa [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1),
    PMF.toMeasure_apply_singleton cantorPMF 1 (measurableSet_singleton 1), cantorPMF_one] at h1

/-- The CDF of the `3`-sided unfair die `(1/2, 0, 1/2)` equals the canonical Cantor function
`TauCeti.cantorFunction`. -/
theorem dieCdf_cantorPMF_eq_cantorFunction : dieCdf cantorPMF = TauCeti.cantorFunction := by
  funext x
  by_cases hx0 : x < 0
  · rw [dieCdf_of_lt_zero cantorPMF hx0, TauCeti.cantorFunction_of_nonpos hx0.le]
  · let A : Set ℝ := cantorSet ∩ Set.Iic x
    have hA_bdd : BddAbove A := ⟨x, fun _ hy ↦ hy.2⟩
    let m : ℝ := sSup A
    have hm_mem : m ∈ A :=
      (isClosed_cantorSet.inter isClosed_Iic).csSup_mem
        ⟨0, zero_mem_cantorSet, not_lt.mp hx0⟩ hA_bdd
    have hIoc_sub : Set.Ioc m x ⊆ cantorSetᶜ :=
      fun y hy hcy ↦ hy.1.not_ge (le_csSup hA_bdd ⟨hcy, hy.2⟩)
    have hIoc_zero : dieMeasure cantorPMF (Set.Ioc m x) = 0 :=
      measure_mono_null hIoc_sub dieMeasure_cantorPMF_compl_cantorSet
    have hcdf_eq_m : dieCdf cantorPMF x = dieCdf cantorPMF m := by
      rw [dieMeasure_Ioc, ENNReal.ofReal_eq_zero] at hIoc_zero
      exact le_antisymm (by linarith) (monotone_dieCdf cantorPMF hm_mem.2)
    have hcf_eq_m : TauCeti.cantorFunction x = TauCeti.cantorFunction m := by
      refine le_antisymm ?_ (TauCeti.monotone_cantorFunction hm_mem.2)
      rw [TauCeti.cantorFunction_eq_sSup]
      refine Real.sSup_le ?_ (TauCeti.cantorFunction_nonneg m)
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [← TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]
      exact TauCeti.monotone_cantorFunction
        (le_csSup hA_bdd ⟨(cantorSetEquivNatToBool.symm s).2, hs⟩)
    rw [hcdf_eq_m, hcf_eq_m]
    let s := cantorSetEquivNatToBool ⟨m, hm_mem.1⟩
    have hm_eq : m = (cantorSetEquivNatToBool.symm s : ℝ) := by simp [s]
    rw [hm_eq, dieCdf_cantorPMF_ternary s, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]

/-- The induced probability measure `dieMeasure cantorPMF` equals the Cantor–Lebesgue Stieltjes
measure `TauCeti.cantorStieltjesFunction.measure`. -/
theorem dieMeasure_cantorPMF_eq_cantorStieltjes :
    dieMeasure cantorPMF = TauCeti.cantorStieltjesFunction.measure := by
  rw [← measure_toStieltjesFunction_dieCdf cantorPMF]
  congr 1
  ext x
  rw [ProbabilityTheory.IsCdf.coe_toStieltjesFunction, TauCeti.coe_cantorStieltjesFunction,
    dieCdf_cantorPMF_eq_cantorFunction]

end CantorRemark

end Papers.arxiv_2309_07366
