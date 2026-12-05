module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2301_08180.Defs
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.LargeDeviations.Contraction

import PaperLib.Probability.LargeDeviations.Basic
import PaperLib.Probability.LargeDeviations.InverseContraction
import PaperLib.Probability.LargeDeviations.Sanov
import Papers.arxiv_2301_08180.ExcessAndRemark
import Papers.arxiv_2301_08180.IBRateEquivalence
import Papers.arxiv_2301_08180.LocalLDP
import Papers.arxiv_2301_08180.StirlingRates
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Multinomial.Poisson
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Global-Rule Large Deviation Principles `(G, IB)` and `(G, MC)`

Radon–Nikodym comparisons against i.i.d. Poisson count vectors, formal counterexample and sharp
Poisson repair for `\eqref{SGI}`, the finite-`N` identity `\eqref{distidentMCG}`, attempt-count
LDPs `J_L` (`\eqref{624}`) and `J_G` (`\eqref{619}`), the global-rule LDPs `Theorem 1.1 (G)`
and `Theorem 1.7 (G)` for both `0 < p < 1` and `p = 1`, and `Remarks 1.2 & 1.9 (G)` contractions,
from Wolfgang König and Charles Kwofie, *The throughput in multi-channel (slotted) ALOHA: large
deviations and analysis of bad events* (`arXiv:2301.08180v1`,
`main.tex`). All results are proved under standard Lean axioms.

## Source correspondence & errata

- `main.tex`, `§1.4.1`, `§2.2` (`\eqref{SGI}`, `\eqref{619}`,
  `\eqref{624}`), and `§2.5` (`\eqref{distidentMCG}`).
- At `main.tex:373` (`Remark 1.4`) and `main.tex:608–615` (`\eqref{SGI}`), the source claims
  that given `A_N = a`, `(S_N, R_N)` has the same conditional distribution under `(G, IB)` and
  `(L, IB)`. In fact, conditional on `A_N = a`, slot attempt counts under `(G, IB)` are multinomial
  whereas under `(L, IB)` they are multivariate hypergeometric with capacity `⌊b N⌋₊`; at
  `b = 1, p = 1 / 2, N = 2, κ = 1, a = 2, s = 2, r = 2`, the conditional probabilities are
  `1 / 2` and `2 / 3`. The sharp repair replaces `(L, IB)` by i.i.d. `Poi(b p)` slot attempts. -/

public section
noncomputable section
open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory
namespace Papers.arxiv_2301_08180

/-! ### 1. Finite-`N` Radon–Nikodym bridges, `\eqref{SGI}` erratum, and `\eqref{distidentMCG}` -/

section RadonNikodym

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S E : Set Ω} (hS : MeasurableSet S) : (P[|S]).real E = P.real (S ∩ E) / P.real S := by
  rw [Measure.real_def, Measure.real_def, Measure.real_def, ProbabilityTheory.cond_apply hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

private lemma multinomialMeasure_inter_sum_eq {ι : Type*} [Fintype ι] (k : ℕ)
    (s : Convexity.StdSimplex ℝ≥0 ι) (a : ℕ) (E : Set (ι → ℕ)) :
    multinomialMeasure k s ({z : ι → ℕ | ∑ i, z i = a} ∩ E) =
      if k = a then multinomialMeasure a s E else 0 := by
  have _ := isProbabilityMeasure_multinomialMeasure k s
  have hcompl : multinomialMeasure k s {z : ι → ℕ | ∑ i, z i = k}ᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := multinomialMeasure k s)
      (s := {z : ι → ℕ | ∑ i, z i = k}) .of_discrete
    rw [measure_univ, multinomialMeasure_sum_eq] at h1
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
      (by simpa using h1.le))
  by_cases hka : k = a
  · subst hka; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hsub : E ⊆ ({z : ι → ℕ | ∑ i, z i = k} ∩ E) ∪ {z : ι → ℕ | ∑ i, z i = k}ᶜ :=
      fun z hz ↦ (em (∑ i, z i = k)).imp (fun h ↦ ⟨h, hz⟩) id
    exact le_antisymm (measure_mono Set.inter_subset_right)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero])))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hka]
    exact measure_mono_null (fun z hz ↦ show z ∈ {z | ∑ i, z i = k}ᶜ from
      fun hk ↦ hka (hk.symm.trans hz.1)) hcompl

private lemma bind_multinomial_inter_sum_eq {ι : Type*} [Fintype ι] (m : ℕ) (q : unitInterval)
    (s : Convexity.StdSimplex ℝ≥0 ι) (a : ℕ) (E : Set (ι → ℕ)) :
    ((binomial m q).bind fun k ↦ multinomialMeasure k s) ({z : ι → ℕ | ∑ i, z i = a} ∩ E) =
      binomial m q {a} * multinomialMeasure a s E := by
  rw [Measure.bind_apply .of_discrete .of_discrete, lintegral_countable']
  simp_rw [multinomialMeasure_inter_sum_eq, ite_mul, zero_mul]
  rw [tsum_eq_single a (fun k hka ↦ by simp [hka])]; simp [mul_comm]

private lemma pi_poisson_inter_sum_eq {ι : Type*} [Fintype ι] (r : ℝ≥0)
    (s : Convexity.StdSimplex ℝ≥0 ι) (a : ℕ) (E : Set (ι → ℕ)) :
    (Measure.pi fun i : ι ↦ poissonMeasure (r * s.weights i)) ({z : ι → ℕ | ∑ i, z i = a} ∩ E) =
      poissonMeasure r {a} * multinomialMeasure a s E := by
  have h := congrArg (fun μ : Measure (ι → ℕ) ↦ μ E)
    (TauCeti.Probability.restrict_pi_poissonMeasure_mul_weights r s a)
  rw [Measure.restrict_apply .of_discrete, Set.inter_comm] at h; simpa using h

private lemma hasLaw_bind_multinomial_inter_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → ι → ℕ} {m : ℕ} {q : unitInterval} {s : Convexity.StdSimplex ℝ≥0 ι}
    (hX : HasLaw X ((binomial m q).bind fun k ↦ multinomialMeasure k s) P)
    {r : ℝ≥0} (hr : 0 < r) (a : ℕ) (E : Set (ι → ℕ)) :
    P.real (X ⁻¹' ({z : ι → ℕ | ∑ i, z i = a} ∩ E)) =
      ((binomial m q).real {a} / (poissonMeasure r).real {a}) *
        (Measure.pi fun i : ι ↦ poissonMeasure (r * s.weights i)).real
          ({z : ι → ℕ | ∑ i, z i = a} ∩ E) := by
  have _ : IsProbabilityMeasure (Measure.pi fun i : ι ↦ poissonMeasure (r * s.weights i)) :=
    inferInstance
  have hL : P.real (X ⁻¹' ({z : ι → ℕ | ∑ i, z i = a} ∩ E)) =
      (binomial m q).real {a} * (multinomialMeasure a s).real E := by
    rw [Measure.real_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable .of_discrete,
      hX.map_eq, bind_multinomial_inter_sum_eq, ENNReal.toReal_mul]; rfl
  have hR : (Measure.pi fun i : ι ↦ poissonMeasure (r * s.weights i)).real
      ({z : ι → ℕ | ∑ i, z i = a} ∩ E) =
      (poissonMeasure r).real {a} * (multinomialMeasure a s).real E := by
    rw [Measure.real_def, pi_poisson_inter_sum_eq, ENNReal.toReal_mul]; rfl
  have hpoi : 0 < (poissonMeasure r).real {a} := poissonMeasure_real_singleton_pos a hr
  rw [hL, hR]; field_simp [hpoi.ne']

private lemma hasLaw_bind_multinomial_cond_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : Ω → ι → ℕ} {m : ℕ} {q : unitInterval} {s : Convexity.StdSimplex ℝ≥0 ι}
    (hXm : Measurable X) (hX : HasLaw X ((binomial m q).bind fun k ↦ multinomialMeasure k s) P)
    {r : ℝ≥0} (hr : 0 < r) {a : ℕ} (ha : binomial m q {a} ≠ 0) :
    (P[|X ⁻¹' {z : ι → ℕ | ∑ i, z i = a}]).map X =
      (Measure.pi fun i : ι ↦ poissonMeasure (r * s.weights i))[|{z : ι → ℕ | ∑ i, z i = a}] := by
  have _ := isProbabilityMeasure_multinomialMeasure a s
  rw [TauCeti.Probability.cond_pi_poissonMeasure_mul_weights_of_pos hr s a]
  refine Measure.ext fun E _ ↦ ?_
  rw [Measure.map_apply hXm .of_discrete, ProbabilityTheory.cond_apply (hXm .of_discrete),
    ← Set.preimage_inter, ← Measure.map_apply hXm .of_discrete,
    ← Measure.map_apply hXm .of_discrete, hX.map_eq, bind_multinomial_inter_sum_eq,
    show ((binomial m q).bind fun k ↦ multinomialMeasure k s) {z : ι → ℕ | ∑ i, z i = a} =
      binomial m q {a} by simpa using bind_multinomial_inter_sum_eq m q s a Set.univ,
    ← mul_assoc, ENNReal.inv_mul_cancel ha (measure_ne_top _ _), one_mul]

private lemma pi_poisson_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₂ ≃ ι₁) (r : ℝ≥0) :
    (Measure.pi fun _ : ι₁ ↦ poissonMeasure r).map (fun z j ↦ z (e j)) =
      Measure.pi fun _ : ι₂ ↦ poissonMeasure r :=
  ((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp e.injective).hasLaw_pi (fun j ↦
    (measurePreserving_eval (fun _ : ι₁ ↦ poissonMeasure r) (e j)).hasLaw) |>.map_eq

/-- Scaling of uniform slot weights by `b p N` recovers `b p`. -/
theorem alohaUniformSimplex_scale_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {N : ℕ}
    (hN : 1 ≤ N) (j' : Fin (max N 1)) :
    Real.toNNReal (b * p * (N : ℝ)) * (alohaUniformSimplex N).weights j' =
      Real.toNNReal (b * p) := by
  ext; rw [NNReal.coe_mul, alohaUniformSimplex_weights_apply, NNReal.coe_inv, NNReal.coe_natCast,
    Nat.max_eq_left hN, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; field_simp

private lemma globalIB_slotCounts_eq_univ {b : ℝ} {N : ℕ} (hN : 1 ≤ N) (κ : ℕ)
    (ω : AlohaGlobalIBConfig b N) :
    alohaGlobalIBAttempts ω = (∑ j' : Fin (max N 1),
      (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card) ∧
      alohaGlobalIBDelivered κ ω = (∑ j' : Fin (max N 1),
        let c := (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
        if c ≤ κ then c else 0) ∧
      alohaGlobalIBSuccessSlots κ ω = (∑ j' : Fin (max N 1),
        let c := (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
        if c ≤ κ then 1 else 0) := by
  let e : Fin N ≃ Fin (max N 1) := (Fin.castOrderIso (Nat.max_eq_left hN)).symm.toEquiv
  have hslot : ∀ j : Fin N, alohaGlobalIBSlotAttempts ω j =
      (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = e j).card := fun j ↦ by
    simp [alohaGlobalIBSlotAttempts_def, show Fin.castLE (Nat.le_max_left N 1) j = e j from rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [alohaGlobalIBAttempts_def]; simp_rw [hslot]
    exact Equiv.sum_comp e fun j' ↦
      (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
  · rw [alohaGlobalIBDelivered_def]; simp_rw [alohaGlobalIBSlotDelivered_def, hslot]
    exact Equiv.sum_comp e fun j' ↦
      let c := (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
      if c ≤ κ then c else 0
  · rw [alohaGlobalIBSuccessSlots_def]; simp_rw [alohaGlobalIBSlotSuccess_def, hslot]
    exact Equiv.sum_comp e fun j' ↦
      let c := (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
      if c ≤ κ then 1 else 0

/-- Sharp Poisson repair of `\eqref{SGI}` (`§2.2`): conditional on `A_N = a`, the pair
`(S_N, R_N)` under `alohaGlobalIBMeasure b p N` has the exact same law as under `N` i.i.d.
`Poi(b p)` slot attempts conditioned on total attempts `∑ j, Z_j = a`. -/
theorem alohaGlobalIBMeasure_cond_eq_pi_poissonMeasure {b p : ℝ} (hb : 0 < b) (hp : 0 < p)
    {κ N : ℕ} (hN : 1 ≤ N) {a : ℕ}
    (ha : binomial (alohaParticipants b N) (alohaGlobalProb p) {a} ≠ 0) :
    ((alohaGlobalIBMeasure b p N)[|{ω | alohaGlobalIBAttempts ω = a}]).map
        (fun ω ↦ (alohaGlobalIBDelivered κ ω, alohaGlobalIBSuccessSlots κ ω)) =
      (ProbabilityTheory.cond (Measure.pi fun _ : Fin N ↦ poissonMeasure (Real.toNNReal (b * p)))
          {z : Fin N → ℕ | ∑ j, z j = a}).map
        (fun z : Fin N → ℕ ↦
          (∑ j, if z j ≤ κ then z j else 0, ∑ j, if z j ≤ κ then 1 else 0)) := by
  let X : AlohaGlobalIBConfig b N → Fin (max N 1) → ℕ :=
    fun ω j' ↦ (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
  let e : Fin (max N 1) ≃ Fin N := (Fin.castOrderIso (Nat.max_eq_left hN)).toEquiv
  let f : (Fin (max N 1) → ℕ) → ℕ × ℕ :=
    fun z ↦ (∑ j', if z j' ≤ κ then z j' else 0, ∑ j', if z j' ≤ κ then 1 else 0)
  have hcond := hasLaw_bind_multinomial_cond_eq (measurable_of_finite X)
    (hasLaw_alohaGlobalIBSlotCounts b p N)
    (r := Real.toNNReal (b * p * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity)) ha
  have hset_L : {ω : AlohaGlobalIBConfig b N | alohaGlobalIBAttempts ω = a} =
      X ⁻¹' {z : Fin (max N 1) → ℕ | ∑ j', z j' = a} := by
    ext ω; simp [(globalIB_slotCounts_eq_univ hN κ ω).1, X]
  have hfn_L : (fun ω : AlohaGlobalIBConfig b N ↦
      (alohaGlobalIBDelivered κ ω, alohaGlobalIBSuccessSlots κ ω)) = f ∘ X := by
    funext ω; simp [(globalIB_slotCounts_eq_univ hN κ ω).2.1,
      (globalIB_slotCounts_eq_univ hN κ ω).2.2, f, X]
  rw [hset_L, hfn_L, ← Measure.map_map .of_discrete .of_discrete, hcond]
  simp_rw [alohaUniformSimplex_scale_eq hb hp hN]
  let g : (Fin N → ℕ) → Fin (max N 1) → ℕ := fun z j' ↦ z (e j')
  let P₀ := Measure.pi fun _ : Fin N ↦ poissonMeasure (Real.toNNReal (b * p))
  have hcond_R : (P₀.map g)[|{z : Fin (max N 1) → ℕ | ∑ j', z j' = a}] =
      (P₀[|{z : Fin N → ℕ | ∑ j, z j = a}]).map g := by
    refine Measure.ext fun E _ ↦ ?_
    have hpre : g ⁻¹' {z : Fin (max N 1) → ℕ | ∑ j', z j' = a} = {z | ∑ j, z j = a} := by
      ext z; simp [g, Equiv.sum_comp e z]
    rw [Measure.map_apply .of_discrete .of_discrete, ProbabilityTheory.cond_apply .of_discrete,
      ProbabilityTheory.cond_apply .of_discrete, Measure.map_apply .of_discrete .of_discrete,
      Measure.map_apply .of_discrete .of_discrete, Set.preimage_inter, hpre]
  rw [← pi_poisson_reindex e (Real.toNNReal (b * p)), hcond_R,
    Measure.map_map .of_discrete .of_discrete]
  congr 1; funext z
  exact Prod.ext (Equiv.sum_comp e fun j ↦ if z j ≤ κ then z j else 0)
    (Equiv.sum_comp e fun j ↦ if z j ≤ κ then 1 else 0)

/-- Sharp Poisson repair of `\eqref{SGI}` (`§2.2`): exact finite-`N` Radon–Nikodym identity
relating `(G, IB)` joint counts to i.i.d. `Poi(b p)` slot attempts. -/
theorem alohaGlobalIBMeasure_count_eq_bin_div_poisson_mul_pi_poisson {b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) {κ N : ℕ} (hN : 1 ≤ N) (a s r : ℕ) :
    (alohaGlobalIBMeasure b p N).real
        {ω | alohaGlobalIBAttempts ω = a ∧ alohaGlobalIBDelivered κ ω = s ∧
          alohaGlobalIBSuccessSlots κ ω = r} =
      ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
      (Measure.pi fun _ : Fin N ↦ poissonMeasure (Real.toNNReal (b * p))).real
        {z : Fin N → ℕ | ∑ j, z j = a ∧ (∑ j, if z j ≤ κ then z j else 0) = s ∧
          (∑ j, if z j ≤ κ then 1 else 0) = r} := by
  let X : AlohaGlobalIBConfig b N → Fin (max N 1) → ℕ :=
    fun ω j' ↦ (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j').card
  let E : Set (Fin (max N 1) → ℕ) :=
    {z | (∑ j', if z j' ≤ κ then z j' else 0) = s ∧ (∑ j', if z j' ≤ κ then 1 else 0) = r}
  have hpre : {ω : AlohaGlobalIBConfig b N | alohaGlobalIBAttempts ω = a ∧
      alohaGlobalIBDelivered κ ω = s ∧ alohaGlobalIBSuccessSlots κ ω = r} =
      X ⁻¹' ({z : Fin (max N 1) → ℕ | ∑ j', z j' = a} ∩ E) := by
    ext ω; have hsc := globalIB_slotCounts_eq_univ hN κ ω
    change _ ↔ X ω ∈ {z | ∑ j', z j' = a} ∧ X ω ∈ E
    simp only [Set.mem_ofPred_eq, E, X] at *; rw [hsc.1, hsc.2.1, hsc.2.2]
  have hRN := hasLaw_bind_multinomial_inter_eq (hasLaw_alohaGlobalIBSlotCounts b p N)
    (r := Real.toNNReal (b * p * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity)) a E
  rw [← hpre] at hRN; simp_rw [alohaUniformSimplex_scale_eq hb hp hN] at hRN; rw [hRN]
  congr 1
  let e : Fin (max N 1) ≃ Fin N := (Fin.castOrderIso (Nat.max_eq_left hN)).toEquiv
  rw [← pi_poisson_reindex e (Real.toNNReal (b * p)), Measure.real_def,
    Measure.map_apply .of_discrete .of_discrete]
  congr 1; congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
  change (∑ j', z (e j') = a ∧ _ ∧ _) ↔ _
  rw [Equiv.sum_comp e z, Equiv.sum_comp e (fun j ↦ if z j ≤ κ then z j else 0),
    Equiv.sum_comp e (fun j ↦ if z j ≤ κ then 1 else 0)]

private lemma convolutionPower_binomial (m N : ℕ) (q : unitInterval) :
    (binomial m q).convolutionPower N = binomial (N * m) q := by
  induction N with
  | zero => simp [binomial_zero]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, binomial_conv_binomial, Nat.succ_mul, add_comm]

private lemma hasLaw_alohaLocalIBAttempts (b p : ℝ) (N : ℕ) :
    HasLaw (alohaLocalIBAttempts (b := b) (N := N))
      (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N))
      (alohaLocalIBMeasure b p N) := by
  have hsum := (iIndepFun_alohaLocalIBSlotAttempts b p N).hasLaw_sum_convolutionPower
    (hasLaw_alohaLocalIBSlotAttempts b p N)
  rw [Fintype.card_fin, convolutionPower_binomial] at hsum
  convert hsum using 1; funext ω; simp [alohaLocalIBAttempts_def]

private lemma fin2_counts_eq_one_iff (z : Fin 2 → ℕ) :
    ((∑ j, if z j ≤ 1 then z j else 0) = 2 ∧ (∑ j, if z j ≤ 1 then 1 else 0) = 2 ∧
      ∑ j, z j = 2) ↔ z = fun _ ↦ 1 := by
  constructor
  · rintro ⟨hs, hr, ha⟩; ext j; rw [Fin.sum_univ_two] at ha hs hr
    by_cases h0 : z 0 ≤ 1 <;> by_cases h1 : z 1 ≤ 1 <;>
      simp only [h0, h1, ↓reduceIte] at hs hr <;> fin_cases j <;> dsimp <;> omega
  · rintro rfl; simp

/-- Explicit counterexample to the claimed conditional equality between `(G, IB)` and `(L, IB)`
at `main.tex:373` (`Remark 1.4`) and `main.tex:608–613` (`§2.2`): at `b = 1, p = 1 / 2, N = 2,
κ = 1, a = 2, s = 2, r = 2`, the conditional probabilities are `1 / 2` and `2 / 3` respectively. -/
theorem not_cond_alohaGlobalIBMeasure_eq_alohaLocalIBMeasure :
    ∃ (b p : ℝ) (κ N a s r : ℕ), 0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧ 1 ≤ N ∧
      0 < (alohaGlobalIBMeasure b p N).real {ω | alohaGlobalIBAttempts ω = a} ∧
      0 < (alohaLocalIBMeasure b p N).real {ω | alohaLocalIBAttempts ω = a} ∧
      ((alohaGlobalIBMeasure b p N)[|{ω | alohaGlobalIBAttempts ω = a}]).real
        {ω | alohaGlobalIBDelivered κ ω = s ∧ alohaGlobalIBSuccessSlots κ ω = r} ≠
      ((alohaLocalIBMeasure b p N)[|{ω | alohaLocalIBAttempts ω = a}]).real
        {ω | alohaLocalIBDelivered κ ω = s ∧ alohaLocalIBSuccessSlots κ ω = r} := by
  have hm : alohaParticipants 1 2 = 2 := by simpa using alohaParticipants_natCast 1 2
  have hG_den :
      (alohaGlobalIBMeasure 1 (1 / 2) 2).real {ω | alohaGlobalIBAttempts ω = 2} = 1 / 4 := by
    rw [Measure.real_def, show {ω : AlohaGlobalIBConfig 1 2 | alohaGlobalIBAttempts ω = 2} =
      alohaGlobalIBAttempts ⁻¹' {2} from rfl, ← Measure.map_apply_of_aemeasurable
        (hasLaw_alohaGlobalIBAttempts 1 (1 / 2) (by omega)).aemeasurable .of_discrete,
      (hasLaw_alohaGlobalIBAttempts 1 (1 / 2) (by omega)).map_eq, ← Measure.real_def, hm,
      binomial_real_singleton, coe_alohaGlobalProb_of_mem (by norm_num) (by norm_num)]
    norm_num [Nat.choose]
  have hL_den :
      (alohaLocalIBMeasure 1 (1 / 2) 2).real {ω | alohaLocalIBAttempts ω = 2} = 27 / 128 := by
    rw [Measure.real_def, show {ω : AlohaLocalIBConfig 1 2 | alohaLocalIBAttempts ω = 2} =
      alohaLocalIBAttempts ⁻¹' {2} from rfl, ← Measure.map_apply_of_aemeasurable
        (hasLaw_alohaLocalIBAttempts 1 (1 / 2) 2).aemeasurable .of_discrete,
      (hasLaw_alohaLocalIBAttempts 1 (1 / 2) 2).map_eq, ← Measure.real_def, hm,
      binomial_real_singleton, coe_alohaLocalSlotProb_of_mem (by norm_num) (by norm_num)]
    norm_num [Nat.choose]
  refine ⟨1, 1 / 2, 1, 2, 2, 2, 2, one_pos, by norm_num, by norm_num, le_rfl, by omega,
    by rw [hG_den]; norm_num, by rw [hL_den]; norm_num, ?_⟩
  have hG_num : (alohaGlobalIBMeasure 1 (1 / 2) 2).real
      {ω | alohaGlobalIBDelivered 1 ω = 2 ∧ alohaGlobalIBSuccessSlots 1 ω = 2 ∧
        alohaGlobalIBAttempts ω = 2} = 1 / 8 := by
    let X : AlohaGlobalIBConfig 1 2 → Fin (max 2 1) → ℕ :=
      fun ω j ↦ (Finset.univ.filter fun i ↦ (ω i).1 = true ∧ (ω i).2 = j).card
    have hset : {ω : AlohaGlobalIBConfig 1 2 | alohaGlobalIBDelivered 1 ω = 2 ∧
        alohaGlobalIBSuccessSlots 1 ω = 2 ∧ alohaGlobalIBAttempts ω = 2} =
        X ⁻¹' ({z : Fin (max 2 1) → ℕ | ∑ j, z j = 2} ∩ {fun _ ↦ 1}) := by
      ext ω; have hsc := globalIB_slotCounts_eq_univ (b := 1) (N := 2) (by omega) 1 ω
      dsimp only at hsc; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_singleton_iff]
      change (alohaGlobalIBDelivered 1 ω = 2 ∧ alohaGlobalIBSuccessSlots 1 ω = 2 ∧
        alohaGlobalIBAttempts ω = 2) ↔ (∑ j, X ω j = 2) ∧ X ω = fun _ ↦ 1
      rw [hsc.1, hsc.2.1, hsc.2.2, show ((∑ j, if X ω j ≤ 1 then X ω j else 0) = 2 ∧
          (∑ j, if X ω j ≤ 1 then 1 else 0) = 2 ∧ ∑ j, X ω j = 2) ↔ X ω = fun _ ↦ 1 from
        fin2_counts_eq_one_iff (X ω)]
      exact ⟨fun h ↦ ⟨by simp [h], h⟩, fun h ↦ h.2⟩
    rw [hset, Measure.real_def, ← Measure.map_apply_of_aemeasurable
        (hasLaw_alohaGlobalIBSlotCounts 1 (1 / 2) 2).aemeasurable .of_discrete,
      (hasLaw_alohaGlobalIBSlotCounts 1 (1 / 2) 2).map_eq, bind_multinomial_inter_sum_eq,
      ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, hm, binomial_real_singleton,
      multinomialMeasure_real_singleton, coe_alohaGlobalProb_of_mem (by norm_num) (by norm_num)]
    simp only [alohaUniformSimplex_weights_apply, Nat.max_eq_left (by omega : 1 ≤ 2),
      NNReal.coe_inv, NNReal.coe_natCast, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      mul_one, pow_one]
    norm_num [Nat.choose]
  have hL_num : (alohaLocalIBMeasure 1 (1 / 2) 2).real
      {ω | alohaLocalIBDelivered 1 ω = 2 ∧ alohaLocalIBSuccessSlots 1 ω = 2 ∧
        alohaLocalIBAttempts ω = 2} = 9 / 64 := by
    let X : AlohaLocalIBConfig 1 2 → Fin 2 → ℕ := fun ω j ↦ alohaLocalIBSlotAttempts ω j
    have hX_law := (iIndepFun_alohaLocalIBSlotAttempts 1 (1 / 2) 2).hasLaw_pi
      (hasLaw_alohaLocalIBSlotAttempts 1 (1 / 2) 2)
    have hset : {ω : AlohaLocalIBConfig 1 2 | alohaLocalIBDelivered 1 ω = 2 ∧
        alohaLocalIBSuccessSlots 1 ω = 2 ∧ alohaLocalIBAttempts ω = 2} = X ⁻¹' {fun _ ↦ 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        alohaLocalIBDelivered_def, alohaLocalIBSuccessSlots_def, alohaLocalIBAttempts_def,
        alohaLocalIBSlotDelivered_def, alohaLocalIBSlotSuccess_def]
      exact fin2_counts_eq_one_iff (X ω)
    rw [hset, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hX_law.aemeasurable .of_discrete,
      hX_law.map_eq, Measure.pi_singleton, Fin.prod_univ_two, ENNReal.toReal_mul,
      ← Measure.real_def, hm, binomial_real_singleton,
      coe_alohaLocalSlotProb_of_mem (by norm_num) (by norm_num)]
    norm_num [Nat.choose]
  have hG_eq : {ω : AlohaGlobalIBConfig 1 2 | alohaGlobalIBAttempts ω = 2} ∩
      {ω | alohaGlobalIBDelivered 1 ω = 2 ∧ alohaGlobalIBSuccessSlots 1 ω = 2} =
      {ω | alohaGlobalIBDelivered 1 ω = 2 ∧ alohaGlobalIBSuccessSlots 1 ω = 2 ∧
        alohaGlobalIBAttempts ω = 2} := by
    ext; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have hL_eq : {ω : AlohaLocalIBConfig 1 2 | alohaLocalIBAttempts ω = 2} ∩
      {ω | alohaLocalIBDelivered 1 ω = 2 ∧ alohaLocalIBSuccessSlots 1 ω = 2} =
      {ω | alohaLocalIBDelivered 1 ω = 2 ∧ alohaLocalIBSuccessSlots 1 ω = 2 ∧
        alohaLocalIBAttempts ω = 2} := by
    ext; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [cond_real_apply _ .of_discrete, cond_real_apply _ .of_discrete, hG_eq, hL_eq,
    hG_num, hG_den, hL_num, hL_den]
  norm_num

/-- Explicit counterexample refuting the literal `\eqref{SGI}` equality at `main.tex:615` at
`b = 1, p = 1 / 2, N = 2, κ = 1, a = 2, s = 2, r = 2` (`1 / 8 ≠ 1 / 6`). -/
theorem not_alohaGlobalIBMeasure_count_eq_local_ratio :
    ∃ (b p : ℝ) (κ N a s r : ℕ), 0 < b ∧ 0 < p ∧ p < 1 ∧ 1 ≤ κ ∧ 1 ≤ N ∧
      (alohaGlobalIBMeasure b p N).real
        {ω | alohaGlobalIBAttempts ω = a ∧ alohaGlobalIBDelivered κ ω = s ∧
          alohaGlobalIBSuccessSlots κ ω = r} ≠
      ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
        (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {a}) *
      (alohaLocalIBMeasure b p N).real
        {ω | alohaLocalIBAttempts ω = a ∧ alohaLocalIBDelivered κ ω = s ∧
          alohaLocalIBSuccessSlots κ ω = r} := by
  obtain ⟨b, p, κ, N, a, s, r, hb, hp₀, hp₁, hκ, hN, hG_pos, hL_pos, hne⟩ :=
    not_cond_alohaGlobalIBMeasure_eq_alohaLocalIBMeasure
  refine ⟨b, p, κ, N, a, s, r, hb, hp₀, hp₁, hκ, hN, fun heq ↦ hne ?_⟩
  have hG_den : (alohaGlobalIBMeasure b p N).real {ω | alohaGlobalIBAttempts ω = a} =
      (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} := by
    rw [Measure.real_def, show {ω : AlohaGlobalIBConfig b N | alohaGlobalIBAttempts ω = a} =
      alohaGlobalIBAttempts ⁻¹' {a} from rfl, ← Measure.map_apply_of_aemeasurable
        (hasLaw_alohaGlobalIBAttempts b p hN).aemeasurable .of_discrete,
      (hasLaw_alohaGlobalIBAttempts b p hN).map_eq]; rfl
  have hL_den : (alohaLocalIBMeasure b p N).real {ω | alohaLocalIBAttempts ω = a} =
      (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {a} := by
    rw [Measure.real_def, show {ω : AlohaLocalIBConfig b N | alohaLocalIBAttempts ω = a} =
      alohaLocalIBAttempts ⁻¹' {a} from rfl, ← Measure.map_apply_of_aemeasurable
        (hasLaw_alohaLocalIBAttempts b p N).aemeasurable .of_discrete,
      (hasLaw_alohaLocalIBAttempts b p N).map_eq]; rfl
  have hG_eq : {ω : AlohaGlobalIBConfig b N | alohaGlobalIBAttempts ω = a} ∩
      {ω | alohaGlobalIBDelivered κ ω = s ∧ alohaGlobalIBSuccessSlots κ ω = r} =
      {ω | alohaGlobalIBAttempts ω = a ∧ alohaGlobalIBDelivered κ ω = s ∧
        alohaGlobalIBSuccessSlots κ ω = r} := by
    ext; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hL_eq : {ω : AlohaLocalIBConfig b N | alohaLocalIBAttempts ω = a} ∩
      {ω | alohaLocalIBDelivered κ ω = s ∧ alohaLocalIBSuccessSlots κ ω = r} =
      {ω | alohaLocalIBAttempts ω = a ∧ alohaLocalIBDelivered κ ω = s ∧
        alohaLocalIBSuccessSlots κ ω = r} := by
    ext; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [cond_real_apply _ .of_discrete, cond_real_apply _ .of_discrete, hG_eq, hL_eq,
    heq, hG_den, hL_den]
  rw [hG_den] at hG_pos; rw [hL_den] at hL_pos; field_simp

/-- Scaling of uniform `(slot, channel)` weights by `b p N` recovers `b p / κ`. -/
theorem alohaUniformProdSimplex_scale_eq {b p : ℝ} (hb : 0 < b) (hp : 0 < p) {κ N : ℕ}
    (hκ : 1 ≤ κ) (hN : 1 ≤ N) (jc : Fin (max N 1) × Fin (max κ 1)) :
    Real.toNNReal (b * p * (N : ℝ)) * (alohaUniformProdSimplex N κ).weights jc =
      Real.toNNReal (b * p / (κ : ℝ)) := by
  ext; rw [NNReal.coe_mul, alohaUniformProdSimplex_weights_apply, NNReal.coe_inv,
    NNReal.coe_natCast, Nat.cast_mul, Nat.max_eq_left hN, Nat.max_eq_left hκ,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hκ0 : (κ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'; field_simp

/-- Exact finite-`N` identity `\eqref{distidentMCG}` (`§2.5`, `main.tex:707`) expressing the joint
distribution of `(A_N, S_N)` under `alohaGlobalMCMeasure b p κ N` in terms of `Bin(⌊b N⌋₊, p)`,
`Poi(b p N)`, and `κ N` i.i.d. `Poi(b p / κ)` channel loads. -/
theorem alohaGlobalMCMeasure_count_eq_bin_div_poisson_mul_pi_poisson {b p : ℝ} (hb : 0 < b)
    (hp : 0 < p) {κ N : ℕ} (hκ : 1 ≤ κ) (hN : 1 ≤ N) (a s : ℕ) :
    (alohaGlobalMCMeasure b p κ N).real
        {ω | alohaGlobalMCAttempts ω = a ∧ alohaGlobalMCDelivered ω = s} =
      ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {a} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {a}) *
      (Measure.pi fun _ : Fin (κ * N) ↦ poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))).real
        {z : Fin (κ * N) → ℕ | ∑ i, z i = a ∧ (Finset.univ.filter fun i ↦ z i = 1).card = s} := by
  let X : AlohaGlobalMCConfig b κ N → Fin (max N 1) × Fin (max κ 1) → ℕ :=
    fun ω jc ↦ alohaGlobalMCChannelLoad ω jc.1 jc.2
  let E : Set (Fin (max N 1) × Fin (max κ 1) → ℕ) :=
    {z | (Finset.univ.filter fun jc ↦ z jc = 1).card = s}
  have hpre : {ω : AlohaGlobalMCConfig b κ N |
      alohaGlobalMCAttempts ω = a ∧ alohaGlobalMCDelivered ω = s} =
      X ⁻¹' ({z : Fin (max N 1) × Fin (max κ 1) → ℕ | ∑ jc, z jc = a} ∩ E) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, E, X]
    rw [alohaGlobalMCAttempts_eq_sum_channelLoad hN ω,
      alohaGlobalMCDelivered_eq_card_unique_channel hN ω]
  have hRN := hasLaw_bind_multinomial_inter_eq (hasLaw_alohaGlobalMCChannelLoad b p κ N)
    (r := Real.toNNReal (b * p * (N : ℝ))) (Real.toNNReal_pos.mpr (by positivity)) a E
  rw [← hpre] at hRN; simp_rw [alohaUniformProdSimplex_scale_eq hb hp hκ hN] at hRN; rw [hRN]
  congr 1
  let e : Fin (max N 1) × Fin (max κ 1) ≃ Fin (κ * N) :=
    (Equiv.prodCongr (Fin.castOrderIso (Nat.max_eq_left hN)).toEquiv
      (Fin.castOrderIso (Nat.max_eq_left hκ)).toEquiv).trans
      (finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm N κ)).toEquiv)
  rw [← pi_poisson_reindex e (Real.toNNReal (b * p / (κ : ℝ))), Measure.real_def,
    Measure.map_apply .of_discrete .of_discrete]
  congr 1; congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E]
  have hcard : (Finset.univ.filter fun jc : Fin (max N 1) × Fin (max κ 1) ↦ z (e jc) = 1).card =
      (Finset.univ.filter fun i : Fin (κ * N) ↦ z i = 1).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp e (fun i : Fin (κ * N) ↦ if z i = 1 then (1 : ℕ) else 0)
  change (∑ jc, z (e jc) = a ∧ (Finset.univ.filter fun jc ↦ z (e jc) = 1).card = s) ↔ _
  rw [Equiv.sum_comp e z, hcard]

/-- Radon–Nikodym decomposition of a `Bin(m, q)`–multinomial vector's empirical linear
functional against `κ_mult * N` i.i.d. `Poi(r_single)` variables, sliced by total attempts `a`. -/
theorem hasRN_of_hasLaw_bind_multinomial {Ω ι W : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → ℕ} (hXm : Measurable X)
    {m : ℕ} {q : unitInterval} {s : Convexity.StdSimplex ℝ≥0 ι}
    (hX : HasLaw X ((binomial m q).bind fun k ↦ multinomialMeasure k s) P)
    (hm_le : ∀ ω, ∑ i, X ω i ≤ m) {r_tot : ℝ≥0} (hr_tot : 0 < r_tot) (r_single : ℝ≥0)
    (hs : ∀ i, r_tot * s.weights i = r_single) {N κ_mult : ℕ} (hN : 1 ≤ N)
    (e : ι ≃ Fin (κ_mult * N)) (w : ℕ → W) (Y : Ω → ℝ × W)
    (hY : ∀ ω, Y ω = ((∑ i, (X ω i : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ i, w (X ω i)))
    {E : Set (ℝ × W)} (hE : MeasurableSet E) :
    (P.map Y).real E = ∑ a ∈ Finset.Iic m,
      ((binomial m q).real {a} / (poissonMeasure r_tot).real {a}) *
        ((Measure.pi fun _ : Fin (κ_mult * N) ↦ poissonMeasure r_single).map
          (fun z : Fin (κ_mult * N) → ℕ ↦
            ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j)))).real
          ({x : ℝ × W | x.1 = (a : ℝ) / (N : ℝ)} ∩ E) := by
  let Y_z : (ι → ℕ) → ℝ × W :=
    fun z ↦ ((∑ i, (z i : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ i, w (z i))
  let Y_ref : (Fin (κ_mult * N) → ℕ) → ℝ × W :=
    fun z ↦ ((∑ j, (z j : ℝ)) / (N : ℝ), ((N : ℝ))⁻¹ • ∑ j, w (z j))
  have hYm : Measurable Y := by
    rw [show Y = Y_z ∘ X from funext hY]; exact (measurable_of_countable Y_z).comp hXm
  let F : ℕ → Set (ι → ℕ) := fun a ↦
    {z : ι → ℕ | ∑ i, z i = a} ∩ Y_z ⁻¹' ({x : ℝ × W | x.1 = (a : ℝ) / (N : ℝ)} ∩ E)
  have hE_a : ∀ a : ℕ, MeasurableSet ({x : ℝ × W | x.1 = (a : ℝ) / (N : ℝ)} ∩ E) := fun a ↦
    (isClosed_eq continuous_fst continuous_const).measurableSet.inter hE
  have hpart : Y ⁻¹' E = ⋃ a ∈ Finset.Iic m, X ⁻¹' F a := by
    ext ω; simp only [F, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Finset.mem_Iic, exists_prop, hY ω]
    refine ⟨fun h ↦ ⟨∑ i, X ω i, hm_le ω, rfl, ?_, h⟩, fun ⟨_, _, _, _, h⟩ ↦ h⟩
    exact show (Y_z (X ω)).1 = ((∑ i : ι, X ω i : ℕ) : ℝ) / (N : ℝ) by simp [Y_z, Nat.cast_sum]
  rw [Measure.real_def, Measure.map_apply hYm hE, hpart,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦ by
      have ha1 : ∑ i, X ω i = a := (Set.mem_preimage.mp ha).1
      have hb1 : ∑ i, X ω i = b := (Set.mem_preimage.mp hb).1
      exact hab (ha1.symm.trans hb1))
      (fun a _ ↦ hXm ((MeasurableSet.of_discrete).inter ((measurable_of_countable Y_z) (hE_a a)))),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Measure.real_def, hasLaw_bind_multinomial_inter_eq hX hr_tot a]; simp_rw [hs]; congr 1
  rw [← pi_poisson_reindex e r_single, Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_of_countable _)
      ((MeasurableSet.of_discrete).inter ((measurable_of_countable Y_z) (hE_a a))),
    Measure.map_apply (measurable_of_countable Y_ref) (hE_a a)]
  congr 1; congr 1; ext z
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Y_z, Y_ref]
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [Equiv.sum_comp e z, Equiv.sum_comp e (fun j ↦ (z j : ℝ)), Equiv.sum_comp e (fun j ↦ w (z j))]
  refine ⟨fun ⟨ha, _, hEz⟩ ↦ ⟨by simp [← Nat.cast_sum, ha], hEz⟩, fun ⟨hdiv, hEz⟩ ↦ ?_⟩
  have hdiv' : ((∑ j, z j : ℕ) : ℝ) = (a : ℝ) := by
    rw [← Nat.cast_sum] at hdiv; field_simp [hN0] at hdiv; exact hdiv
  exact ⟨Nat.cast_injective hdiv', hdiv, hEz⟩

end RadonNikodym

/-! ### 2. Speed rescaling, reference Poisson LDPs, and rate-function regularity -/

section PoissonRefLDP

/-- Pulling an LDP back along an index subsequence `φ → ∞`. -/
theorem hasLDP_comp_subseq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {ε : ℕ → ℝ≥0} {μ : ℕ → Measure X} {rate : X → ℝ≥0∞}
    (h : HasLDP atTop ε μ rate) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasLDP atTop (ε ∘ φ) (μ ∘ φ) rate where
  lowerSemicontinuous := h.lowerSemicontinuous
  lower_bound G hG := (h.lower_bound G hG).trans (EReal.ge_of_forall_gt_iff_ge.1 fun _ hr ↦
    le_liminf_of_le (by isBoundedDefault)
      ((hφ.eventually (eventually_lt_of_lt_liminf hr (by isBoundedDefault))).mono fun _ hi ↦ hi.le))
  upper_bound F hF := (EReal.le_of_forall_lt_iff_le.1 fun _ hr ↦
    limsup_le_of_le (by isBoundedDefault)
      ((hφ.eventually (eventually_lt_of_limsup_lt hr (by isBoundedDefault))).mono
        fun _ hi ↦ hi.le)).trans (h.upper_bound F hF)

private lemma mul_biInf_ennreal {X : Type*} (c : ℝ≥0) (hc : 0 < c) (rate : X → ℝ≥0∞)
    (S : Set X) : (⨅ x ∈ S, (c : ℝ≥0∞) * rate x) = (c : ℝ≥0∞) * ⨅ x ∈ S, rate x := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hc).ne'
  rcases S.eq_empty_or_nonempty with rfl | _
  · simp [ENNReal.mul_top hc0]
  · refine le_antisymm ?_ (le_iInf₂ fun _ hx ↦ mul_le_mul_of_nonneg_left (biInf_le rate hx) bot_le)
    rw [← ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top]
    exact le_iInf₂ fun _ hx ↦ (ENNReal.inv_mul_le_iff hc0 ENNReal.coe_ne_top).2
      (biInf_le (fun y ↦ (c : ℝ≥0∞) * rate y) hx)

private lemma preimage_const_mul_Iic {X : Type*} {c : ℝ≥0} (hc : 0 < c) (rate : X → ℝ≥0∞)
    (α : ℝ≥0∞) :
    (fun x ↦ (c : ℝ≥0∞) * rate x) ⁻¹' Set.Iic α = rate ⁻¹' Set.Iic ((c : ℝ≥0∞)⁻¹ * α) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hc).ne'
  ext x; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc rate x = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * rate x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]
      _ ≤ (c : ℝ≥0∞)⁻¹ * α := mul_le_mul_of_nonneg_left h bot_le
  · calc (c : ℝ≥0∞) * rate x ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * α) := mul_le_mul_of_nonneg_left h bot_le
      _ = α := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul]

private lemma isGoodRateFunction_const_mul {X : Type*} [TopologicalSpace X] {rate : X → ℝ≥0∞}
    (hI : IsGoodRateFunction rate) {c : ℝ≥0} (hc : 0 < c) :
    IsGoodRateFunction (fun x ↦ (c : ℝ≥0∞) * rate x) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hc).ne'
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, fun α hα ↦ ?_⟩
  · rw [preimage_const_mul_Iic hc]; exact hI.lowerSemicontinuous.isClosed_preimage _
  · change IsCompact ((fun x ↦ (c : ℝ≥0∞) * rate x) ⁻¹' Set.Iic α); rw [preimage_const_mul_Iic hc]
    exact hI.isCompact_sublevel _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) hα)

private lemma hasLDP_mul_speed {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {rate : X → ℝ≥0∞}
    (h : HasLDP l ε μ rate) {c : ℝ≥0} (hc : 0 < c) :
    HasLDP l (fun i ↦ c * ε i) μ (fun x ↦ (c : ℝ≥0∞) * rate x) := by
  have hcR : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hneg : ∀ a : ℝ≥0∞, -(((c : ℝ≥0∞) * a : ℝ≥0∞) : EReal) = ((c : ℝ) : EReal) * (-(a : EReal)) :=
    fun a ↦ by
      cases a using ENNReal.recTopCoe with
      | top => simp [ENNReal.mul_top (ENNReal.coe_pos.mpr hc).ne',
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr hcR)]
      | coe a =>
        rw [← ENNReal.coe_mul, EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real,
          NNReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]; congr 1; ring
  have hdiv : ∀ (r : ℝ) (y : EReal),
      ((r : EReal) < ((c : ℝ) : EReal) * y ↔ ((r / c : ℝ) : EReal) < y) ∧
      (((c : ℝ) : EReal) * y < (r : EReal) ↔ y < ((r / c : ℝ) : EReal)) := fun r y ↦ by
    cases y using EReal.rec with
    | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hcR)]
    | top => simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hcR)]
    | coe y =>
      simp only [← EReal.coe_mul, EReal.coe_lt_coe_iff, div_lt_iff₀ hcR, lt_div_iff₀ hcR,
        mul_comm (c : ℝ) y, and_self]
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
  · rw [preimage_const_mul_Iic hc]; exact h.lowerSemicontinuous.isClosed_preimage _
  · rw [mul_biInf_ennreal c hc, hneg]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_; rw [(hdiv r _).1] at hr
    refine le_liminf_of_le (by isBoundedDefault) ((eventually_lt_of_lt_liminf
      (hr.trans_le (h.lower_bound G hG)) (by isBoundedDefault)).mono fun i hi ↦ ?_)
    have hm := mul_le_mul_of_nonneg_left hi.le (EReal.coe_nonneg.mpr hcR.le)
    rw [← EReal.coe_mul, mul_div_cancel₀ _ hcR.ne', ← mul_assoc, ← EReal.coe_mul] at hm
    simpa [NNReal.coe_mul] using hm
  · rw [mul_biInf_ennreal c hc, hneg]
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ ?_; rw [(hdiv r _).2] at hr
    refine limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt
      ((h.upper_bound F hF).trans_lt hr) (by isBoundedDefault)).mono fun i hi ↦ ?_)
    have hm := mul_le_mul_of_nonneg_left hi.le (EReal.coe_nonneg.mpr hcR.le)
    rw [← EReal.coe_mul, mul_div_cancel₀ _ hcR.ne', ← mul_assoc, ← EReal.coe_mul] at hm
    simpa [NNReal.coe_mul] using hm

/-- Lower semicontinuity of `alohaGlobalExcess b p` on `ℝ` (`0 ≤ b`). -/
theorem lowerSemicontinuous_alohaGlobalExcess {b : ℝ} (hb : 0 ≤ b) (p : ℝ) :
    LowerSemicontinuous (alohaGlobalExcess b p) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
  by_cases hα : α = ∞; · subst hα; simp
  by_cases hp : p = 1
  · subst hp
    have hpre : alohaGlobalExcess b 1 ⁻¹' Set.Iic α = {b} := by
      ext a; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
      by_cases hab : a = b
      · subst hab; simp [alohaGlobalExcess_one_self hb]
      · simp [alohaGlobalExcess_one_of_ne hab, hα, hab]
    rw [hpre]; exact isClosed_singleton
  · have hpre : alohaGlobalExcess b p ⁻¹' Set.Iic α =
        Set.Icc 0 b ∩ {a : ℝ | ENNReal.ofReal (alohaGlobalExcessReal b p a) ≤ α} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq]
      by_cases ha : 0 ≤ a ∧ a ≤ b
      · rw [alohaGlobalExcess_of_mem ha.1 ha.2 hp, ← alohaGlobalExcessReal_def]
        exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
      · rcases (by by_contra!; exact ha ⟨by linarith, by linarith⟩ : a < 0 ∨ b < a) with h1 | h2
        · simp [alohaGlobalExcess_of_lt_zero h1, hα, ha]
        · simp [alohaGlobalExcess_of_gt h2, hα, ha]
    rw [hpre]; exact isClosed_Icc.inter (isClosed_le
      (ENNReal.continuous_ofReal.comp (continuous_alohaGlobalExcessReal b p)) continuous_const)

private lemma integrable_exp_mul_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  refine (TauCeti.Probability.hasSum_pow_poissonMeasure r (Real.exp t)).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm (k : ℝ) t]

/-- Continuity of `μ ↦ ∫ e, (w₁ e, w₂ e) ∂μ` on `ProbabilityMeasure E` for discrete `E`
and bounded `w₁, w₂`. -/
theorem continuous_integral_discrete_bounded_prod {E : Type*} [TopologicalSpace E]
    [DiscreteTopology E] [Countable E] [MeasurableSpace E] [BorelSpace E]
    (w₁ w₂ : E → ℝ) {B : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ e, |w₁ e| ≤ B) (hB₂ : ∀ e, |w₂ e| ≤ B) :
    Continuous (fun μ : ProbabilityMeasure E ↦ ∫ e, (w₁ e, w₂ e) ∂(μ : Measure E)) := by
  have heq : (fun μ : ProbabilityMeasure E ↦ ∫ e, (w₁ e, w₂ e) ∂(μ : Measure E)) =
      fun μ : ProbabilityMeasure E ↦ (∫ e, w₁ e ∂(μ : Measure E), ∫ e, w₂ e ∂(μ : Measure E)) := by
    funext μ
    have hi₁ : Integrable w₁ (μ : Measure E) := Integrable.of_bound
      (measurable_of_countable w₁).aestronglyMeasurable B
      (Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs]; exact hB₁ e)
    have hi₂ : Integrable w₂ (μ : Measure E) := Integrable.of_bound
      (measurable_of_countable w₂).aestronglyMeasurable B
      (Eventually.of_forall fun e ↦ by rw [Real.norm_eq_abs]; exact hB₂ e)
    exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hi₁.prodMk hi₂)).symm
  rw [heq]; exact (continuous_integral_discrete_bounded w₁ hB0 hB₁).prodMk
    (continuous_integral_discrete_bounded w₂ hB0 hB₂)

/-- Reference Poisson LDP (`HasLDP` and `IsGoodRateFunction`) for empirical means of
`(k, w k)` over `κ_mult * (n + 1)` i.i.d. `Poi(r_single)` counts. -/
theorem hasLDP_pi_poisson_feature {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ProperSpace W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    {κ_mult : ℕ} (hκ : 1 ≤ κ_mult) (r_single : ℝ) (w : ℕ → W) (hw_meas : Measurable w)
    (hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ))) :
    let π := poissonMeasure (Real.toNNReal r_single)
    let I_ref : ℝ × W → ℝ≥0∞ := fun x ↦ (κ_mult : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ)
        (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
          ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ_mult : ℝ) ∧
          ∫ k, w k ∂(μ : Measure ℕ) = (κ_mult : ℝ)⁻¹ • x.2),
        klDiv (μ : Measure ℕ) π
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (κ_mult * (n + 1)) ↦ π).map
        (fun z : Fin (κ_mult * (n + 1)) → ℕ ↦
          ((∑ j, (z j : ℝ)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j, w (z j))))
      I_ref ∧ IsGoodRateFunction I_ref := by
  intro π I_ref
  let π₀ : ProbabilityMeasure ℕ := π.toProbabilityMeasure
  let u : ℕ → ℝ := fun k ↦ (k : ℝ)
  let P_all : ∀ m : ℕ, Measure (Fin (m + 1) → ℕ) := fun m ↦ Measure.pi fun _ : Fin (m + 1) ↦ π
  let Y_all : ∀ m : ℕ, (Fin (m + 1) → ℕ) → ℝ × W := fun m z ↦
    ((∑ j : Fin (m + 1), (z j : ℝ)) / (m + 1 : ℝ), ((m + 1 : ℝ))⁻¹ • ∑ j : Fin (m + 1), w (z j))
  have hY_meas : ∀ m : ℕ, Measurable (Y_all m) := fun m ↦
    ((Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply j)).div_const _).prodMk
      (measurable_const.smul (Finset.measurable_sum Finset.univ fun j _ ↦
        hw_meas.comp (measurable_pi_apply j)))
  have hbase := hasLDP_of_coupledTrunc π₀ (measurable_of_countable u) (fun k ↦ Nat.cast_nonneg k) w
    hw_meas hw_cont (fun t _ ↦ by
      rw [Measure.coe_toProbabilityMeasure]; exact integrable_exp_mul_poissonMeasure _ t)
    P_all Y_all Y_all hY_meas hY_meas
    (AreExponentiallyEquivalent.refl (Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))
      P_all Y_all) (fun _ z ↦ z) (fun _ ↦ MeasurePreserving.id _) (fun _ _ ↦ rfl)
  let φ : ℕ → ℕ := fun n ↦ κ_mult * (n + 1) - 1
  have hφ_add : ∀ n : ℕ, φ n + 1 = κ_mult * (n + 1) :=
    fun n ↦ Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hκ (Nat.succ_pos n)))
  have hφ_tend : Tendsto φ atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by
    have := Nat.le_mul_of_pos_left (n + 1) hκ; dsimp only [φ]; omega⟩
  have hκ_pos : (0 : ℝ≥0) < (κ_mult : ℝ≥0) := Nat.cast_pos.mpr hκ
  have hκR0 : (κ_mult : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  let f : ℝ × W → ℝ × W := fun y ↦ ((κ_mult : ℝ) * y.1, (κ_mult : ℝ) • y.2)
  have hf_cont : Continuous f :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.smul continuous_snd)
  have hLDP_map := (hasLDP_mul_speed (hasLDP_comp_subseq hbase.1 hφ_tend) hκ_pos).map
    (isGoodRateFunction_const_mul hbase.2 hκ_pos) hf_cont
  have hgood_map := (isGoodRateFunction_const_mul hbase.2 hκ_pos).contractedRate hf_cont
  let I_scaled : ℝ × W → ℝ≥0∞ := fun y ↦ (κ_mult : ℝ≥0∞) *
    ⨅ (μ : ProbabilityMeasure ℕ)
      (_ : Integrable u (μ : Measure ℕ) ∧ ∫ e, u e ∂(μ : Measure ℕ) = y.1 ∧
        ∫ e, w e ∂(μ : Measure ℕ) = y.2), klDiv (μ : Measure ℕ) (π₀ : Measure ℕ)
  have hrate_eq : contractedRate f I_scaled = I_ref := by
    funext x; rw [contractedRate_apply]
    have hpre : f ⁻¹' {x} = {(x.1 / (κ_mult : ℝ), (κ_mult : ℝ)⁻¹ • x.2)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ by
        rw [h]; exact Prod.ext (mul_div_cancel₀ _ hκR0)
          (by rw [smul_smul, mul_inv_cancel₀ hκR0, one_smul])⟩
      · have h1 := congrArg Prod.fst h; dsimp at h1; rw [← h1, mul_div_cancel_left₀ _ hκR0]
      · have h2 := congrArg Prod.snd h; dsimp at h2
        rw [← h2, smul_smul, inv_mul_cancel₀ hκR0, one_smul]
    rw [hpre, iInf_singleton]; simp only [I_scaled, I_ref, u, π₀, Measure.coe_toProbabilityMeasure]
  have hspd_eq : (fun n : ℕ ↦ (κ_mult : ℝ≥0) * ((((φ n : ℝ≥0) + 1))⁻¹)) =
      fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹ := by
    funext n
    have hcast : ((φ n + 1 : ℕ) : ℝ≥0) = (κ_mult : ℝ≥0) * ((n + 1 : ℕ) : ℝ≥0) := by
      rw [hφ_add n, Nat.cast_mul]
    rw [show ((φ n : ℝ≥0) + 1) = ((φ n + 1 : ℕ) : ℝ≥0) by push_cast; rfl,
      show ((n : ℝ≥0) + 1) = ((n + 1 : ℕ) : ℝ≥0) by push_cast; rfl, hcast,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hκ_pos.ne', one_mul]
  have hlaw_eq : (fun n : ℕ ↦ ((P_all (φ n)).map (Y_all (φ n))).map f) =
      fun n ↦ (Measure.pi fun _ : Fin (κ_mult * (n + 1)) ↦ π).map
        (fun z : Fin (κ_mult * (n + 1)) → ℕ ↦
          ((∑ j, (z j : ℝ)) / (n + 1 : ℝ), ((n + 1 : ℝ))⁻¹ • ∑ j, w (z j))) := by
    funext n
    let e : Fin (κ_mult * (n + 1)) ≃ Fin (φ n + 1) := (Fin.castOrderIso (hφ_add n)).symm.toEquiv
    dsimp only [P_all]
    rw [Measure.map_map hf_cont.measurable (hY_meas (φ n)), ← pi_poisson_reindex e.symm _,
      Measure.map_map (hf_cont.measurable.comp (hY_meas (φ n))) (measurable_of_countable _)]
    congr 1; funext z; simp only [Function.comp_def, f, Y_all]
    have hN0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcast_eq : ((φ n : ℝ) + 1) = (κ_mult : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hφ_add n
    rw [Equiv.sum_comp e.symm (fun i ↦ (z i : ℝ)), Equiv.sum_comp e.symm (fun i ↦ w (z i)),
      hcast_eq, smul_smul, show (κ_mult : ℝ) * ((κ_mult : ℝ) * ((n : ℝ) + 1))⁻¹ =
        ((n : ℝ) + 1)⁻¹ by field_simp]
    exact Prod.ext (by field_simp) rfl
  change HasLDP atTop (fun n : ℕ ↦ (κ_mult : ℝ≥0) * ((φ n : ℝ≥0) + 1)⁻¹)
    (fun n ↦ ((P_all (φ n)).map (Y_all (φ n))).map f) (contractedRate f I_scaled) at hLDP_map
  change IsGoodRateFunction (contractedRate f I_scaled) at hgood_map
  rw [hrate_eq, hspd_eq, hlaw_eq] at hLDP_map; rw [hrate_eq] at hgood_map
  exact ⟨hLDP_map, hgood_map⟩

private lemma isGoodRateFunction_alohaRateGMC_ref {b p : ℝ} {κ : ℕ} (hκ : 1 ≤ κ) :
    IsGoodRateFunction (fun x : ℝ × ℝ ↦ (κ : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) := by
  let w : ℕ → ℝ := fun g ↦ if g = 1 then 1 else 0
  have hw_cont : Continuous (fun μ : ProbabilityMeasure ℕ ↦ ∫ k, w k ∂(μ : Measure ℕ)) :=
    continuous_integral_discrete_bounded w zero_le_one
      (fun k ↦ by by_cases hk : k = 1 <;> simp [w, hk])
  have hres :=
    (hasLDP_pi_poisson_feature hκ (b * p / (κ : ℝ)) w (measurable_of_countable w) hw_cont).2
  rw [show (fun x : ℝ × ℝ ↦ (κ : ℝ≥0∞) *
      ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
        klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))) =
      fun x : ℝ × ℝ ↦ (κ : ℝ≥0∞) *
        ⨅ (μ : ProbabilityMeasure ℕ)
          (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧
            ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = x.1 / (κ : ℝ) ∧
            ∫ k, w k ∂(μ : Measure ℕ) = (κ : ℝ)⁻¹ • x.2),
          klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ)))) from by
    funext x; congr 2; funext μ; refine iInf_congr_Prop ?_ fun _ ↦ rfl
    rw [hasAlohaSingleChannelMoments_iff, smul_eq_mul, inv_mul_eq_div]
    have hfn : w = ({1} : Set ℕ).indicator (1 : ℕ → ℝ) := by
      ext k; by_cases hk : k = 1 <;> simp [w, hk]
    rw [show ∫ k, w k ∂(μ : Measure ℕ) = (μ : Measure ℕ).real {1} by
      rw [hfn, integral_indicator_one (measurableSet_singleton 1)]]]
  exact hres

/-- `alohaRateGIB b p κ` is a good rate function on `ℝ × ℝ × ℝ` (`0 ≤ b`). -/
theorem isGoodRateFunction_alohaRateGIB {b : ℝ} (hb : 0 ≤ b) (p : ℝ) (κ : ℕ) :
    IsGoodRateFunction (alohaRateGIB b p κ) := by
  have hlsc : LowerSemicontinuous (alohaRateGIB b p κ) := by
    rw [show alohaRateGIB b p κ = fun x ↦ alohaRateLIB b p κ x + alohaGlobalExcess b p x.1 from
      funext fun _ ↦ alohaRateGIB_def]
    exact (isGoodRateFunction_alohaRateLIB b p κ).lowerSemicontinuous.add
      ((lowerSemicontinuous_alohaGlobalExcess hb p).comp continuous_fst)
  refine ⟨hlsc, fun α hα ↦
    ((isGoodRateFunction_alohaRateLIB b p κ).isCompact_sublevel α hα).of_isClosed_subset
      (hlsc.isClosed_preimage α) fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, alohaRateGIB_def] at hx; exact le_self_add.trans hx

/-- `alohaRateGMC b p κ` is a good rate function on `ℝ × ℝ` (`0 ≤ b`, `1 ≤ κ`). -/
theorem isGoodRateFunction_alohaRateGMC {b : ℝ} (hb : 0 ≤ b) (p : ℝ) {κ : ℕ} (hκ : 1 ≤ κ) :
    IsGoodRateFunction (alohaRateGMC b p κ) := by
  let I_ref : ℝ × ℝ → ℝ≥0∞ := fun x ↦ (κ : ℝ≥0∞) *
    ⨅ (μ : ProbabilityMeasure ℕ) (_ : HasAlohaSingleChannelMoments κ μ x),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal (b * p / (κ : ℝ))))
  have hgood_ref := isGoodRateFunction_alohaRateGMC_ref (b := b) (p := p) hκ
  have hlsc : LowerSemicontinuous (alohaRateGMC b p κ) := by
    rw [show alohaRateGMC b p κ = fun x ↦ I_ref x + alohaGlobalExcess b p x.1 from
      funext fun _ ↦ alohaRateGMC_def]
    exact hgood_ref.lowerSemicontinuous.add
      ((lowerSemicontinuous_alohaGlobalExcess hb p).comp continuous_fst)
  refine ⟨hlsc, fun α hα ↦ (hgood_ref.isCompact_sublevel α hα).of_isClosed_subset
    (hlsc.isClosed_preimage α) fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, alohaRateGMC_def] at hx; exact le_self_add.trans hx

private lemma integrable_natCast_of_klDiv_poisson_lt_top (μ : ProbabilityMeasure ℕ) (r : ℝ≥0)
    (hkl : klDiv (μ : Measure ℕ) (poissonMeasure r) ≠ ∞) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) := by
  lift klDiv (μ : Measure ℕ) (poissonMeasure r) to ℝ≥0 using hkl with A hA
  let Z : ℝ := ∫ k : ℕ, Real.exp (1 * (k : ℝ)) ∂(poissonMeasure r)
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂(μ : Measure ℕ) ≤
      ENNReal.ofReal ((A : ℝ) + Real.log Z) := by
    have hsup : (fun k : ℕ ↦ ENNReal.ofReal (k : ℝ)) =
        fun k : ℕ ↦ ⨆ m : ℕ, ENNReal.ofReal (min (k : ℝ) (m : ℝ)) := by
      ext k; exact le_antisymm (le_iSup_of_le k (by simp))
        (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    rw [hsup, lintegral_iSup (f := fun (m k : ℕ) ↦ ENNReal.ofReal (min (k : ℝ) (m : ℝ)))
      (fun _ ↦ ENNReal.measurable_ofReal.comp (measurable_of_countable _))
      (fun _ _ hmn _ ↦ ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
    refine iSup_le fun m ↦ ?_
    have hf : Integrable (fun k : ℕ ↦ min (k : ℝ) (m : ℝ)) (μ : Measure ℕ) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (m : ℝ)
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
          exact min_le_right _ _)
    have hef : Integrable (fun k : ℕ ↦ Real.exp (min (k : ℝ) (m : ℝ))) (poissonMeasure r) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp (m : ℝ))
        (Eventually.of_forall fun k ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (min_le_right _ _))
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hef
    rw [← hA, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff A.coe_nonneg] at hdv
    have hZ_dom := integral_mono hef (integrable_exp_mul_poissonMeasure r 1) fun k ↦
      Real.exp_le_exp.mpr (by simp)
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Eventually.of_forall fun k ↦ le_min (Nat.cast_nonneg k) (Nat.cast_nonneg m))]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_le_log (integral_exp_pos hef) hZ_dom])
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun k : ℕ ↦ (‖(k : ℝ)‖ₑ : ℝ≥0∞)) =
    fun k : ℕ ↦ ENNReal.ofReal (k : ℝ) from funext fun k ↦ Real.eNorm_eq_ofReal (Nat.cast_nonneg k)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

private lemma klDiv_dirac_poissonMeasure {r : ℝ≥0} (hr : 0 < r) (m : ℕ) :
    klDiv (Measure.dirac m) (poissonMeasure r) =
      ENNReal.ofReal (-Real.log ((poissonMeasure r).real {m})) := by
  have hpoi : poissonMeasure r {m} ≠ 0 := fun h0 ↦
    (poissonMeasure_real_singleton_pos m hr).ne' (by simp [Measure.real, h0])
  have hac : Measure.dirac m ≪ poissonMeasure r := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    by_cases hm : m ∈ s
    · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hm) hs) hpoi
    · simp [hm]
  rw [klDiv_of_ac_of_integrable hac (integrable_dirac (by simp)), integral_dirac, probReal_univ,
    probReal_univ, add_sub_cancel_right,
    Measure.llr_eq_log_real_div_real_singleton _ _ m hpoi (measure_ne_top _ _)]
  simp [Measure.real]

private lemma klDiv_poisson_poisson {a r : ℝ≥0} (ha : 0 < a) (hr : 0 < r) :
    klDiv (poissonMeasure a) (poissonMeasure r) =
      ENNReal.ofReal ((r : ℝ) - (a : ℝ) + (a : ℝ) * Real.log ((a : ℝ) / (r : ℝ))) := by
  have hpoi_r : ∀ k : ℕ, poissonMeasure r {k} ≠ 0 := fun k h0 ↦
    (poissonMeasure_real_singleton_pos k hr).ne' (by simp [Measure.real, h0])
  have hac : poissonMeasure a ≪ poissonMeasure r :=
    Measure.AbsolutelyContinuous.mk fun s hs_meas hs ↦ by
      rw [← Measure.sum_smul_dirac (poissonMeasure a), Measure.sum_apply _ hs_meas,
        tsum_eq_zero_iff]
      intro k; by_cases hk : k ∈ s
      · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hk) hs) (hpoi_r k)
      · simp [hk]
  have hllr : ∀ k : ℕ, llr (poissonMeasure a) (poissonMeasure r) k =
      ((r : ℝ) - (a : ℝ)) + Real.log ((a : ℝ) / (r : ℝ)) * (k : ℝ) := fun k ↦ by
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ k (hpoi_r k) (measure_ne_top _ _),
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    have haR : (0 : ℝ) < (a : ℝ) := ha; have hrR : (0 : ℝ) < (r : ℝ) := hr
    have hfac : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hq : (Real.exp (-(a : ℝ)) * (a : ℝ) ^ k / (k.factorial : ℝ)) /
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) =
        Real.exp ((r : ℝ) - (a : ℝ)) * ((a : ℝ) / (r : ℝ)) ^ k := by
      rw [Real.exp_sub, div_pow, Real.exp_neg, Real.exp_neg]; field_simp
    rw [hq, Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos haR hrR) k).ne',
      Real.log_exp, Real.log_pow, mul_comm (k : ℝ)]
  have hint_nat : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure a) := by
    simpa using integrable_natCast_rpow_poissonMeasure a zero_le_one
  have hint_llr : Integrable (llr (poissonMeasure a) (poissonMeasure r)) (poissonMeasure a) :=
    ((integrable_const ((r : ℝ) - (a : ℝ))).add
      (hint_nat.const_mul (Real.log ((a : ℝ) / (r : ℝ))))).congr
      (Eventually.of_forall fun k ↦ (hllr k).symm)
  rw [klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae (Eventually.of_forall hllr),
    integral_add (integrable_const ((r : ℝ) - (a : ℝ))) (hint_nat.const_mul _),
    integral_const, integral_const_mul, integral_natCast_poissonMeasure, probReal_univ]
  simp [mul_comm (a : ℝ)]

private lemma contractedRate_poisson_first {r_single : ℝ} (hr : 0 < r_single) (a : ℝ) :
    (⨅ (μ : ProbabilityMeasure ℕ)
      (_ : Integrable (fun k : ℕ ↦ (k : ℝ)) (μ : Measure ℕ) ∧ ∫ k, (k : ℝ) ∂(μ : Measure ℕ) = a),
      klDiv (μ : Measure ℕ) (poissonMeasure (Real.toNNReal r_single))) =
      if a < 0 then ∞ else ENNReal.ofReal (r_single - a + a * Real.log (a / r_single)) := by
  let π := poissonMeasure (Real.toNNReal r_single)
  have hrNN : 0 < Real.toNNReal r_single := Real.toNNReal_pos.mpr hr
  by_cases ha0 : a < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha0 h]
    exact iInf_eq_top.mpr fun μ ↦ iInf_eq_top.mpr fun ⟨_, hm⟩ ↦ by
      linarith [integral_nonneg (μ := (μ : Measure ℕ)) fun k ↦ (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]; push Not at ha0
  rcases ha0.eq_or_lt with rfl | ha_pos
  · simp only [sub_zero, zero_div, Real.log_zero, mul_zero, add_zero]
    refine le_antisymm ((iInf₂_le (Measure.dirac 0).toProbabilityMeasure
        ⟨integrable_dirac (by simp), by simp⟩).trans ?_) (le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_)
    · rw [Measure.coe_toProbabilityMeasure, klDiv_dirac_poissonMeasure hrNN 0,
        poissonMeasure_real_singleton, Real.coe_toNNReal _ hr.le]; simp [Real.log_exp]
    · rw [nat_integral_eq_tsum _ hint] at hmean
      have hsing0 : ∀ k : ℕ, k ≠ 0 → (μ : Measure ℕ) {k} = 0 := fun k hk ↦ by
        have hsum := nat_summable_mul_real_singleton (μ : Measure ℕ) hint
        have h0 : (k : ℝ) * (μ : Measure ℕ).real {k} = 0 := le_antisymm
          ((Summable.le_tsum hsum k fun j _ ↦
            mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg).trans hmean.le)
          (mul_nonneg (Nat.cast_nonneg k) measureReal_nonneg)
        exact ((ENNReal.toReal_eq_zero_iff _).mp
          ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hk))).resolve_right
            (measure_ne_top _ _)
      have hdirac : (μ : Measure ℕ) = Measure.dirac 0 := Measure.ext_of_singleton fun k ↦ by
        by_cases hk : k = 0
        · subst hk
          have hc : (μ : Measure ℕ) {0}ᶜ = 0 := by
            rw [← Measure.sum_smul_dirac (μ : Measure ℕ), Measure.sum_apply _
              (measurableSet_singleton 0).compl, tsum_eq_zero_iff]
            intro j; by_cases hj : j = 0 <;> simp [hj, hsing0 j]
          have hu : (μ : Measure ℕ) {0} + (μ : Measure ℕ) {0}ᶜ = 1 := by
            rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ]
          simp [show (μ : Measure ℕ) {0} = 1 by rwa [hc, add_zero] at hu]
        · simp [hsing0 k hk, hk]
      rw [hdirac, klDiv_dirac_poissonMeasure hrNN 0, poissonMeasure_real_singleton,
        Real.coe_toNNReal _ hr.le]; simp [Real.log_exp]
  · refine le_antisymm ?_ (le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_)
    · let aNN := Real.toNNReal a; have haNN : 0 < aNN := Real.toNNReal_pos.mpr ha_pos
      refine (iInf₂_le (poissonMeasure aNN).toProbabilityMeasure
        ⟨by simpa using integrable_natCast_rpow_poissonMeasure aNN zero_le_one,
          by simp [aNN, Real.coe_toNNReal _ ha_pos.le]⟩).trans ?_
      rw [Measure.coe_toProbabilityMeasure, klDiv_poisson_poisson haNN hrNN,
        Real.coe_toNNReal _ ha_pos.le, Real.coe_toNNReal _ hr.le]
    · let t : ℝ := Real.log (a / r_single)
      have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := (μ : Measure ℕ))
        (ν := π) (hint.const_mul t) (integrable_exp_mul_poissonMeasure (Real.toNNReal r_single) t)
      have hf_eq : ∫ k : ℕ, t * (k : ℝ) ∂(μ : Measure ℕ) = a * Real.log (a / r_single) := by
        rw [integral_const_mul, hmean, mul_comm]
      have hef_eq : ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂π = Real.exp (a - r_single) := by
        rw [show (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) = fun k : ℕ ↦ (Real.exp t) ^ k from
          funext fun k ↦ by simp [← Real.exp_nat_mul, mul_comm]]
        have hpgf := pgf_poissonMeasure (Real.toNNReal r_single) (Real.exp t)
        simp only [pgf_def, id_eq, Real.coe_toNNReal _ hr.le] at hpgf
        rw [hpgf, Real.exp_log (div_pos ha_pos hr)]; congr 1; field_simp
      rw [hf_eq, hef_eq, Real.log_exp] at hdv; convert hdv using 2; ring

/-- Contraction identity (`\eqref{624}`) for the attempt-count rate `J_L` under `(L, IB)`. -/
theorem contractedRate_alohaRateLIB_attempts {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (κ : ℕ) (a : ℝ) :
    contractedRate (fun x : ℝ × ℝ × ℝ ↦ x.1) (alohaRateLIB b p κ) a =
      if a < 0 then ∞ else ENNReal.ofReal (alohaAttemptRateLocal b p a) := by
  rw [contractedRate_apply,
    show (if a < 0 then ∞ else ENNReal.ofReal (alohaAttemptRateLocal b p a)) =
      if a < 0 then ∞ else ENNReal.ofReal (b * p - a + a * Real.log (a / (b * p))) by
      simp [alohaAttemptRateLocal_def, mul_comm p b],
    ← contractedRate_poisson_first (mul_pos hb hp) a]
  refine le_antisymm (le_iInf₂ fun μ ⟨hint, hmean⟩ ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · let x : ℝ × ℝ × ℝ := (a, ∑ k ∈ Finset.Iic κ, (k : ℝ) * (μ : Measure ℕ).real {k},
      ∑ k ∈ Finset.Iic κ, (μ : Measure ℕ).real {k})
    exact (biInf_le (alohaRateLIB b p κ)
      (show x ∈ (fun y : ℝ × ℝ × ℝ ↦ y.1) ⁻¹' {a} from rfl)).trans (by
      rw [alohaRateLIB_def]; exact iInf₂_le μ (hasAlohaIBMoments_iff.mpr ⟨hint, hmean, rfl, rfl⟩))
  · rw [mem_preimage, mem_singleton_iff] at hx; rw [alohaRateLIB_def]
    refine le_iInf₂ fun μ hμ ↦ ?_; rw [hasAlohaIBMoments_iff] at hμ
    exact iInf₂_le μ ⟨hμ.1, hμ.2.1.trans hx⟩

/-- Contraction-principle LDP (`\eqref{624}`) for `A_N / N` under `alohaLocalIBMeasure b p N`. -/
theorem hasLDP_alohaLocalAttempts {b p : ℝ} (hb : 0 < b) (hp : 0 < p) :
    HasLDP atTop (fun N : ℕ ↦ (N : ℝ≥0)⁻¹)
      (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦ (alohaLocalIBAttempts ω : ℝ) / (N : ℝ))
      (fun a ↦ if a < 0 then ∞ else ENNReal.ofReal (alohaAttemptRateLocal b p a)) := by
  have hmap : (fun N ↦ (alohaLocalIBMeasure b p N).map fun ω ↦
      (alohaLocalIBAttempts ω : ℝ) / (N : ℝ)) =
      fun N ↦ (alohaLocalIBLaw b p 0 N).map (fun x : ℝ × ℝ × ℝ ↦ x.1) := by
    funext N; rw [alohaLocalIBLaw_def,
      Measure.map_map (by fun_prop : Measurable fun x : ℝ × ℝ × ℝ ↦ x.1) (measurable_of_finite _)]
    congr 1; funext ω; simp [alohaLocalIBScaled_fst]
  rw [hmap, ← funext (contractedRate_alohaRateLIB_attempts hb hp 0)]
  exact (hasLDP_alohaLocalIB hb.le hp.le 0).map
    (isGoodRateFunction_alohaRateLIB b p 0) continuous_fst

end PoissonRefLDP

end Papers.arxiv_2301_08180
