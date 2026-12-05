module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2302_05568.GerberDickson

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Equivalence of the Gerber–Dickson and Compound Binomial Risk Processes

This module formalizes the equivalence between the discrete-time Gerber–Dickson risk process and
Gerber's compound binomial risk process (Section 1, Eq. `\label{Compound-binomial-process}` of
`arXiv:2302.05568v1`):

1. **Compound binomial capital process**:
   `compoundBinomialCapital u N X t = u + t - ∑_{j < N(t)} X_j`.
2. **Binomial counting process and i.i.d. thinned claims**:
   When `R_j` are i.i.d. `Ber(1, 0, p)` indicators independent of an i.i.d. claim sequence `X_j`
   with law `μ_X`, the counting process `N(t) = ∑_{j < t} R_j` has law `Bin(t, p)` at every time
   `t`, the thinned claims `Y_j = R_j * X_j` are i.i.d. with common law
   `(1 - p) • δ_0 + p • μ_X`, and `gerberDicksonCapital u Y t` has the same distribution as
   `compoundBinomialCapital u N X t` for every `t : ℕ`.

## Main declarations

* `Papers.arxiv_2302_05568.compoundBinomialCapital`,
  `Papers.arxiv_2302_05568.compoundBinomialCapital_def`
* `Papers.arxiv_2302_05568.hasLaw_sum_bernoulli_range`,
  `Papers.arxiv_2302_05568.iIndepFun_mul_of_indepFun`,
  `Papers.arxiv_2302_05568.hasLaw_bernoulli_mul`,
  `Papers.arxiv_2302_05568.identDistrib_gerberDicksonCapital_compoundBinomialCapital`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 1 (`\label{Compound-binomial-process}`): `compoundBinomialCapital`,
    `hasLaw_sum_bernoulli_range`, `iIndepFun_mul_of_indepFun`, `hasLaw_bernoulli_mul`,
    `identDistrib_gerberDicksonCapital_compoundBinomialCapital`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Papers.arxiv_2302_05568

section CompoundBinomial

/-- Capital at discrete time `t` in the compound binomial risk process
(Eq. `\label{Compound-binomial-process}`): `U(t) = u + t - ∑_{j < N(t)} X_j`. -/
def compoundBinomialCapital {Ω : Type*} (u : ℕ) (N : ℕ → Ω → ℕ) (X : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) : ℤ :=
  (u : ℤ) + (t : ℤ) - ∑ j ∈ Finset.range (N t ω), (X j ω : ℤ)

/-- Definitional unfolding of `compoundBinomialCapital`. -/
theorem compoundBinomialCapital_def {Ω : Type*} (u : ℕ) (N : ℕ → Ω → ℕ) (X : ℕ → Ω → ℕ)
    (t : ℕ) (ω : Ω) :
    compoundBinomialCapital u N X t ω =
      (u : ℤ) + (t : ℤ) - ∑ j ∈ Finset.range (N t ω), (X j ω : ℤ) :=
  rfl

/-- Measurability of `compoundBinomialCapital u N X t` when `N t` and all `X j` are measurable. -/
theorem measurable_compoundBinomialCapital {Ω : Type*} [MeasurableSpace Ω] (u : ℕ)
    {N : ℕ → Ω → ℕ} {X : ℕ → Ω → ℕ} {t : ℕ} (hN : Measurable (N t))
    (hX : ∀ j, Measurable (X j)) :
    Measurable (compoundBinomialCapital u N X t) := by
  unfold compoundBinomialCapital
  refine Measurable.sub measurable_const ?_
  have hprod : Measurable (fun p : Ω × ℕ ↦ ∑ j ∈ Finset.range p.2, (X j p.1 : ℤ)) :=
    measurable_from_prod_countable_left (f := fun (p : Ω × ℕ) ↦
      ∑ j ∈ Finset.range p.2, (X j p.1 : ℤ)) fun n ↦
        Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_from_top.comp (hX j)
  exact hprod.comp (measurable_id.prodMk hN)

/-- The counting process `N(t) = ∑_{j < t} R_j` of i.i.d. `Ber(1, 0, p)` indicators has law
`binomial t p` for every `t : ℕ`. -/
theorem hasLaw_sum_bernoulli_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R : ℕ → Ω → ℕ} {p : unitInterval} (hR_indep : iIndepFun R P)
    (hR_law : ∀ j, HasLaw (R j) (bernoulliMeasure (1 : ℕ) 0 p) P) (t : ℕ) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range t, R j ω) (binomial t p) P := by
  have hind : iIndepFun (fun i : Fin t ↦ R i.1) P := hR_indep.precomp Fin.val_injective
  have hfin := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind (fun i ↦ hR_law i.1)
  rw [Fintype.card_fin] at hfin
  have hsum_eq : (fun ω ↦ ∑ i : Fin t, R i.1 ω) = (fun ω ↦ ∑ j ∈ Finset.range t, R j ω) := by
    ext ω
    exact Fin.sum_univ_eq_sum_range (fun j ↦ R j ω) t
  rwa [hsum_eq] at hfin

/-- Pairwise coordinate independence of `(R_j, X_j)` and mutual independence of `Y_j = R_j * X_j`
when `R` and `X` are independent sequences of mutually independent random variables. -/
theorem iIndepFun_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R X : ℕ → Ω → ℕ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_indep : iIndepFun R P)
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hRX_indep : IndepFun (fun ω j ↦ R j ω) (fun ω j ↦ X j ω) P) :
    iIndepFun (fun j ω ↦ R j ω * X j ω) P := by
  have hpair : iIndepFun (fun j ω ↦ (R j ω, X j ω)) P := by
    rw [iIndepFun_iff_finset]
    intro s
    change iIndepFun (fun (j : s) ω ↦ (R j.1 ω, X j.1 ω)) P
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun j : s ↦ ((hR_meas j.1).prodMk (hX_meas j.1)).aemeasurable)]
    refine Measure.ext_of_singleton fun g ↦ ?_
    have hmap_lhs : P.map (fun ω (j : s) ↦ (R j.1 ω, X j.1 ω)) {g} =
        P {ω | (fun j : s ↦ (R j.1 ω, X j.1 ω)) = g} := by
      rw [Measure.map_apply (measurable_pi_iff.mpr fun j ↦ (hR_meas j.1).prodMk (hX_meas j.1))
        (measurableSet_singleton g)]
      rfl
    have hset_eq : {ω | (fun j : s ↦ (R j.1 ω, X j.1 ω)) = g} =
        ((fun ω j ↦ R j ω) ⁻¹' {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).1}) ∩
          ((fun ω j ↦ X j ω) ⁻¹' {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).2}) := by
      ext ω
      simp [funext_iff, Prod.ext_iff, forall_and]
    have hmeas_Rset : MeasurableSet {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).1} := by
      have heq : {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).1} =
          ⋂ j : s, (fun f : ℕ → ℕ ↦ f j.1) ⁻¹' {(g j).1} := by
        ext f; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ measurable_pi_apply j.1 (measurableSet_singleton _)
    have hmeas_Xset : MeasurableSet {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).2} := by
      have heq : {f : ℕ → ℕ | ∀ j : s, f j.1 = (g j).2} =
          ⋂ j : s, (fun f : ℕ → ℕ ↦ f j.1) ⁻¹' {(g j).2} := by
        ext f; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ measurable_pi_apply j.1 (measurableSet_singleton _)
    have hsplit : P {ω | (fun j : s ↦ (R j.1 ω, X j.1 ω)) = g} =
        P (⋂ j : s, R j.1 ⁻¹' {(g j).1}) * P (⋂ j : s, X j.1 ⁻¹' {(g j).2}) := by
      rw [hset_eq, hRX_indep.measure_inter_preimage_eq_mul _ _ hmeas_Rset hmeas_Xset]
      congr 1 <;> · congr 1; ext ω; simp
    have hR_prod : P (⋂ j : s, R j.1 ⁻¹' {(g j).1}) = ∏ j : s, P (R j.1 ⁻¹' {(g j).1}) :=
      (hR_indep.precomp Subtype.coe_injective).meas_iInter
        (fun j ↦ ⟨{(g j).1}, measurableSet_singleton _, rfl⟩)
    have hX_prod : P (⋂ j : s, X j.1 ⁻¹' {(g j).2}) = ∏ j : s, P (X j.1 ⁻¹' {(g j).2}) :=
      (hX_indep.precomp Subtype.coe_injective).meas_iInter
        (fun j ↦ ⟨{(g j).2}, measurableSet_singleton _, rfl⟩)
    have hpair_prod : ∀ j : s, P (R j.1 ⁻¹' {(g j).1}) * P (X j.1 ⁻¹' {(g j).2}) =
        (P.map (fun ω ↦ (R j.1 ω, X j.1 ω))) {g j} := fun j ↦ by
      have hind_j : IndepFun (R j.1) (X j.1) P :=
        hRX_indep.comp (measurable_pi_apply j.1) (measurable_pi_apply j.1)
      have heq_j : (fun ω ↦ (R j.1 ω, X j.1 ω)) ⁻¹' {g j} =
          R j.1 ⁻¹' {(g j).1} ∩ X j.1 ⁻¹' {(g j).2} := by
        ext ω; simp [Prod.ext_iff]
      rw [Measure.map_apply ((hR_meas j.1).prodMk (hX_meas j.1)) (measurableSet_singleton _),
        heq_j, hind_j.measure_inter_preimage_eq_mul _ _
          (measurableSet_singleton _) (measurableSet_singleton _)]
    have hpi_rhs : (Measure.pi (fun j : s ↦ P.map (fun ω ↦ (R j.1 ω, X j.1 ω)))) {g} =
        ∏ j : s, (P.map (fun ω ↦ (R j.1 ω, X j.1 ω))) {g j} := by
      have hsing : ({g} : Set (s → ℕ × ℕ)) = Set.univ.pi (fun j : s ↦ {g j}) := by
        ext f; simp [funext_iff]
      rw [hsing, Measure.pi_pi]
    rw [hmap_lhs, hsplit, hR_prod, hX_prod, ← Finset.prod_mul_distrib]
    simp_rw [hpair_prod]
    exact hpi_rhs.symm
  exact hpair.comp (fun _ p ↦ p.1 * p.2) (fun _ ↦ measurable_fst.mul measurable_snd)

/-- Law of a thinned claim `Y_j = R_j * X_j` when `R_j ~ Ber(1, 0, p)` and `X_j ~ μ_X` are
independent: `Law(R_j * X_j) = (bernoulliMeasure 1 0 p).bind (fun r ↦ μ_X.map (r * ·))`. -/
theorem hasLaw_bernoulli_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R X : Ω → ℕ} {μX : Measure ℕ} {p : unitInterval}
    (hR : HasLaw R (bernoulliMeasure (1 : ℕ) 0 p) P) (hX : HasLaw X μX P)
    (hRX : IndepFun R X P) :
    HasLaw (fun ω ↦ R ω * X ω)
      ((bernoulliMeasure (1 : ℕ) 0 p).bind (fun r ↦ μX.map (r * ·))) P := by
  let mulFn : ℕ × ℕ → ℕ := fun q ↦ q.1 * q.2
  have hmul_meas : Measurable mulFn := measurable_fst.mul measurable_snd
  have hm : AEMeasurable (fun ω ↦ R ω * X ω) P :=
    hmul_meas.aemeasurable.comp_aemeasurable (hR.aemeasurable.prodMk hX.aemeasurable)
  refine ⟨hm, ?_⟩
  have hprod : P.map (fun ω ↦ (R ω, X ω)) =
      (bernoulliMeasure (1 : ℕ) 0 p).prod μX := by
    rw [hRX.map_prod_eq_prod_map_map hR.aemeasurable hX.aemeasurable, hR.map_eq, hX.map_eq]
  have hcomp : (fun ω ↦ R ω * X ω) = mulFn ∘ fun ω ↦ (R ω, X ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable
    (hR.aemeasurable.prodMk hX.aemeasurable), hprod]
  ext s hs
  rw [Measure.map_apply hmul_meas hs,
    Measure.prod_apply (hmul_meas hs),
    Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  rw [Measure.map_apply measurable_from_top hs]
  rfl

private lemma identDistrib_sum_subset_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {μX : Measure ℕ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) μX P) (s : Finset ℕ) :
    IdentDistrib (fun ω ↦ ∑ j ∈ s, X j ω) (fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) P P := by
  have h1_meas : Measurable (fun ω ↦ ∑ j ∈ s, X j ω) :=
    Finset.measurable_sum s fun j _ ↦ hX_meas j
  have h2_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) :=
    Finset.measurable_sum (Finset.range s.card) fun j _ ↦ hX_meas j
  refine ⟨h1_meas.aemeasurable, h2_meas.aemeasurable, ?_⟩
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let e' : Fin s.card ≃ Finset.range s.card := (Fintype.equivFinOfCardEq (by simp)).symm
  have hmap_s : P.map (fun ω (i : Fin s.card) ↦ X (e i).1 ω) =
      Measure.pi (fun _ : Fin s.card ↦ μX) := by
    have hcomp : iIndepFun (fun (i : Fin s.card) ↦ X (e i).1) P :=
      hX_indep.precomp (fun i j hij ↦ e.injective (Subtype.ext hij))
    rw [hcomp.map_fun_eq_pi_map (fun i ↦ (hX_meas (e i).1).aemeasurable)]
    congr 1; funext i; exact (hX_law (e i).1).map_eq
  have hmap_r : P.map (fun ω (i : Fin s.card) ↦ X (e' i).1 ω) =
      Measure.pi (fun _ : Fin s.card ↦ μX) := by
    have hcomp : iIndepFun (fun (i : Fin s.card) ↦ X (e' i).1) P :=
      hX_indep.precomp (fun i j hij ↦ e'.injective (Subtype.ext hij))
    rw [hcomp.map_fun_eq_pi_map (fun i ↦ (hX_meas (e' i).1).aemeasurable)]
    congr 1; funext i; exact (hX_law (e' i).1).map_eq
  let sumFn : (Fin s.card → ℕ) → ℕ := fun v ↦ ∑ i : Fin s.card, v i
  have hsum_meas : Measurable sumFn :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hf1 : (fun ω ↦ ∑ j ∈ s, X j ω) = sumFn ∘ (fun ω (i : Fin s.card) ↦ X (e i).1 ω) := by
    ext ω; dsimp [sumFn]
    rw [← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp e (fun j : s ↦ X j.1 ω)).symm
  have hf2 : (fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) =
      sumFn ∘ (fun ω (i : Fin s.card) ↦ X (e' i).1 ω) := by
    ext ω; dsimp [sumFn]
    rw [← Finset.sum_coe_sort (Finset.range s.card)]
    exact (Equiv.sum_comp e' (fun j : Finset.range s.card ↦ X j.1 ω)).symm
  rw [hf1, hf2, ← Measure.map_map hsum_meas (measurable_pi_iff.mpr fun i ↦ hX_meas (e i).1),
    ← Measure.map_map hsum_meas (measurable_pi_iff.mpr fun i ↦ hX_meas (e' i).1),
    hmap_s, hmap_r]

private lemma measurableSet_filter_eq {n : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    MeasurableSet {r : ℕ → ℕ | (Finset.range n).filter (fun j ↦ r j = 1) = s} := by
  have heq : {r : ℕ → ℕ | (Finset.range n).filter (fun j ↦ r j = 1) = s} =
      ⋂ j ∈ Finset.range n,
        if j ∈ s then {r : ℕ → ℕ | r j = 1} else {r : ℕ → ℕ | r j ≠ 1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
    constructor
    · intro h j hj
      by_cases hjs : j ∈ s
      · rw [ite_eq_left hjs]; exact ((h j).mpr hjs).2
      · rw [ite_eq_right hjs]; exact fun h1 ↦ hjs ((h j).mp ⟨hj, h1⟩)
    · intro h j
      constructor
      · rintro ⟨hj, h1⟩
        by_contra hjs; have := h j hj; rw [ite_eq_right hjs] at this; exact this h1
      · intro hjs
        have hj := hs hjs; have := h j hj; rw [ite_eq_left hjs] at this; exact ⟨hj, this⟩
  rw [heq]
  exact MeasurableSet.biInter (Finset.range n).countable_toSet fun j _ ↦ by
    split_ifs
    · exact measurable_pi_apply j (measurableSet_singleton 1)
    · exact (measurable_pi_apply j (measurableSet_singleton 1)).compl

private lemma measurable_filter_eq_one (n : ℕ) :
    Measurable (fun (r : ℕ → ℕ) ↦ (Finset.range n).filter (fun j ↦ r j = 1)) := by
  classical
  intro B _
  have hpre : (fun r : ℕ → ℕ ↦ (Finset.range n).filter (fun j ↦ r j = 1)) ⁻¹' B =
      ⋃ s ∈ (Finset.range n).powerset.filter (· ∈ B),
        {r : ℕ → ℕ | (Finset.range n).filter (fun j ↦ r j = 1) = s} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq]
    exact ⟨fun hr ↦ ⟨_, ⟨Finset.filter_subset _ _, hr⟩, rfl⟩,
      fun ⟨_, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB⟩
  rw [hpre]
  exact MeasurableSet.biUnion
    ((Finset.range n).powerset.filter (· ∈ B)).countable_toSet fun s hs ↦
      measurableSet_filter_eq s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)

/-- Equivalence of the Gerber–Dickson risk process and the compound binomial risk process
(Section 1, Eq. `\label{Compound-binomial-process}`): if `R_j` are `{0, 1}`-valued indicators
independent of i.i.d. claims `X_j`, with `N(t) = ∑_{j < t} R_j` and `Y_j = R_j X_j`, then
`gerberDicksonCapital u Y t` and `compoundBinomialCapital u N X t` have the same distribution for
every `t : ℕ`. -/
theorem identDistrib_gerberDicksonCapital_compoundBinomialCapital {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R X : ℕ → Ω → ℕ} {μX : Measure ℕ}
    (hR_meas : ∀ j, Measurable (R j)) (hR_bool : ∀ j ω, R j ω = 0 ∨ R j ω = 1)
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) μX P)
    (hRX_indep : IndepFun (fun ω j ↦ R j ω) (fun ω j ↦ X j ω) P)
    (u t : ℕ) :
    IdentDistrib
      (gerberDicksonCapital u (fun j ω ↦ R j ω * X j ω) t)
      (compoundBinomialCapital u (fun s ω ↦ ∑ j ∈ Finset.range s, R j ω) X t) P P := by
  classical
  let Y : ℕ → Ω → ℕ := fun j ω ↦ R j ω * X j ω
  let N : ℕ → Ω → ℕ := fun s ω ↦ ∑ j ∈ Finset.range s, R j ω
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hR_meas j).mul (hX_meas j)
  have hN_meas : Measurable (N t) := Finset.measurable_sum (Finset.range t) fun j _ ↦ hR_meas j
  have hCB_meas : Measurable (compoundBinomialCapital u N X t) :=
    measurable_compoundBinomialCapital u hN_meas hX_meas
  refine ⟨(measurable_gerberDicksonCapital u hY_meas t).aemeasurable, hCB_meas.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_gerberDicksonCapital u hY_meas t) hA,
    Measure.map_apply hCB_meas hA]
  let activeSet : Ω → Finset ℕ := fun ω ↦ (Finset.range t).filter (fun j ↦ R j ω = 1)
  have hR_fun : Measurable (fun ω j ↦ R j ω) := measurable_pi_iff.mpr hR_meas
  have hpart : ∀ s : Finset ℕ, s ∈ (Finset.range t).powerset →
      MeasurableSet {ω | activeSet ω = s} := fun s hs_mem ↦
    hR_fun (measurableSet_filter_eq s (Finset.mem_powerset.mp hs_mem))
  have hdisj : Set.PairwiseDisjoint ((Finset.range t).powerset : Set (Finset ℕ))
      (fun s ↦ {ω | activeSet ω = s}) := fun s₁ _ s₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : ⋃ s ∈ (Finset.range t).powerset, {ω | activeSet ω = s} = Set.univ := by
    ext ω; simp [activeSet, Finset.filter_subset]
  have hsplit_meas : ∀ E : Set Ω, MeasurableSet E →
      P E = ∑ s ∈ (Finset.range t).powerset, P (E ∩ {ω | activeSet ω = s}) := fun E hE ↦ by
    have hEq : E = ⋃ s ∈ (Finset.range t).powerset, (E ∩ {ω | activeSet ω = s}) := by
      rw [← Set.inter_iUnion₂, huniv, Set.inter_univ]
    conv_lhs => rw [hEq]
    exact measure_biUnion_finset
      (fun s₁ hs₁ s₂ hs₂ hne ↦
        (hdisj hs₁ hs₂ hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun s hs ↦ hE.inter (hpart s hs))
  rw [hsplit_meas _ (measurable_gerberDicksonCapital u hY_meas t hA),
    hsplit_meas _ (hCB_meas hA)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hL : gerberDicksonCapital u Y t ⁻¹' A ∩ {ω | activeSet ω = s} =
      {ω | ((u : ℤ) + (t : ℤ) - ((∑ j ∈ s, X j ω : ℕ) : ℤ)) ∈ A} ∩ {ω | activeSet ω = s} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr_left fun hact ↦ ?_
    have hsum : ∑ j ∈ Finset.range t, (Y j ω : ℤ) = ((∑ j ∈ s, X j ω : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← hact, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hR_bool j ω with h0 | h1
      · simp [Y, h0]
      · simp [Y, h1]
    rw [gerberDicksonCapital_def, hsum]
  have hR_eq : compoundBinomialCapital u N X t ⁻¹' A ∩ {ω | activeSet ω = s} =
      {ω | ((u : ℤ) + (t : ℤ) - ((∑ j ∈ Finset.range s.card, X j ω : ℕ) : ℤ)) ∈ A} ∩
        {ω | activeSet ω = s} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine and_congr_left fun hact ↦ ?_
    have hN : N t ω = s.card := by
      rw [← hact, Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hR_bool j ω with h0 | h1
      · simp [h0]
      · simp [h1]
    simp [compoundBinomialCapital, hN, Nat.cast_sum]
  rw [hL, hR_eq]
  have hind_s : IndepFun (fun ω ↦ ∑ j ∈ s, X j ω) (fun ω ↦ activeSet ω) P :=
    hRX_indep.symm.comp (Finset.measurable_sum s fun j _ ↦ measurable_pi_apply j)
      (measurable_filter_eq_one t)
  have hind_r : IndepFun (fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) (fun ω ↦ activeSet ω) P :=
    hRX_indep.symm.comp
      (Finset.measurable_sum (Finset.range s.card) fun j _ ↦ measurable_pi_apply j)
      (measurable_filter_eq_one t)
  let B : Set ℕ := {k : ℕ | ((u : ℤ) + (t : ℤ) - (k : ℤ)) ∈ A}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hP1 : P ({ω | ((u : ℤ) + (t : ℤ) - ((∑ j ∈ s, X j ω : ℕ) : ℤ)) ∈ A} ∩
      {ω | activeSet ω = s}) =
      P ((fun ω ↦ ∑ j ∈ s, X j ω) ⁻¹' B) * P {ω | activeSet ω = s} :=
    hind_s.measure_inter_preimage_eq_mul B {s} hB (measurableSet_singleton s)
  have hP2 : P ({ω | ((u : ℤ) + (t : ℤ) - ((∑ j ∈ Finset.range s.card, X j ω : ℕ) : ℤ)) ∈ A} ∩
      {ω | activeSet ω = s}) =
      P ((fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) ⁻¹' B) * P {ω | activeSet ω = s} :=
    hind_r.measure_inter_preimage_eq_mul B {s} hB (measurableSet_singleton s)
  rw [hP1, hP2]
  congr 1
  have hid := identDistrib_sum_subset_of_iIndepFun hX_meas hX_indep hX_law s
  have h1m : Measurable (fun ω ↦ ∑ j ∈ s, X j ω) := Finset.measurable_sum s fun j _ ↦ hX_meas j
  have h2m : Measurable (fun ω ↦ ∑ j ∈ Finset.range s.card, X j ω) :=
    Finset.measurable_sum (Finset.range s.card) fun j _ ↦ hX_meas j
  rw [← Measure.map_apply h1m hB, ← Measure.map_apply h2m hB, hid.map_eq]

end CompoundBinomial

end Papers.arxiv_2302_05568
