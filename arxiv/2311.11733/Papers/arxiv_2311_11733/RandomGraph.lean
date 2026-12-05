module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", arXiv:2311.11733 (v1),
https://arxiv.org/abs/2311.11733 (CC-BY-4.0). Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2311_11733.Defs
public import TauCeti.Combinatorics.SimpleGraph.Measurable
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Sym.Card

/-!
# Binomial Random Graph `G(n, p)`, Concentration, and the Lovász Local Lemma

Probabilistic infrastructure for Ghurumuruhan Ganesan,
"Linearity Property of Unique Colourings in Random Graphs", `arXiv:2311.11733v1`:

1. **Edge-indicator representation of `G(V, p)`**: identification of Mathlib's
   `SimpleGraph.binomialRandom V p` (`G(V, p)`) on finite vertex types with the pushforward of the
   homogeneous Bernoulli product measure on `NonDiagPair V → Bool`, mutually independent Bernoulli
   edge indicators `edgeIndicator`, and measure-preserving restriction
   `G ↦ G.comap ι` onto induced vertex subsets.
2. **Bernoulli deviation estimate and degree concentration**: two-sided `2 * exp(-(γ^2 / 4) *
θ_r)` concentration
   for sums of independent Bernoulli random variables (`0 < γ ≤ 1 / 2`), incident-edge degree
   expansion in `G(Fin n, p)`, two-sided vertex degree concentration `degreeConcentrationEvent`,
   and upper degree concentration `upperDegreeEvent`.
3. **Undirected Lovász Local Lemma and uniform random `q`-colourings**:
   `IsDependencyGraph` on `SimpleGraph (Fin t)`, `lovasz_local_lemma`, and the
   product uniform colouring measure `uniformColoringMeasure V q` (`ℙ_X`) with exact finite
   counting probabilities and coordinate-support dependency graphs.

## Main declarations

- `Papers.arxiv_2311_11733.NonDiagPair`,
  `Papers.arxiv_2311_11733.edgeIndicator`,
  `Papers.arxiv_2311_11733.edgeIndicator_prob_one_and_zero`,
  `Papers.arxiv_2311_11733.iIndepFun_edgeIndicator`,
  `Papers.arxiv_2311_11733.measurePreserving_comap_binomialRandom`
- `Papers.arxiv_2311_11733.indep_unit_sum_concentration`,
  `Papers.arxiv_2311_11733.bernoulli_sum_concentration`,
  `Papers.arxiv_2311_11733.degreeConcentrationEvent`,
  `Papers.arxiv_2311_11733.prob_degreeConcentrationEvent_ge`,
  `Papers.arxiv_2311_11733.upperDegreeEvent`,
  `Papers.arxiv_2311_11733.prob_upperDegreeEvent_ge`
- `Papers.arxiv_2311_11733.IsDependencyGraph`,
  `Papers.arxiv_2311_11733.lovasz_local_lemma`,
  `Papers.arxiv_2311_11733.uniformColoringMeasure`,
  `Papers.arxiv_2311_11733.isDependencyGraph_uniformColoring_of_support`

## Source correspondence

- `con_col24.tex:383-388`, `\label{x_dist}`: `edgeIndicator`,
  `edgeIndicator_prob_one_and_zero`, `iIndepFun_edgeIndicator`.
- `con_col24.tex:427-431`, `\label{conc_est_f}`: `bernoulli_sum_concentration`.
- `con_col24.tex:446-451`, `\label{deg_est}`: `degreeConcentrationEvent`,
  `prob_degreeConcentrationEvent_ge`.
- `con_col24.tex:510-512`, `\label{local}`: `IsDependencyGraph`, `lovasz_local_lemma`.
- `con_col24.tex:584-591`, `\label{deg_estax}`: `upperDegreeEvent`, `prob_upperDegreeEvent_ge`,
  `uniformColoringMeasure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_11733

open Finset Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset SimpleGraph

/-! ### 1. Binomial Random Graph `G(V, p)` and Independent Edge Indicators -/

section BinomialRandomGraph

/-- The edge index type of the complete graph on `V`: unordered non-diagonal vertex pairs. -/
abbrev NonDiagPair (V : Type*) : Type _ :=
  {e : Sym2 V // ¬ e.IsDiag}

/-- Canonical equivalence between Boolean assignments on `NonDiagPair V` and `SimpleGraph V`. -/
noncomputable def edgeConfigEquiv (V : Type*) : (NonDiagPair V → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩
      · simp [huv, hval]
      · simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp
    · classical
      simp only [huv, ne_eq, not_false_eq_true, exists_true_left, mem_edgeSet, decide_eq_true_eq]

@[simp]
theorem edgeConfigEquiv_adj {V : Type*} (ω : NonDiagPair V → Bool) (u v : V) :
    (edgeConfigEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  Iff.rfl

@[simp]
theorem edgeConfigEquiv_symm_apply_eq_true {V : Type*} (G : SimpleGraph V) (e : NonDiagPair V) :
    (edgeConfigEquiv V).symm G e = true ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [edgeConfigEquiv]

/-- Measurable equivalence between Boolean edge configurations and `SimpleGraph V` on finite `V`. -/
noncomputable def edgeConfigMeasurableEquiv (V : Type*) [Finite V] :
    (NonDiagPair V → Bool) ≃ᵐ SimpleGraph V where
  toEquiv := edgeConfigEquiv V
  measurable_toFun := fun s _ ↦ (Set.toFinite (_ ⁻¹' s)).measurableSet
  measurable_invFun := fun s _ ↦ (Set.toFinite (_ ⁻¹' s)).measurableSet

/-- Homogeneous Bernoulli product measure on `ι → Bool` with parameter `p : unitInterval`. -/
noncomputable def edgeBernoulliProd (ι : Type*) (p : unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ : ι ↦ bernoulliMeasure true false p

theorem edgeBernoulliProd_def (ι : Type*) (p : unitInterval) :
    edgeBernoulliProd ι p = Measure.infinitePi fun _ : ι ↦ bernoulliMeasure true false p :=
  rfl

/-- `edgeBernoulliProd ι p` is a probability measure. -/
scoped instance instIsProbabilityMeasureEdgeBernoulliProd (ι : Type*) (p : unitInterval) :
    IsProbabilityMeasure (edgeBernoulliProd ι p) := by
  unfold edgeBernoulliProd
  infer_instance

/-- Edge-indicator random variable `Z(e)` on `SimpleGraph V`, taking value `1`
when `e ∈ G.edgeSet` and `0` otherwise. -/
noncomputable def edgeIndicator {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) : ℝ :=
  if (edgeConfigEquiv V).symm G e then 1 else 0

theorem edgeIndicator_def {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G = if (edgeConfigEquiv V).symm G e then 1 else 0 :=
  rfl

/-- `edgeIndicator e G = 1` if and only if `e.1 ∈ G.edgeSet`. -/
@[simp]
theorem edgeIndicator_eq_one_iff {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G = 1 ↔ e.1 ∈ G.edgeSet := by
  rw [edgeIndicator_def]
  split_ifs with h
  · simpa using (edgeConfigEquiv_symm_apply_eq_true G e).mp h
  · simp only [zero_ne_one, false_iff]
    exact fun hm ↦ h ((edgeConfigEquiv_symm_apply_eq_true G e).mpr hm)

/-- `edgeIndicator e G = 0` if and only if `e.1 ∉ G.edgeSet`. -/
@[simp]
theorem edgeIndicator_eq_zero_iff {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G = 0 ↔ e.1 ∉ G.edgeSet := by
  rw [edgeIndicator_def]
  split_ifs with h
  · simp only [one_ne_zero, false_iff, not_not]
    exact (edgeConfigEquiv_symm_apply_eq_true G e).mp h
  · simp only [true_iff]
    exact fun hm ↦ h ((edgeConfigEquiv_symm_apply_eq_true G e).mpr hm)

/-- Every `edgeIndicator` takes values in `[0, 1]`. -/
theorem edgeIndicator_mem_Icc {V : Type*} (e : NonDiagPair V) (G : SimpleGraph V) :
    edgeIndicator e G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeIndicator_def]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma edgeSet_ncard_eq_card_filter_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.edgeSet.ncard = #(Finset.univ.filter fun e : NonDiagPair V ↦
      (edgeConfigEquiv V).symm G e = true) := by
  classical
  let T : Finset (NonDiagPair V) :=
    Finset.univ.filter fun e : NonDiagPair V ↦ (edgeConfigEquiv V).symm G e = true
  have himg : G.edgeSet = Subtype.val '' (T : Set (NonDiagPair V)) := by
    ext e
    simp only [Set.mem_image, mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T]
    constructor
    · intro he
      exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩,
        (edgeConfigEquiv_symm_apply_eq_true G _).mpr he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (edgeConfigEquiv_symm_apply_eq_true G x).mp hx
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- On any finite vertex type `V`, Mathlib's `SimpleGraph.binomialRandom V p` (`G(V, p)`) equals
the pushforward of `edgeBernoulliProd (NonDiagPair V) p` along `edgeConfigMeasurableEquiv V`. -/
theorem binomialRandom_eq_map_edgeBernoulliProd (V : Type*) [Finite V] (p : unitInterval) :
    G(V, p) = (edgeBernoulliProd (NonDiagPair V) p).map (edgeConfigMeasurableEquiv V) := by
  classical
  cases nonempty_fintype V
  have hsingle : ∀ G : SimpleGraph V,
      G(V, p) {G} =
        (edgeBernoulliProd (NonDiagPair V) p).map (edgeConfigMeasurableEquiv V) {G} := by
    intro G
    rw [binomialRandom_singleton,
      Measure.map_apply (edgeConfigMeasurableEquiv V).measurable (measurableSet_singleton G)]
    have hpre : (edgeConfigMeasurableEquiv V) ⁻¹' ({G} : Set (SimpleGraph V)) =
        {(edgeConfigEquiv V).symm G} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      change edgeConfigEquiv V ω = G ↔ ω = (edgeConfigEquiv V).symm G
      exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
        fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
    rw [hpre, edgeBernoulliProd, Measure.infinitePi_singleton_of_fintype]
    have hfac : ∀ e : NonDiagPair V,
        bernoulliMeasure true false p {((edgeConfigEquiv V).symm G) e} =
          if (edgeConfigEquiv V).symm G e
            then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞) := by
      intro e
      cases hval : (edgeConfigEquiv V).symm G e
      · simp
      · simp
    simp_rw [hfac]
    let S : Finset (NonDiagPair V) :=
      Finset.univ.filter fun e ↦ (edgeConfigEquiv V).symm G e = true
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (NonDiagPair V)))
      (p := fun e : NonDiagPair V ↦ (edgeConfigEquiv V).symm G e = true)
      (f := fun e : NonDiagPair V ↦
        if (edgeConfigEquiv V).symm G e then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞))
    rw [← hsplit]
    have hp1 : (∏ x ∈ S,
        if (edgeConfigEquiv V).symm G x then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) =
        (toNNReal p : ℝ≥0∞) ^ #S := by
      calc
        _ = ∏ _x ∈ S, (toNNReal p : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have htrue : (edgeConfigEquiv V).symm G x = true := (Finset.mem_filter.mp hx).2
          simp [htrue]
        _ = (toNNReal p : ℝ≥0∞) ^ #S := Finset.prod_const _
    have hp2 : (∏ x ∈ Finset.univ.filter (fun e : NonDiagPair V ↦
          ¬ (edgeConfigEquiv V).symm G e = true),
        if (edgeConfigEquiv V).symm G x then (toNNReal p : ℝ≥0∞) else (toNNReal (σ p) : ℝ≥0∞)) =
        (toNNReal (σ p) : ℝ≥0∞) ^ ((Nat.card V).choose 2 - #S) := by
      have hcard_compl : #(Finset.univ.filter fun e : NonDiagPair V ↦
          ¬ (edgeConfigEquiv V).symm G e = true) = (Nat.card V).choose 2 - #S := by
        have htot : #S + #(Finset.univ.filter fun e : NonDiagPair V ↦
            ¬ (edgeConfigEquiv V).symm G e = true) = Fintype.card (NonDiagPair V) := by
          simpa [S] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (NonDiagPair V)))
            (p := fun e : NonDiagPair V ↦ (edgeConfigEquiv V).symm G e = true)
        rw [Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card] at htot
        omega
      calc
        _ = ∏ _x ∈ Finset.univ.filter (fun e : NonDiagPair V ↦
              ¬ (edgeConfigEquiv V).symm G e = true), (toNNReal (σ p) : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hfalse : (edgeConfigEquiv V).symm G x ≠ true := (Finset.mem_filter.mp hx).2
          simp [hfalse]
        _ = (toNNReal (σ p) : ℝ≥0∞) ^ #(Finset.univ.filter fun e : NonDiagPair V ↦
              ¬ (edgeConfigEquiv V).symm G e = true) := Finset.prod_const _
        _ = (toNNReal (σ p) : ℝ≥0∞) ^ ((Nat.card V).choose 2 - #S) := by rw [hcard_compl]
    rw [hp1, hp2, edgeSet_ncard_eq_card_filter_nonDiag]
  ext A _
  let sA : Finset (SimpleGraph V) := A.toFinite.toFinset
  have hU : A = ⋃ g ∈ sA, ({g} : Set (SimpleGraph V)) := by
    ext g
    simp [sA]
  rw [hU, measure_biUnion_finset (fun g _ g' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun g _ ↦ measurableSet_singleton g),
    measure_biUnion_finset (fun g _ g' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun g _ ↦ measurableSet_singleton g)]
  exact Finset.sum_congr rfl fun g _ ↦ hsingle g

/-- `(edgeConfigMeasurableEquiv V).symm` is measure-preserving from `G(V, p)` onto
`edgeBernoulliProd (NonDiagPair V) p`. -/
theorem measurePreserving_edgeConfigEquiv_symm (V : Type*) [Finite V] (p : unitInterval) :
    MeasurePreserving (edgeConfigMeasurableEquiv V).symm G(V, p)
      (edgeBernoulliProd (NonDiagPair V) p) := by
  refine ⟨(edgeConfigMeasurableEquiv V).symm.measurable, ?_⟩
  rw [binomialRandom_eq_map_edgeBernoulliProd,
    Measure.map_map (edgeConfigMeasurableEquiv V).symm.measurable
      (edgeConfigMeasurableEquiv V).measurable]
  have hid : (edgeConfigMeasurableEquiv V).symm ∘ (edgeConfigMeasurableEquiv V) = id := by
    funext ω
    exact (edgeConfigEquiv V).symm_apply_apply ω
  rw [hid, Measure.map_id]

/-- Marginal edge distribution: under `G(V, p)` on a finite vertex type `V`,
`ℙ(Z(e) = 1) = p` and `ℙ(Z(e) = 0) = 1 - p` (`p = 1 - ℙ(Z(e) = 0)`). -/
theorem edgeIndicator_prob_one_and_zero {V : Type*} [Finite V] (p : unitInterval)
    (e : NonDiagPair V) :
    G(V, p).real {G | edgeIndicator e G = 1} = (p : ℝ) ∧
      G(V, p).real {G | edgeIndicator e G = 0} = 1 - (p : ℝ) := by
  have hmp := measurePreserving_edgeConfigEquiv_symm V p
  have heval :=
    Measure.infinitePi_map_eval (fun _ : NonDiagPair V ↦ bernoulliMeasure true false p) e
  constructor
  · have hmeasB : MeasurableSet ((fun ω : NonDiagPair V → Bool ↦ ω e) ⁻¹' ({true} : Set Bool)) :=
      (measurable_pi_apply e) (measurableSet_singleton true)
    have hpre : {G : SimpleGraph V | edgeIndicator e G = 1} =
        (edgeConfigMeasurableEquiv V).symm ⁻¹'
          ((fun ω : NonDiagPair V → Bool ↦ ω e) ⁻¹' ({true} : Set Bool)) := by
      ext G
      change edgeIndicator e G = 1 ↔ (edgeConfigEquiv V).symm G e = true
      rw [edgeIndicator_eq_one_iff, edgeConfigEquiv_symm_apply_eq_true]
    rw [hpre, measureReal_def,
      ← Measure.map_apply (edgeConfigMeasurableEquiv V).symm.measurable hmeasB,
      hmp.map_eq, edgeBernoulliProd,
      ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton true), heval]
    simp
  · have hmeasB : MeasurableSet ((fun ω : NonDiagPair V → Bool ↦ ω e) ⁻¹' ({false} : Set Bool)) :=
      (measurable_pi_apply e) (measurableSet_singleton false)
    have hpre : {G : SimpleGraph V | edgeIndicator e G = 0} =
        (edgeConfigMeasurableEquiv V).symm ⁻¹'
          ((fun ω : NonDiagPair V → Bool ↦ ω e) ⁻¹' ({false} : Set Bool)) := by
      ext G
      change edgeIndicator e G = 0 ↔ (edgeConfigEquiv V).symm G e = false
      rw [edgeIndicator_eq_zero_iff, Bool.eq_false_iff, ne_eq, edgeConfigEquiv_symm_apply_eq_true]
    rw [hpre, measureReal_def,
      ← Measure.map_apply (edgeConfigMeasurableEquiv V).symm.measurable hmeasB,
      hmp.map_eq, edgeBernoulliProd,
      ← Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton false), heval]
    simp

/-- Expected value `𝔼[Z(e)] = p` of each edge indicator under `G(V, p)`. -/
@[simp]
theorem integral_edgeIndicator {V : Type*} [Finite V] (p : unitInterval) (e : NonDiagPair V) :
    ∫ G, edgeIndicator e G ∂G(V, p) = (p : ℝ) := by
  have hind : edgeIndicator e =
      {G : SimpleGraph V | edgeIndicator e G = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext G
    by_cases h1 : edgeIndicator e G = 1
    · rw [h1, Set.indicator_of_mem h1]
    · have h0 : edgeIndicator e G = 0 := by
        rw [edgeIndicator_def] at h1 ⊢
        split_ifs at h1 ⊢
        · exact absurd rfl h1
        · rfl
      rw [h0, Set.indicator_of_notMem h1]
  rw [hind, integral_indicator_const _ (Set.toFinite _).measurableSet,
    smul_eq_mul, mul_one, (edgeIndicator_prob_one_and_zero p e).1]

/-- Mutual independence of `{Z(e)}_{e ∈ E(K_V)}` under `G(V, p)` (`con_col24.tex:383`). -/
theorem iIndepFun_edgeIndicator (V : Type*) [Finite V] (p : unitInterval) :
  iIndepFun (edgeIndicator (V := V)) G(V, p) := by
  have hmp := measurePreserving_edgeConfigEquiv_symm V p
  let g : NonDiagPair V → (NonDiagPair V → Bool) → ℝ :=
    fun e ω ↦ if ω e then (1 : ℝ) else 0
  have hind_bool : iIndepFun g (edgeBernoulliProd (NonDiagPair V) p) := by
    unfold edgeBernoulliProd
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : NonDiagPair V ↦ bernoulliMeasure true false p)).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_bool ⊢
  intro s sets hsets
  have hpre_i : ∀ i : NonDiagPair V,
      edgeIndicator i ⁻¹' sets i =
        (edgeConfigMeasurableEquiv V).symm ⁻¹' (g i ⁻¹' sets i) := fun _ ↦ rfl
  have hpre_inter : (⋂ i ∈ s, edgeIndicator i ⁻¹' sets i) =
      (edgeConfigMeasurableEquiv V).symm ⁻¹' (⋂ i ∈ s, g i ⁻¹' sets i) := by
    ext G
    simp [hpre_i]
  have hm_g : ∀ i ∈ s, MeasurableSet (g i ⁻¹' sets i) := fun i _ ↦
    (Set.toFinite (g i ⁻¹' sets i)).measurableSet
  have hm_inter : MeasurableSet (⋂ i ∈ s, g i ⁻¹' sets i) := by
    simpa using MeasurableSet.biInter s.countable_toSet hm_g
  rw [hpre_inter, ← Measure.map_apply hmp.measurable hm_inter, hmp.map_eq, hind_bool s hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre_i i, ← Measure.map_apply hmp.measurable (hm_g i hi), hmp.map_eq]

/-- Restricting `G(V, p)` along an injective vertex map `ι : W ↪ V` is measure-preserving onto
`G(W, p)`. -/
theorem measurePreserving_comap_binomialRandom {V W : Type*} [Finite V] [Finite W]
    (p : unitInterval) (ι : W ↪ V) :
    MeasurePreserving (fun G : SimpleGraph V ↦ G.comap ι) G(V, p) G(W, p) := by
  classical
  refine ⟨SimpleGraph.measurable_comap ι, ?_⟩
  let emb : NonDiagPair W ↪ NonDiagPair V :=
    ⟨fun e ↦ ⟨e.1.map ι, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => simpa [Sym2.mk_isDiag_iff, ι.injective.eq_iff] using he⟩,
      fun e₁ e₂ h ↦ Subtype.ext (Sym2.map.injective ι.injective (congrArg Subtype.val h))⟩
  let S : Set (NonDiagPair V) := Set.range emb
  let eqv : NonDiagPair W ≃ S := Equiv.ofInjective emb emb.injective
  let reindex : (S → Bool) → (NonDiagPair W → Bool) := fun f e ↦ f (eqv e)
  have hreindex_eq : reindex =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : NonDiagPair W ↦ Bool) eqv.symm) := by
    funext f eW
    have happ := Equiv.piCongrLeft_apply_apply (fun _ : NonDiagPair W ↦ Bool) eqv.symm f (eqv eW)
    rw [Equiv.symm_apply_apply] at happ
    exact happ.symm
  have hpull : (fun G : SimpleGraph V ↦ G.comap ι) =
      (edgeConfigMeasurableEquiv W) ∘ reindex ∘
        S.domRestrict ∘ (edgeConfigMeasurableEquiv V).symm := by
    ext G u v
    by_cases huv : u = v
    · subst huv
      simp
    · have hnd : ¬ (s(u, v)).IsDiag := Sym2.mk_isDiag_iff.not.mpr huv
      let eW : NonDiagPair W := ⟨s(u, v), hnd⟩
      change G.Adj (ι u) (ι v) ↔
        (edgeConfigEquiv W (reindex (S.domRestrict ((edgeConfigEquiv V).symm G)))).Adj u v
      rw [edgeConfigEquiv_adj]
      simp only [huv, ne_eq, not_false_eq_true, exists_true_left]
      change G.Adj (ι u) (ι v) ↔ (edgeConfigEquiv V).symm G (emb eW) = true
      rw [edgeConfigEquiv_symm_apply_eq_true]
      change G.Adj (ι u) (ι v) ↔ Sym2.map ι s(u, v) ∈ G.edgeSet
      simp
  have hm1 : Measurable (edgeConfigMeasurableEquiv W) := (edgeConfigMeasurableEquiv W).measurable
  have hm2 : Measurable reindex := by
    rw [hreindex_eq]
    exact (MeasurableEquiv.piCongrLeft (fun _ : NonDiagPair W ↦ Bool) eqv.symm).measurable
  have hm3 : Measurable (S.domRestrict : (NonDiagPair V → Bool) → (S → Bool)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hm4 : Measurable (edgeConfigMeasurableEquiv V).symm :=
    (edgeConfigMeasurableEquiv V).symm.measurable
  rw [hpull, ← Measure.map_map hm1 (hm2.comp (hm3.comp hm4)),
    ← Measure.map_map hm2 (hm3.comp hm4), ← Measure.map_map hm3 hm4,
    (measurePreserving_edgeConfigEquiv_symm V p).map_eq, edgeBernoulliProd,
    Measure.infinitePi_map_restrict', hreindex_eq,
    Measure.infinitePi_map_piCongrLeft (fun _ : NonDiagPair W ↦ bernoulliMeasure true false p)
      eqv.symm,
    binomialRandom_eq_map_edgeBernoulliProd W p, edgeBernoulliProd]

end BinomialRandomGraph

/-! ### 2. Bernoulli Concentration and Degree Concentration -/

section Concentration

private lemma exp_mul_le_one_add_mul_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * x) ≤ 1 + x * (Real.exp t - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
  have hlin : (1 - x) • (0 : ℝ) + x • t = t * x := by
    simp [smul_eq_mul, mul_comm]
  rw [hlin, Real.exp_zero, smul_eq_mul, smul_eq_mul] at hconv
  linarith

private lemma mgf_le_exp_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (h01 : ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf X P t ≤ Real.exp (P[X] * (Real.exp t - 1)) := by
  have hintX : Integrable X P := Integrable.of_mem_Icc 0 1 hX h01
  have hintExp : Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
    integrable_exp_mul_of_mem_Icc hX h01
  have hintRhs : Integrable (fun ω ↦ 1 + X ω * (Real.exp t - 1)) P :=
    (integrable_const 1).add (hintX.mul_const (Real.exp t - 1))
  have hae_le : (fun ω ↦ Real.exp (t * X ω)) ≤ᵐ[P] fun ω ↦ 1 + X ω * (Real.exp t - 1) :=
    h01.mono fun _ hω ↦ exp_mul_le_one_add_mul_of_mem_Icc hω t
  have hmgf_le : mgf X P t ≤ 1 + P[X] * (Real.exp t - 1) := by
    calc
      mgf X P t = ∫ ω, Real.exp (t * X ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X ω * (Real.exp t - 1)) ∂P := integral_mono_ae hintExp hintRhs hae_le
      _ = (∫ _ω, (1 : ℝ) ∂P) + ∫ ω, X ω * (Real.exp t - 1) ∂P :=
        integral_add (integrable_const 1) (hintX.mul_const _)
      _ = 1 + P[X] * (Real.exp t - 1) := by
        rw [integral_const, integral_mul_const]
        simp
  exact hmgf_le.trans (by linarith [Real.add_one_le_exp (P[X] * (Real.exp t - 1))])

private lemma mgf_sum_le_exp_sum_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : ι, AEMeasurable (X i) P) (s : Finset ι)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t ≤
      Real.exp ((∑ i ∈ s, P[X i]) * (Real.exp t - 1)) := by
  have hsum_fn : (fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, X i := by
    ext ω
    simp
  rw [hsum_fn, h_indep.mgf_sum₀ hX s, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
    mgf_le_exp_integral_mul (hX i) (h01 i hi) t

private lemma integrable_exp_mul_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i ∈ s, X i ω)) P := by
  have hmeas_sum : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    s.aemeasurable_fun_sum hX
  have hbd : ∀ᵐ ω ∂P, (∑ i ∈ s, X i ω) ∈ Set.Icc (0 : ℝ) (#s : ℝ) := by
    filter_upwards [(Filter.eventually_all_finset s).mpr h01] with ω hω
    refine ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1, ?_⟩
    calc
      ∑ i ∈ s, X i ω ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ (hω i hi).2
      _ = (#s : ℝ) := by simp
  exact integrable_exp_mul_of_mem_Icc hmeas_sum hbd

private lemma exp_neg_le_quad {γ : ℝ} (hγ0 : 0 ≤ γ) :
    Real.exp (-γ) ≤ 1 - γ + (3 / 4 : ℝ) * γ ^ 2 := by
  have hexp_half : 1 + γ / 2 ≤ Real.exp (γ / 2) := by
    linarith [Real.add_one_le_exp (γ / 2)]
  have hpos_half : 0 ≤ 1 + γ / 2 := by linarith
  have hexp_sq : (1 + γ / 2) ^ 2 ≤ Real.exp γ := by
    calc
      (1 + γ / 2) ^ 2 ≤ Real.exp (γ / 2) ^ 2 := pow_le_pow_left₀ hpos_half hexp_half 2
      _ = Real.exp (2 * (γ / 2)) := (Real.exp_nat_mul (γ / 2) 2).symm
      _ = Real.exp γ := by ring_nf
  have hpoly : 1 ≤ (1 - γ + (3 / 4 : ℝ) * γ ^ 2) * (1 + γ / 2) ^ 2 := by
    have hid : (1 - γ + (3 / 4 : ℝ) * γ ^ 2) * (1 + γ / 2) ^ 2 =
        1 + (1 / 2 : ℝ) * γ ^ 3 + (3 / 16 : ℝ) * γ ^ 4 := by ring
    have hg3 : 0 ≤ γ ^ 3 := pow_nonneg hγ0 3
    have hg4 : 0 ≤ γ ^ 4 := pow_nonneg hγ0 4
    linarith
  have hquad_pos : 0 < 1 - γ + (3 / 4 : ℝ) * γ ^ 2 := by
    have hid : 1 - γ + (3 / 4 : ℝ) * γ ^ 2 =
        (3 / 4 : ℝ) * (γ - 2 / 3) ^ 2 + 2 / 3 := by ring
    nlinarith [sq_nonneg (γ - 2 / 3)]
  have hprod : 1 ≤ (1 - γ + (3 / 4 : ℝ) * γ ^ 2) * Real.exp γ :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp_sq hquad_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-γ)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

private lemma exp_three_quarter_le_quad {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_half : γ ≤ 1 / 2) :
    Real.exp ((3 / 4 : ℝ) * γ) ≤ 1 + (3 / 4 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2 := by
  have hstep : 1 - (3 / 16 : ℝ) * γ ≤ Real.exp (-((3 / 16 : ℝ) * γ)) := by
    linarith [Real.add_one_le_exp (-((3 / 16 : ℝ) * γ))]
  have hpos : 0 < 1 - (3 / 16 : ℝ) * γ := by linarith
  have hpow4 : (1 - (3 / 16 : ℝ) * γ) ^ 4 ≤ Real.exp (-((3 / 4 : ℝ) * γ)) := by
    calc
      (1 - (3 / 16 : ℝ) * γ) ^ 4 ≤ Real.exp (-((3 / 16 : ℝ) * γ)) ^ 4 :=
        pow_le_pow_left₀ hpos.le hstep 4
      _ = Real.exp (4 * (-((3 / 16 : ℝ) * γ))) :=
        (Real.exp_nat_mul (-((3 / 16 : ℝ) * γ)) 4).symm
      _ = Real.exp (-((3 / 4 : ℝ) * γ)) := by ring_nf
  have hpoly : 1 ≤
      (1 + (3 / 4 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2) * (1 - (3 / 16 : ℝ) * γ) ^ 4 := by
    have hid : (1 + (3 / 4 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2) * (1 - (3 / 16 : ℝ) * γ) ^ 4 - 1 =
        γ ^ 2 * ((19 / 128 - (249 / 1024 : ℝ) * γ) +
          γ ^ 2 * (5697 / 65536 - (3213 / 262144 : ℝ) * γ) +
          (81 / 131072 : ℝ) * γ ^ 4) := by ring
    have h1 : 0 ≤ (19 / 128 : ℝ) - (249 / 1024 : ℝ) * γ := by linarith
    have h2 : 0 ≤ (5697 / 65536 : ℝ) - (3213 / 262144 : ℝ) * γ := by linarith
    have h3 : 0 ≤ γ ^ 2 := sq_nonneg γ
    have h4 : 0 ≤ γ ^ 4 := pow_nonneg hγ0 4
    have hinner : 0 ≤ (19 / 128 - (249 / 1024 : ℝ) * γ) +
        γ ^ 2 * (5697 / 65536 - (3213 / 262144 : ℝ) * γ) + (81 / 131072 : ℝ) * γ ^ 4 := by
      positivity
    nlinarith
  have hquad_nn : 0 ≤ 1 + (3 / 4 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2 := by positivity
  have hprod : 1 ≤ (1 + (3 / 4 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2) *
      Real.exp (-((3 / 4 : ℝ) * γ)) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hpow4 hquad_nn)
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos ((3 / 4 : ℝ) * γ)).le
  rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Lower-tail multiplicative Chernoff bound for independent `[0, 1]` sums (`0 ≤ γ`):
`ℙ(∑_{i ∈ s} X_i ≤ (1 - γ) θ) ≤ exp(-(γ^2 / 4) θ)`. -/
theorem indep_unit_sum_lower_tail {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : ι, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * ∑ i ∈ s, P[X i]} ≤
      Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ s, P[X i]) := by
  set θ : ℝ := ∑ i ∈ s, P[X i]
  have hθ : 0 ≤ θ := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have ht : -γ ≤ 0 := neg_nonpos.mpr hγ0
  have hint := integrable_exp_mul_finset_sum (fun i _ ↦ hX i) h01 (-γ)
  have hch := measure_le_le_exp_mul_mgf ((1 - γ) * θ) ht hint
  have hmgf := mgf_sum_le_exp_sum_mul h_indep hX s h01 (-γ)
  have hquad := exp_neg_le_quad hγ0
  calc
    P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * θ}
      ≤ Real.exp (-(-γ) * ((1 - γ) * θ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (-γ) := hch
    _ ≤ Real.exp (-(-γ) * ((1 - γ) * θ)) * Real.exp (θ * (Real.exp (-γ) - 1)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (γ * (1 - γ) * θ + θ * (Real.exp (-γ) - 1)) := by
      rw [← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
      apply Real.exp_le_exp.mpr
      nlinarith

/-- Upper-tail multiplicative Chernoff bound for independent `[0, 1]` sums (`0 ≤ γ ≤ 1 / 2`):
`ℙ((1 + γ) θ ≤ ∑_{i ∈ s} X_i) ≤ exp(-(γ^2 / 4) θ)`. -/
theorem indep_unit_sum_upper_tail {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : ι, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_half : γ ≤ 1 / 2) :
    P.real {ω | (1 + γ) * ∑ i ∈ s, P[X i] ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ s, P[X i]) := by
  set θ : ℝ := ∑ i ∈ s, P[X i]
  have hθ : 0 ≤ θ := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  set t : ℝ := (3 / 4 : ℝ) * γ
  have ht : 0 ≤ t := by positivity
  have hint := integrable_exp_mul_finset_sum (fun i _ ↦ hX i) h01 t
  have hch := measure_ge_le_exp_mul_mgf ((1 + γ) * θ) ht hint
  have hmgf := mgf_sum_le_exp_sum_mul h_indep hX s h01 t
  have hquad := exp_three_quarter_le_quad hγ0 hγ_half
  calc
    P.real {ω | (1 + γ) * θ ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ((1 + γ) * θ)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P t := hch
    _ ≤ Real.exp (-t * ((1 + γ) * θ)) * Real.exp (θ * (Real.exp t - 1)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * ((1 + γ) * θ) + θ * (Real.exp t - 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
      apply Real.exp_le_exp.mpr
      dsimp only [t] at hquad ⊢
      nlinarith

private lemma exp_half_le_sixteen_ninths : Real.exp (1 / 2 : ℝ) ≤ 16 / 9 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
  have hsq : (9 / 16 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    calc
      (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (-1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = Real.exp (2 * (-1 / 4 : ℝ)) := (Real.exp_nat_mul (-1 / 4 : ℝ) 2).symm
      _ = Real.exp (-1 / 2 : ℝ) := by ring_nf
  have hprod := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (1 / 2 : ℝ)).le
  have hsimp : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hsimp] at hprod
  linarith

/-- Large-deviation `2 M` upper-tail bound for independent `[0, 1]` sums: whenever `∑_{i ∈ s} P[X_i]
≤ M`, `ℙ(2 M ≤ ∑_{i ∈ s} X_i) ≤ exp(-(2 / 9) M)`. -/
theorem indep_unit_sum_ge_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : ι, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM : ∑ i ∈ s, P[X i] ≤ M) :
    P.real {ω | 2 * M ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(2 / 9 : ℝ) * M) := by
  set θ : ℝ := ∑ i ∈ s, P[X i]
  have hθ : 0 ≤ θ := Finset.sum_nonneg fun i hi ↦
    integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  have hint := integrable_exp_mul_finset_sum (fun i _ ↦ hX i) h01 (1 / 2 : ℝ)
  have hch := measure_ge_le_exp_mul_mgf (2 * M) (by norm_num : (0 : ℝ) ≤ 1 / 2) hint
  have hmgf := mgf_sum_le_exp_sum_mul h_indep hX s h01 (1 / 2 : ℝ)
  have hexp_half := exp_half_le_sixteen_ninths
  calc
    P.real {ω | 2 * M ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-(1 / 2 : ℝ) * (2 * M)) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) P (1 / 2 : ℝ) := hch
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (2 * M)) * Real.exp (θ * (Real.exp (1 / 2 : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-M + θ * (Real.exp (1 / 2 : ℝ) - 1)) := by
      rw [← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (-(2 / 9 : ℝ) * M) := by
      apply Real.exp_le_exp.mpr
      have hexp_pos : 0 ≤ Real.exp (1 / 2 : ℝ) - 1 := by
        linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      nlinarith

/-- Two-sided multiplicative Chernoff concentration for independent `[0, 1]` sums (`0 ≤ γ ≤ 1 / 2`):
`ℙ(|∑_{i ∈ s} X_i - θ| ≥ θ γ) ≤ 2 exp(-(γ^2 / 4) θ)`. -/
theorem indep_unit_sum_concentration {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : iIndepFun X P)
    (hX : ∀ i : ι, AEMeasurable (X i) P) {s : Finset ι}
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_half : γ ≤ 1 / 2) :
    P.real {ω | (∑ i ∈ s, P[X i]) * γ ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, P[X i]|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ s, P[X i]) := by
  set θ : ℝ := ∑ i ∈ s, P[X i]
  have hsub : {ω : Ω | θ * γ ≤ |(∑ i ∈ s, X i ω) - θ|} ⊆
      {ω : Ω | (1 + γ) * θ ≤ ∑ i ∈ s, X i ω} ∪ {ω : Ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with hhi | hlo
    · left
      linarith
    · right
      linarith
  have hup := indep_unit_sum_upper_tail h_indep hX h01 hγ0 hγ_half
  have hlo := indep_unit_sum_lower_tail h_indep hX h01 hγ0
  calc
    P.real {ω | θ * γ ≤ |(∑ i ∈ s, X i ω) - θ|}
      ≤ P.real ({ω | (1 + γ) * θ ≤ ∑ i ∈ s, X i ω} ∪
          {ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * θ}) := measureReal_mono hsub
    _ ≤ P.real {ω | (1 + γ) * θ ≤ ∑ i ∈ s, X i ω} +
          P.real {ω | ∑ i ∈ s, X i ω ≤ (1 - γ) * θ} := measureReal_union_le _ _
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) := add_le_add hup hlo
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := by ring

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (s : Finset ι) (hint : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, X i x) P ∧ ∫ x, (∑ i ∈ s, X i x) ∂P = ∑ i ∈ s, P[X i] := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a t ha ih =>
    have hint_a : Integrable (X a) P := hint a (Finset.mem_insert_self a t)
    obtain ⟨hint_t, hsum_t⟩ := ih (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x ↦ ∑ i ∈ insert a t, X i x) = fun x ↦ X a x + ∑ i ∈ t, X i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact ⟨hint_a.add hint_t, by rw [integral_add hint_a hint_t, hsum_t]⟩

/-- Standard Bernoulli deviation estimate (`\label{conc_est_f}`, Alon and Spencer Corollary A.1.14):
for `r ≥ 1`, mutually independent Bernoulli random variables `{X_j}_{1 ≤ j ≤ r}` satisfying
`ℙ(X_j = 1) = 1 - ℙ(X_j = 0) > 0`, `T_r = ∑_j X_j`, `θ_r = 𝔼[T_r]`, and `0 < γ ≤ 1 / 2`,
`θ_r > 0` and `ℙ(|T_r - θ_r| ≥ θ_r γ) ≤ 2 exp(-(γ^2 / 4) θ_r)`. -/
theorem bernoulli_sum_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ}
    (h_indep : iIndepFun X P) (hmeas : ∀ j : Fin r, Measurable (X j))
    (hbern : ∀ j : Fin r, P.real {ω | X j ω = 1} = 1 - P.real {ω | X j ω = 0})
    (hpos : ∀ j : Fin r, 0 < P.real {ω | X j ω = 1})
    {γ : ℝ} (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) :
    0 < ∫ x, (∑ j : Fin r, X j x) ∂P ∧
      P.real {ω | (∫ x, (∑ j : Fin r, X j x) ∂P) * γ ≤
          |(∑ j : Fin r, X j ω) - ∫ x, (∑ j : Fin r, X j x) ∂P|} ≤
        2 * Real.exp (-(γ ^ 2 / 4) * ∫ x, (∑ j : Fin r, X j x) ∂P) := by
  have hae_binary : ∀ j : Fin r, ∀ᵐ ω ∂P, X j ω = 1 ∨ X j ω = 0 := by
    intro j
    have hm1 : MeasurableSet {ω : Ω | X j ω = 1} := (hmeas j) (measurableSet_singleton 1)
    have hm0 : MeasurableSet {ω : Ω | X j ω = 0} := (hmeas j) (measurableSet_singleton 0)
    have hdisj : Disjoint {ω : Ω | X j ω = 1} {ω : Ω | X j ω = 0} :=
      Set.disjoint_left.mpr fun _ h1 h0 ↦ one_ne_zero (h1.symm.trans h0)
    have hunion_real : P.real ({ω | X j ω = 1} ∪ {ω | X j ω = 0}) = 1 := by
      rw [measureReal_union hdisj hm0, hbern j]
      ring
    have hcompl_zero : P ({ω | X j ω = 1} ∪ {ω | X j ω = 0})ᶜ = 0 := by
      have hprob_one : P ({ω | X j ω = 1} ∪ {ω | X j ω = 0}) = 1 := by
        rw [← ENNReal.toReal_eq_one_iff]
        exact hunion_real
      rw [prob_compl_eq_zero_iff (hm1.union hm0)]
      exact hprob_one
    exact ae_iff.mpr hcompl_zero
  have h01 : ∀ j ∈ (Finset.univ : Finset (Fin r)), ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro j _
    filter_upwards [hae_binary j] with ω hω
    rcases hω with h1 | h0
    · rw [h1]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [h0]
      exact ⟨le_rfl, zero_le_one⟩
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin r)), Integrable (X j) P := fun j hj ↦
    Integrable.of_mem_Icc 0 1 (hmeas j).aemeasurable (h01 j hj)
  have hsum_int : ∫ x, (∑ j : Fin r, X j x) ∂P = ∑ j ∈ Finset.univ, P[X j] :=
    (integral_finset_sum_local Finset.univ hint).2
  have hexp_j : ∀ j : Fin r, P[X j] = P.real {ω | X j ω = 1} := by
    intro j
    have hm1 : MeasurableSet {ω : Ω | X j ω = 1} := (hmeas j) (measurableSet_singleton 1)
    have hae_eq : X j =ᵐ[P] {ω : Ω | X j ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hae_binary j] with ω hω
      rcases hω with h1 | h0
      · simp [h1]
      · simp [h0]
    rw [integral_congr_ae hae_eq, integral_indicator hm1]
    simp
  rw [hsum_int]
  refine ⟨?_, indep_unit_sum_concentration h_indep (fun j ↦ (hmeas j).aemeasurable) h01
    hγ0.le hγ_half⟩
  let j0 : Fin r := ⟨0, by omega⟩
  exact Finset.sum_pos' (fun j _ ↦ (hexp_j j).symm ▸ (hpos j).le)
    ⟨j0, Finset.mem_univ j0, (hexp_j j0).symm ▸ hpos j0⟩

/-- Incident non-diagonal pairs containing vertex `u` in `Fin n`. -/
def incidentPairs {n : ℕ} (u : Fin n) : Finset (NonDiagPair (Fin n)) :=
  (Finset.univ.erase u).attach.map
    ⟨fun v ↦ ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase v.2).symm⟩,
      fun v₁ v₂ h ↦ by
        have hs : (s(u, v₁.1) : Sym2 (Fin n)) = s(u, v₂.1) := congrArg Subtype.val h
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exact absurd h1.symm (Finset.ne_of_mem_erase v₂.2)⟩

@[simp]
theorem card_incidentPairs {n : ℕ} (u : Fin n) :
    #(incidentPairs u) = n - 1 := by
  simp [incidentPairs]

/-- Every vertex degree `(G.neighborSet u).ncard` in `SimpleGraph (Fin n)` equals the sum of
`edgeIndicator e G` over `e ∈ incidentPairs u`. -/
theorem neighborSet_ncard_eq_sum_incidentPairs {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    ((G.neighborSet u).ncard : ℝ) = ∑ e ∈ incidentPairs u, edgeIndicator e G := by
  classical
  have hset : G.neighborSet u = ↑((Finset.univ.erase u).filter fun v ↦ G.Adj u v) := by
    ext v
    simp only [mem_neighborSet, coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.ne.symm, h⟩, fun h ↦ h.2⟩
  rw [hset, Set.ncard_coe_finset]
  simp only [incidentPairs, Finset.sum_map]
  have hterm : ∀ v : {x : Fin n // x ∈ Finset.univ.erase u},
      edgeIndicator ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase v.2).symm⟩ G =
        if G.Adj u v.1 then (1 : ℝ) else 0 := by
    intro v
    by_cases hadj : G.Adj u v.1
    · have h1 : edgeIndicator
          ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase v.2).symm⟩ G = 1 := by
        rw [edgeIndicator_eq_one_iff]
        exact hadj
      simp [h1, hadj]
    · have h0 : edgeIndicator
          ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase v.2).symm⟩ G = 0 := by
        rw [edgeIndicator_eq_zero_iff]
        exact hadj
      simp [h0, hadj]
  have hsum_eq : (∑ x ∈ (Finset.univ.erase u).attach,
      edgeIndicator ⟨s(u, x.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase x.2).symm⟩ G) =
      ∑ x ∈ (Finset.univ.erase u).attach, (if G.Adj u x.1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ hterm x
  change _ = ∑ x ∈ (Finset.univ.erase u).attach,
      edgeIndicator ⟨s(u, x.1), Sym2.mk_isDiag_iff.not.mpr (Finset.ne_of_mem_erase x.2).symm⟩ G
  rw [hsum_eq, Finset.sum_attach (s := Finset.univ.erase u)
    (f := fun v ↦ if G.Adj u v then (1 : ℝ) else 0), Finset.sum_boole]

/-- Expected vertex degree `(n - 1) * p` in `G(Fin n, p)`. -/
theorem expected_sum_incidentPairs {n : ℕ} (p : unitInterval) (u : Fin n) :
    ∑ e ∈ incidentPairs u, ∫ G, edgeIndicator e G ∂G(Fin n, p) = ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
  simp

/-- Two-sided degree concentration event `E_deg(ε)` (`\label{deg_est}`, `con_col24.tex:449`):
every vertex in `G` has degree in `[(1 - ε) n p, (1 + ε) n p]`. -/
def degreeConcentrationEvent (n : ℕ) (p : unitInterval) (ε : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ v : Fin n,
    (1 - ε) * (n : ℝ) * (p : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ∧
      ((G.neighborSet v).ncard : ℝ) ≤ (1 + ε) * (n : ℝ) * (p : ℝ)}

/-- Quantitative two-sided degree concentration (`\label{deg_est}`, `con_col24.tex:447-451`):
for every `γ > 0` and `ε > 0`, there exists `M > 0` such that whenever `n ≥ 2` and `p` satisfies
`p ≥ M * log n / n`, `ℙ(E_deg(ε)) ≥ 1 - 1 / n ^ γ`. -/
theorem prob_degreeConcentrationEvent_ge {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) :
    ∃ M > 0, ∀ (n : ℕ), 2 ≤ n → ∀ p : unitInterval,
      M * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ) →
      1 - 1 / (n : ℝ) ^ γ ≤ G(Fin n, p).real (degreeConcentrationEvent n p ε) := by
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε0) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  let M : ℝ := max (4 / ε) ((8 * (γ + 2) + 8) / δ ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (by norm_num) hε0) (le_max_left _ _)
  refine ⟨M, hM_pos, fun n hn p hp ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hnp_ge : M * Real.log (n : ℝ) ≤ (n : ℝ) * (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hp hn_pos.le
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at hmul
  have hp_pos : 0 < (p : ℝ) := by
    have hpos_lhs : 0 < M * Real.log (n : ℝ) := mul_pos hM_pos hlog_pos
    nlinarith [unitInterval.nonneg p]
  have hp_le_eps_np : (p : ℝ) ≤ (ε / 2) * ((n : ℝ) * (p : ℝ)) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hexp : Real.exp (1 / 2 : ℝ) < 2 :=
        lt_of_le_of_lt exp_half_le_sixteen_ninths (by norm_num)
      exact Real.exp_lt_exp.mp (by
        rw [Real.exp_log hn_pos]
        exact hexp.trans_le h2le)
    have hM1 : 4 / ε ≤ M := le_max_left _ _
    have hnp_gt2 : 2 / ε ≤ (n : ℝ) * (p : ℝ) := by
      have h1 : (4 / ε) * (1 / 2) ≤ M * Real.log (n : ℝ) :=
        mul_le_mul hM1 hlog2.le (by norm_num) hM_pos.le
      have hhalf : (4 / ε) * (1 / 2) = 2 / ε := by ring
      linarith
    have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
    have hmul := mul_le_mul_of_nonneg_left hnp_gt2 (half_pos hε0).le
    have hsimp : (ε / 2) * (2 / ε) = 1 := by field_simp [hε0.ne']
    linarith
  have hmeas_ind : ∀ e : NonDiagPair (Fin n), Measurable (edgeIndicator e) :=
    fun e s _ ↦ (Set.toFinite (edgeIndicator e ⁻¹' s)).measurableSet
  have hbad_single : ∀ v : Fin n,
      G(Fin n, p).real {G | ¬ ((1 - ε) * (n : ℝ) * (p : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ∧
        ((G.neighborSet v).ncard : ℝ) ≤ (1 + ε) * (n : ℝ) * (p : ℝ))} ≤
        2 * Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ))) := by
    intro v
    set μv : ℝ := ∑ e ∈ incidentPairs v, ∫ G, edgeIndicator e G ∂G(Fin n, p)
    have hμv : μv = ((n - 1 : ℕ) : ℝ) * (p : ℝ) := expected_sum_incidentPairs p v
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    have hsub : {G : SimpleGraph (Fin n) |
        ¬ ((1 - ε) * (n : ℝ) * (p : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ∧
          ((G.neighborSet v).ncard : ℝ) ≤ (1 + ε) * (n : ℝ) * (p : ℝ))} ⊆
        {G : SimpleGraph (Fin n) |
          μv * δ ≤ |(∑ e ∈ incidentPairs v, edgeIndicator e G) - μv|} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      rw [← neighborSet_ncard_eq_sum_incidentPairs G v, hμv, hn1_cast]
      have hμ_le_np : ((n : ℝ) - 1) * (p : ℝ) ≤ (n : ℝ) * (p : ℝ) := by nlinarith
      have hμ_ge : (1 - ε / 2) * ((n : ℝ) * (p : ℝ)) ≤ ((n : ℝ) - 1) * (p : ℝ) := by
        nlinarith [hp_le_eps_np]
      have hδ_prod : (((n : ℝ) - 1) * (p : ℝ)) * δ ≤ (ε / 2) * ((n : ℝ) * (p : ℝ)) := by
        calc
          (((n : ℝ) - 1) * (p : ℝ)) * δ ≤ ((n : ℝ) * (p : ℝ)) * (ε / 2) :=
            mul_le_mul hμ_le_np hδ_le_eps hδ_pos.le (by positivity)
          _ = (ε / 2) * ((n : ℝ) * (p : ℝ)) := mul_comm _ _
      by_contra hlt
      push Not at hlt
      rcases abs_lt.mp hlt with ⟨hleft, hright⟩
      apply hG
      exact ⟨by linarith, by linarith⟩
    have hconc := indep_unit_sum_concentration (iIndepFun_edgeIndicator (Fin n) p)
      (fun e ↦ (hmeas_ind e).aemeasurable)
      (s := incidentPairs v)
      (fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e))
      hδ_pos.le hδ_le_half
    rw [← hμv]
    exact (measureReal_mono hsub).trans hconc
  have hcompl_eq : (degreeConcentrationEvent n p ε)ᶜ =
      ⋃ v : Fin n, {G : SimpleGraph (Fin n) |
        ¬ ((1 - ε) * (n : ℝ) * (p : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ∧
          ((G.neighborSet v).ncard : ℝ) ≤ (1 + ε) * (n : ℝ) * (p : ℝ))} := by
    ext G
    simp [degreeConcentrationEvent]
  have hn1_ge_half : ((n : ℝ) / 2) * (p : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hn1_cast]
    nlinarith [hp_pos]
  have hexp_bound : (n : ℝ) * (2 * Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)))) ≤
      1 / (n : ℝ) ^ γ := by
    have hM2 : (8 * (γ + 2) + 8) / δ ^ 2 ≤ M := le_max_right _ _
    have hrate : (γ + 2) * Real.log (n : ℝ) ≤ (δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)) := by
      have h1 : ((δ ^ 2 / 8) * M) * Real.log (n : ℝ) ≤
          (δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)) := by
        calc
          ((δ ^ 2 / 8) * M) * Real.log (n : ℝ) = (δ ^ 2 / 8) * (M * Real.log (n : ℝ)) := by ring
          _ ≤ (δ ^ 2 / 8) * ((n : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hnp_ge (by positivity)
          _ = (δ ^ 2 / 4) * (((n : ℝ) / 2) * (p : ℝ)) := by ring
          _ ≤ (δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1_ge_half (by positivity)
      have h2 : γ + 2 ≤ (δ ^ 2 / 8) * M := by
        have hmul := mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ δ ^ 2 / 8)
        have hsimp : (δ ^ 2 / 8) * ((8 * (γ + 2) + 8) / δ ^ 2) = γ + 2 + 1 := by
          field_simp [hδ_pos.ne']
        linarith
      exact (mul_le_mul_of_nonneg_right h2 hlog_pos.le).trans h1
    have hexp_le : Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ))) ≤
        Real.exp (-(γ + 2) * Real.log (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrpow : Real.exp (-(γ + 2) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(γ + 2)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      ring_nf
    have h2le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod : (n : ℝ) * (2 * (n : ℝ) ^ (-(γ + 2))) ≤ (n : ℝ) ^ (-γ) := by
      have hsplit : (n : ℝ) * (n : ℝ) ^ (-(γ + 2)) = (n : ℝ) ^ (-γ) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_one_add' hn_pos.le (by linarith),
          ← Real.rpow_add hn_pos]
        congr 1
        ring
      have hinv : 2 * (n : ℝ) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg_one]
        exact (mul_inv_le_iff₀ hn_pos).mpr (by linarith)
      calc
        (n : ℝ) * (2 * (n : ℝ) ^ (-(γ + 2))) = 2 * ((n : ℝ) * (n : ℝ) ^ (-(γ + 2))) := by ring
        _ = (n : ℝ) ^ (-γ) * (2 * (n : ℝ) ^ (-1 : ℝ)) := by
          rw [hsplit]
          ring
        _ ≤ (n : ℝ) ^ (-γ) * 1 :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-γ) := mul_one _
    rw [one_div, ← Real.rpow_neg hn_pos.le]
    calc
      (n : ℝ) * (2 * Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ))))
        ≤ (n : ℝ) * (2 * (n : ℝ) ^ (-(γ + 2))) := by
          rw [← hrpow]
          gcongr
      _ ≤ (n : ℝ) ^ (-γ) := hprod
  have hunion : G(Fin n, p).real (degreeConcentrationEvent n p ε)ᶜ ≤ 1 / (n : ℝ) ^ γ := by
    rw [hcompl_eq]
    calc
      G(Fin n, p).real (⋃ v : Fin n, _)
        ≤ ∑ v : Fin n, G(Fin n, p).real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : Fin n, 2 * Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ))) :=
        Finset.sum_le_sum fun v _ ↦ hbad_single v
      _ = (n : ℝ) * (2 * Real.exp (-(δ ^ 2 / 4) * (((n - 1 : ℕ) : ℝ) * (p : ℝ)))) := by simp
      _ ≤ 1 / (n : ℝ) ^ γ := hexp_bound
  have hprob_compl := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite (degreeConcentrationEvent n p ε)).measurableSet
  linarith

/-- Upper degree concentration event (`\label{deg_estax}`, `con_col24.tex:585`): every vertex in
`G` has degree at most `2 n p`. -/
def upperDegreeEvent (n : ℕ) (p : unitInterval) : Set (SimpleGraph (Fin n)) :=
  {G | ∀ v : Fin n, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ)}

/-- Upper degree concentration bound (`\label{deg_estax}`, `con_col24.tex:586`): for every `n : ℕ`
and `p : unitInterval`, `ℙ(∀ v, d(v) ≤ 2 n p) ≥ 1 - n exp(-(2 / 9) n p)`. -/
theorem prob_upperDegreeEvent_ge (n : ℕ) (p : unitInterval) :
    1 - (n : ℝ) * Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p : ℝ))) ≤
      G(Fin n, p).real (upperDegreeEvent n p) := by
  have hmeas_ind : ∀ e : NonDiagPair (Fin n), Measurable (edgeIndicator e) :=
    fun e s _ ↦ (Set.toFinite (edgeIndicator e ⁻¹' s)).measurableSet
  have hbad : ∀ v : Fin n,
      G(Fin n, p).real {G | ¬ (((G.neighborSet v).ncard : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ))} ≤
        Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p : ℝ))) := by
    intro v
    have hμ_le : (∑ e ∈ incidentPairs v, ∫ G, edgeIndicator e G ∂G(Fin n, p)) ≤
        (n : ℝ) * (p : ℝ) := by
      rw [expected_sum_incidentPairs]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      exact mul_le_mul_of_nonneg_right hle (unitInterval.nonneg p)
    have hsub : {G : SimpleGraph (Fin n) |
        ¬ (((G.neighborSet v).ncard : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ))} ⊆
        {G : SimpleGraph (Fin n) |
          2 * ((n : ℝ) * (p : ℝ)) ≤ ∑ e ∈ incidentPairs v, edgeIndicator e G} := by
      intro G hG
      simp only [Set.mem_ofPred_eq, not_le] at hG ⊢
      rw [← neighborSet_ncard_eq_sum_incidentPairs G v]
      linarith
    have hup := indep_unit_sum_ge_two_mul_le (iIndepFun_edgeIndicator (Fin n) p)
      (fun e ↦ (hmeas_ind e).aemeasurable)
      (s := incidentPairs v)
      (fun e _ ↦ Filter.Eventually.of_forall (edgeIndicator_mem_Icc e)) hμ_le
    exact (measureReal_mono hsub).trans hup
  have hcompl_eq : (upperDegreeEvent n p)ᶜ =
      ⋃ v : Fin n, {G : SimpleGraph (Fin n) |
        ¬ (((G.neighborSet v).ncard : ℝ) ≤ 2 * (n : ℝ) * (p : ℝ))} := by
    ext G
    simp [upperDegreeEvent]
  have hunion : G(Fin n, p).real (upperDegreeEvent n p)ᶜ ≤
      (n : ℝ) * Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p : ℝ))) := by
    rw [hcompl_eq]
    calc
      G(Fin n, p).real (⋃ v : Fin n, _)
        ≤ ∑ v : Fin n, G(Fin n, p).real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : Fin n, Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p : ℝ))) :=
        Finset.sum_le_sum fun v _ ↦ hbad v
      _ = (n : ℝ) * Real.exp (-(2 / 9 : ℝ) * ((n : ℝ) * (p : ℝ))) := by simp
  have hprob_compl := probReal_compl_eq_one_sub
    (μ := G(Fin n, p)) (Set.toFinite (upperDegreeEvent n p)).measurableSet
  linarith

end Concentration

/-! ### 3. Undirected Lovász Local Lemma and Uniform Random Colourings -/

section LocalLemma

/-- An undirected simple graph `Γ` on `Fin t` is a dependency graph for events
`A : Fin t → Set Ω` under `P` if each `A i` is measurable and independent of the family of events
`{A j | j ≠ i ∧ ¬ Γ.Adj i j}`. -/
def IsDependencyGraph {Ω : Type*} [MeasurableSpace Ω] {t : ℕ} (Γ : SimpleGraph (Fin t))
    (A : Fin t → Set Ω) (P : Measure Ω) : Prop :=
  (∀ i : Fin t, MeasurableSet (A i)) ∧
    ∀ i : Fin t, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' {j : Fin t | j ≠ i ∧ ¬ Γ.Adj i j})) P

@[simp]
theorem isDependencyGraph_iff {Ω : Type*} [MeasurableSpace Ω] {t : ℕ} {Γ : SimpleGraph (Fin t)}
    {A : Fin t → Set Ω} {P : Measure Ω} :
    IsDependencyGraph Γ A P ↔
      (∀ i : Fin t, MeasurableSet (A i)) ∧
        ∀ i : Fin t, Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom (A '' {j : Fin t | j ≠ i ∧ ¬ Γ.Adj i j})) P :=
  Iff.rfl

private lemma measureReal_inter_biInter_compl_of_dep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {t : ℕ} {Γ : SimpleGraph (Fin t)} {A : Fin t → Set Ω}
    (hΓ : IsDependencyGraph Γ A P) (i : Fin t) (S : Finset (Fin t))
    (hS : ∀ j ∈ S, j ≠ i ∧ ¬ Γ.Adj i j) :
    P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) = P.real (A i) * P.real (⋂ j ∈ S, (A j)ᶜ) := by
  have hAi := MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (A i))
  have hcompl :
      MeasurableSet[MeasurableSpace.generateFrom (A '' {k | k ≠ i ∧ ¬ Γ.Adj i k})]
        (⋂ j ∈ (S : Set (Fin t)), (A j)ᶜ) :=
    MeasurableSet.biInter S.countable_toSet fun j hj ↦
      (MeasurableSpace.measurableSet_generateFrom
        (@Set.mem_image_of_mem _ _ A j {k | k ≠ i ∧ ¬ Γ.Adj i k} (hS j hj))).compl
  have hmeas_eq := ((hΓ.2 i).indepSet_of_measurableSet hAi hcompl).measure_inter_eq_mul
  change P.real (A i ∩ ⋂ j ∈ (S : Set (Fin t)), (A j)ᶜ) =
    P.real (A i) * P.real (⋂ j ∈ (S : Set (Fin t)), (A j)ᶜ)
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma measureReal_biInter_compl_insert {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : ℕ} {A : Fin t → Set Ω}
    (hA : ∀ i : Fin t, MeasurableSet (A i)) (a : Fin t) (S : Finset (Fin t)) :
    P.real (⋂ j ∈ insert a S, (A j)ᶜ) =
      P.real (⋂ j ∈ S, (A j)ᶜ) - P.real (A a ∩ ⋂ j ∈ S, (A j)ᶜ) := by
  let E : Set Ω := ⋂ j ∈ S, (A j)ᶜ
  have hE : MeasurableSet E := by
    have hc := MeasurableSet.biInter S.countable_toSet fun j _ ↦ (hA j).compl
    simpa [E] using hc
  have h1 : (⋂ j ∈ insert a S, (A j)ᶜ) = E \ (A a ∩ E) := by
    ext ω
    simp only [E, Set.mem_iInter, Finset.mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_inter_iff]
    grind
  rw [h1, measureReal_sdiff Set.inter_subset_right ((hA a).inter hE)]

private lemma measureReal_biInter_compl_ge_prod_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {t : ℕ} {A : Fin t → Set Ω} {y : Fin t → ℝ}
    (hA : ∀ i : Fin t, MeasurableSet (A i)) (S₂ : Finset (Fin t)) :
    ∀ S₁ : Finset (Fin t),
      (∀ b ∈ S₁, 0 ≤ y b ∧ y b ≤ 1 ∧
        ∀ T ⊆ S₁, b ∉ T →
          P.real (A b ∩ ⋂ j ∈ T ∪ S₂, (A j)ᶜ) ≤ y b * P.real (⋂ j ∈ T ∪ S₂, (A j)ᶜ)) →
      (∏ j ∈ S₁, (1 - y j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤
        P.real (⋂ j ∈ S₁ ∪ S₂, (A j)ᶜ) := by
  intro S₁
  induction S₁ using Finset.induction with
  | empty => simp
  | insert b T hb ih =>
    intro hStep
    obtain ⟨_, hyb1, hb_bound⟩ := hStep b (Finset.mem_insert_self b T)
    have hT_step : ∀ c ∈ T, 0 ≤ y c ∧ y c ≤ 1 ∧
        ∀ U ⊆ T, c ∉ U →
          P.real (A c ∩ ⋂ j ∈ U ∪ S₂, (A j)ᶜ) ≤ y c * P.real (⋂ j ∈ U ∪ S₂, (A j)ᶜ) :=
      fun c hc ↦
        ⟨(hStep c (Finset.mem_insert_of_mem hc)).1,
         (hStep c (Finset.mem_insert_of_mem hc)).2.1,
         fun U hU hcU ↦ (hStep c (Finset.mem_insert_of_mem hc)).2.2 U
           (hU.trans (Finset.subset_insert b T)) hcU⟩
    rw [Finset.insert_union b T S₂, measureReal_biInter_compl_insert hA b (T ∪ S₂),
      Finset.prod_insert hb]
    have h_b_le := hb_bound T (Finset.subset_insert b T) hb
    have h2 := mul_le_mul_of_nonneg_left (ih hT_step) (sub_nonneg.mpr hyb1)
    linarith

/-- Asymmetric Lovász Local Lemma (`\label{local}`, Alon and Spencer Lemma 5.1.1): if `Γ` is a
dependency graph on `Fin t` for events `A₁, ..., A_t` in a probability space `(Ω, P)` and
`0 ≤ y(i) < 1` satisfies `ℙ(A_i) ≤ y(i) ∏_{j ∈ N_Γ(i)} (1 - y(j))` for every `i`, then
`ℙ(⋂_i A_i^c) ≥ ∏_{i = 1}^t (1 - y(i)) > 0`. -/
theorem lovasz_local_lemma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : ℕ} (Γ : SimpleGraph (Fin t)) [DecidableRel Γ.Adj]
    {A : Fin t → Set Ω} (hΓ : IsDependencyGraph Γ A P) {y : Fin t → ℝ}
    (hy : ∀ i : Fin t, 0 ≤ y i ∧ y i < 1)
    (hA : ∀ i : Fin t, P.real (A i) ≤ y i * ∏ j ∈ Γ.neighborFinset i, (1 - y j)) :
    0 < ∏ i : Fin t, (1 - y i) ∧
      ∏ i : Fin t, (1 - y i) ≤ P.real (⋂ i : Fin t, (A i)ᶜ) := by
  have hmain : ∀ m : ℕ, ∀ S : Finset (Fin t), #S = m → ∀ i : Fin t, i ∉ S →
      P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ y i * P.real (⋂ j ∈ S, (A j)ᶜ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hSm i hiS
      let S₁ : Finset (Fin t) := S ∩ Γ.neighborFinset i
      let S₂ : Finset (Fin t) := S \ Γ.neighborFinset i
      have hS_eq : S₁ ∪ S₂ = S := by
        ext x
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hS₂_non : ∀ j ∈ S₂, j ≠ i ∧ ¬ Γ.Adj i j := by
        intro j hj
        obtain ⟨hjS, hjn⟩ := Finset.mem_sdiff.mp hj
        exact ⟨fun hji ↦ hiS (hji ▸ hjS), by simpa using hjn⟩
      have hnum : P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := by
        have hsub : (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ⊆ (A i ∩ ⋂ j ∈ S₂, (A j)ᶜ) :=
          Set.inter_subset_inter_right _ (Set.biInter_subset_biInter_left Finset.sdiff_subset)
        exact (measureReal_mono hsub).trans_eq
          (measureReal_inter_biInter_compl_of_dep hΓ i S₂ hS₂_non)
      have hS₁_sub : S₁ ⊆ Γ.neighborFinset i := Finset.inter_subset_right
      have hprod_ge : ∏ j ∈ Γ.neighborFinset i, (1 - y j) ≤ ∏ j ∈ S₁, (1 - y j) := by
        rw [← Finset.prod_sdiff hS₁_sub]
        have hle1 : ∏ j ∈ Γ.neighborFinset i \ S₁, (1 - y j) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hy j).2.le)
            (fun j _ ↦ sub_le_self 1 (hy j).1)
        have hnn : 0 ≤ ∏ j ∈ S₁, (1 - y j) :=
          Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hy j).2.le
        nlinarith
      have hden : (∏ j ∈ S₁, (1 - y j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) ≤
          P.real (⋂ j ∈ S₁ ∪ S₂, (A j)ᶜ) := by
        refine measureReal_biInter_compl_ge_prod_aux hΓ.1 S₂ S₁ fun b hb ↦ ?_
        refine ⟨(hy b).1, (hy b).2.le, fun T hTS₁ hbT ↦ ?_⟩
        have hbS : b ∈ S := (Finset.mem_inter.mp hb).1
        have hsub_b : T ∪ S₂ ⊆ S.erase b := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxT | hxS₂
          · exact Finset.mem_erase.mpr
              ⟨fun hxb ↦ hbT (hxb ▸ hxT), (Finset.mem_inter.mp (hTS₁ hxT)).1⟩
          · obtain ⟨hxS, hxn⟩ := Finset.mem_sdiff.mp hxS₂
            have hbn : b ∈ Γ.neighborFinset i := (Finset.mem_inter.mp hb).2
            exact Finset.mem_erase.mpr ⟨fun hxb ↦ hxn (hxb ▸ hbn), hxS⟩
        have hlt : #(T ∪ S₂) < m := by
          calc
            #(T ∪ S₂) ≤ #(S.erase b) := Finset.card_le_card hsub_b
            _ < #S := Finset.card_erase_lt_of_mem hbS
            _ = m := hSm
        have hb_not : b ∉ T ∪ S₂ := fun hbU ↦ (Finset.mem_erase.mp (hsub_b hbU)).1 rfl
        exact ih #(T ∪ S₂) hlt (T ∪ S₂) rfl b hb_not
      rw [hS_eq] at hden
      calc
        P.real (A i ∩ ⋂ j ∈ S, (A j)ᶜ)
          ≤ P.real (A i) * P.real (⋂ j ∈ S₂, (A j)ᶜ) := hnum
        _ ≤ (y i * ∏ j ∈ Γ.neighborFinset i, (1 - y j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right (hA i) measureReal_nonneg
        _ ≤ (y i * ∏ j ∈ S₁, (1 - y j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_ge (hy i).1) measureReal_nonneg
        _ = y i * ((∏ j ∈ S₁, (1 - y j)) * P.real (⋂ j ∈ S₂, (A j)ᶜ)) := by ring
        _ ≤ y i * P.real (⋂ j ∈ S, (A j)ᶜ) :=
          mul_le_mul_of_nonneg_left hden (hy i).1
  have hpos : 0 < ∏ i : Fin t, (1 - y i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hy i).2
  have hle_univ := measureReal_biInter_compl_ge_prod_aux hΓ.1 ∅ Finset.univ fun b _ ↦
    ⟨(hy b).1, (hy b).2.le, fun T _ hbT ↦ by
      simpa using hmain #T T rfl b hbT⟩
  have hbi : (⋂ j ∈ (Finset.univ : Finset (Fin t)), (A j)ᶜ) = ⋂ i : Fin t, (A i)ᶜ := by
    ext ω
    simp
  have hempty : P.real (⋂ j ∈ (∅ : Finset (Fin t)), (A j)ᶜ) = 1 := by
    simp
  simp only [Finset.union_empty, hempty, mul_one, hbi] at hle_univ
  exact ⟨hpos, hle_univ⟩

/-- Uniform product probability measure `ℙ_X` (`con_col24.tex:453, 590`) on `q`-colourings
`V → Fin q`, assigning colours independently and uniformly from `Fin q`. -/
noncomputable def uniformColoringMeasure (V : Type*) [Fintype V] (q : ℕ) :
    Measure (V → Fin q) :=
  Measure.pi fun _ : V ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin q))

private lemma isProbabilityMeasure_uniformOfFinset_fin (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin q))) := by
  classical
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hq : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  simp [ENNReal.div_self hq (ENNReal.natCast_ne_top q)]

/-- `uniformColoringMeasure V q` is a probability measure whenever `q ≥ 1`. -/
scoped instance instIsProbabilityMeasureUniformColoringMeasure (V : Type*) [Fintype V] (q : ℕ)
    [NeZero q] : IsProbabilityMeasure (uniformColoringMeasure V q) := by
  have := isProbabilityMeasure_uniformOfFinset_fin q
  unfold uniformColoringMeasure
  infer_instance

/-- Exact counting formula for `uniformColoringMeasure V q`: for every event `A ⊆ (V → Fin q)`,
`ℙ_X(A) = |A| / q ^ |V|`. -/
theorem uniformColoringMeasure_real_apply (V : Type*) [Fintype V] (q : ℕ) [NeZero q]
    (A : Set (V → Fin q)) :
    (uniformColoringMeasure V q).real A = (A.ncard : ℝ) / (q : ℝ) ^ Fintype.card V := by
  classical
  have := isProbabilityMeasure_uniformOfFinset_fin q
  have hsingle : ∀ f : V → Fin q,
      (uniformColoringMeasure V q).real {f} = 1 / (q : ℝ) ^ Fintype.card V := by
    intro f
    rw [uniformColoringMeasure, measureReal_def, Measure.pi_singleton]
    have hcoord : ∀ v : V,
        Measure.uniformOfFinset (Finset.univ : Finset (Fin q)) {f v} = (q : ℝ≥0∞)⁻¹ := by
      intro v
      simp
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, ← ENNReal.inv_pow, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]
  let sA : Finset (V → Fin q) := A.toFinite.toFinset
  have hU : A = ⋃ f ∈ sA, ({f} : Set (V → Fin q)) := by
    ext f
    simp [sA]
  have hcard : A.ncard = #sA := by
    rw [← Set.ncard_coe_finset sA]
    congr 1
    ext f
    simp [sA]
  rw [hcard]
  nth_rw 1 [hU]
  rw [measureReal_biUnion_finset (fun f _ g _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun f _ ↦ measurableSet_singleton f)]
  simp_rw [hsingle, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]

/-- Coordinate-support dependency-graph criterion for `uniformColoringMeasure V q`: if each event
`A i` (`i : Fin m`) depends only on vertex colours inside `S i : Set V`, then the intersection
graph `Γ.Adj i j ↔ i ≠ j ∧ ¬ Disjoint (S i) (S j)` is a dependency graph for `A` under
`uniformColoringMeasure V q`. -/
theorem isDependencyGraph_uniformColoring_of_support {V : Type*} [Fintype V] {q m : ℕ} [NeZero q]
    (S : Fin m → Set V) (A : Fin m → Set (V → Fin q))
    (hsupp : ∀ (i : Fin m) (f g : V → Fin q), (∀ v ∈ S i, f v = g v) → (f ∈ A i ↔ g ∈ A i)) :
    IsDependencyGraph
      { Adj := fun i j ↦ i ≠ j ∧ ¬ Disjoint (S i) (S j)
        symm := ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun hd ↦ hnd hd.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
      A (uniformColoringMeasure V q) := by
  have := isProbabilityMeasure_uniformOfFinset_fin q
  let Ξ : V → (V → Fin q) → Fin q := fun v f ↦ f v
  have hΞ_meas : ∀ v : V, Measurable (Ξ v) := fun v ↦ measurable_pi_apply v
  have hΞ_indep : iIndepFun Ξ (uniformColoringMeasure V q) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hA_block : ∀ i : Fin m, MeasurableSet[TauCeti.Probability.blockSigma Ξ (S i)] (A i) := by
    intro i
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    let B : Set (S i → Fin q) := (fun f : V → Fin q ↦ fun v : S i ↦ f v.1) '' A i
    have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
    refine ⟨B, hB_meas, ?_⟩
    ext f
    simp only [Set.mem_preimage, Set.mem_image, B]
    refine ⟨fun ⟨g, hgA, hgf⟩ ↦ ?_, fun hf ↦ ⟨f, hf, rfl⟩⟩
    exact (hsupp i g f (fun v hv ↦ congrFun hgf ⟨v, hv⟩)).mp hgA
  refine ⟨fun i ↦ (Set.toFinite (A i)).measurableSet, fun i ↦ ?_⟩
  let J : Set (Fin m) := {j : Fin m | j ≠ i ∧ ¬ (j ≠ i ∧ ¬ Disjoint (S i) (S j))}
  have hdisj : Disjoint (S i) (⋃ j ∈ J, S j) := by
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    by_contra hnd
    exact hj.2 ⟨hj.1, fun hd ↦ hnd hd⟩
  refine indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hΞ_indep hΞ_meas hdisj)
    (MeasurableSpace.generateFrom_singleton_le (hA_block i)) ?_
  rw [MeasurableSpace.generateFrom_le_iff]
  rintro _ ⟨j, ⟨hne, hnadj⟩, rfl⟩
  have hjJ : j ∈ J := ⟨hne, fun ⟨_, hnd⟩ ↦ hnadj ⟨hne.symm, hnd⟩⟩
  exact TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hjJ) (A j) (hA_block j)

end LocalLemma

end Papers.arxiv_2311_11733
