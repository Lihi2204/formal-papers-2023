module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.SmallPKernels
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Decoupled Base Conditioning Measure and Single-Site Kernel

Boundary isolation predicate `isolatedBdy`, decoupled conditioning event `baseCondSet` and
conditional measure `baseCondMeasure`, boundary-radius bound `radBound`, and the four-branch
single-site Markov kernel `baseSiteKernel` with its quasilocality, Dobrushin contraction bound,
and site-DLR identity under standard Lean axioms.

## Main declarations

- `isolatedBdy`: boundary vertices of `Λ` occupied in `η'` with no occupied exterior neighbor.
- `baseCondSet`, `baseCondMeasure`: decoupled first-layer conditioning event and conditional
  probability measure fixing `Λ` to `false` and `isolatedBdy` to `true`.
- `radBound`, `bdy_subset_ballFinset_of_radBound`, `hBn_of_radBound`: finite-volume boundary
  radius bound and inclusion lemmas.
- `baseSiteKernel`: four-branch single-site Markov kernel matching `baseCondMeasure` inside
  `B_{n-1}(ρ)`.
- `baseSiteKernel_boundaryOnly`, `baseSiteKernel_eq_of_eq_on_ball`, `baseSiteKernel_quasilocal`,
  `baseSiteKernel_dobrushin_bound`, `baseCondMeasure_siteDLR`: locality, Dobrushin bound, and
  single-site DLR compatibility of `baseSiteKernel` and `baseCondMeasure`.

## Source correspondence

Formalizes the decoupled first-layer measure and single-site Dobrushin specification used in
the proof of Theorem 1 (`thm: NonGibbsGeneral`, part (a)) in
`main.tex` (`arXiv:2304.03102`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

section DecoupledSiteSpecification

/-- Boundary vertices in `∂Λ` occupied in `η'` with no occupied neighbor in `η'` outside `Λ`. -/
noncomputable def isolatedBdy {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (η' : secondLayerSpace G) : Finset V :=
  (Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ).filter
    fun u ↦ η'.1 u = true ∧ ∀ v ∈ G.neighborFinset u, v ∉ Λ → η'.1 v = false

/-- Membership characterization for `isolatedBdy`. -/
@[simp]
theorem mem_isolatedBdy_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {Λ : Finset V} {η' : secondLayerSpace G} {u : V} :
    u ∈ isolatedBdy G Λ η' ↔
      (∃ y ∈ Λ, G.Adj y u) ∧ u ∉ Λ ∧ η'.1 u = true ∧
        ∀ v, G.Adj u v → v ∉ Λ → η'.1 v = false := by
  simp [isolatedBdy, G.mem_neighborFinset, and_assoc]

/-- Base conditioning event on `Λᶜ` (fixing `Λ` to `false`, forcing `isolatedBdy` to `true`, and
matching `removeIsolated G σ` to `η'` elsewhere on `B_n \ Λ`). -/
noncomputable def baseCondSet {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    Set (V → Bool) :=
  { σ | (∀ y ∈ Λ, σ y = false) ∧ (∀ u ∈ hG.ballFinset ρ n \ Λ,
    if u ∈ isolatedBdy G Λ η' then σ u = true else removeIsolated G σ u = η'.1 u) }

/-- Definitional unfolding of `baseCondSet`. -/
theorem baseCondSet_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    baseCondSet hG ρ Λ η' n =
      { σ | (∀ y ∈ Λ, σ y = false) ∧ (∀ u ∈ hG.ballFinset ρ n \ Λ,
        if u ∈ isolatedBdy G Λ η' then σ u = true else removeIsolated G σ u = η'.1 u) } := by
  rfl

/-- Membership characterization for `baseCondSet`. -/
@[simp]
theorem mem_baseCondSet_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {Λ : Finset V} {η' : secondLayerSpace G}
    {n : ℕ} {σ : V → Bool} :
    σ ∈ baseCondSet hG ρ Λ η' n ↔ (∀ y ∈ Λ, σ y = false) ∧ (∀ u ∈ hG.ballFinset ρ n \ Λ,
      if u ∈ isolatedBdy G Λ η' then σ u = true else removeIsolated G σ u = η'.1 u) := by
  rfl

/-- Measurability of `baseCondSet`. -/
theorem measurableSet_baseCondSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    MeasurableSet (baseCondSet hG ρ Λ η' n) := by
  rw [show baseCondSet hG ρ Λ η' n =
      (⋂ y ∈ Λ, { σ : V → Bool | σ y = false }) ∩
        (⋂ u ∈ hG.ballFinset ρ n \ Λ, if u ∈ isolatedBdy G Λ η' then
          { σ : V → Bool | σ u = true } else
          { σ : V → Bool | removeIsolated G σ u = η'.1 u }) from by
    ext σ; simp only [mem_baseCondSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ forall₂_congr fun u _ ↦ by
      by_cases hu : u ∈ isolatedBdy G Λ η' <;> simp [hu]]
  refine (Finset.measurableSet_biInter _ fun y _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply y)).inter
    (Finset.measurableSet_biInter _ fun u _ ↦ ?_)
  split_ifs
  · exact (measurableSet_singleton true).preimage (measurable_pi_apply u)
  · exact (measurableSet_singleton _).preimage
      ((measurable_pi_apply u).comp (measurable_removeIsolated G))

/-- For `p ∈ (0, 1)`, `baseCondSet` has strictly positive `bernoulliField` measure. -/
theorem bernoulliField_baseCondSet_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    0 < bernoulliField V p (baseCondSet hG ρ Λ η' n) := by
  let τ : V → Bool := fun x ↦ if x ∈ Λ then false else η'.1 x
  let K : Finset V := Λ ∪ hG.ballFinset ρ (n + 1)
  have hsub : { σ : V → Bool | ∀ x ∈ K, σ x = τ x } ⊆ baseCondSet hG ρ Λ η' n := by
    intro σ hσ; rw [mem_baseCondSet_iff]
    refine ⟨fun y hy ↦ by simpa [τ, hy] using hσ y (Finset.mem_union_left _ hy), fun u hu ↦ ?_⟩
    have hu_ball := (Finset.mem_sdiff.mp hu).1; have huΛ := (Finset.mem_sdiff.mp hu).2
    have hσ_nb : ∀ z ∈ insert u (G.neighborFinset u), σ z = τ z := fun z hz ↦
      hσ z (Finset.mem_union_right _ (closedNeighbor_subset_ballFinset_succ hG hu_ball hz))
    split_ifs with h_iso
    · have hηu := (mem_isolatedBdy_iff.mp h_iso).2.2.1
      simpa [τ, huΛ, hηu] using hσ u
        (Finset.mem_union_right _ (ballFinset_mono hG ρ (Nat.le_succ n) hu_ball))
    · rw [removeIsolated_depends_on_closedNeighbor G hσ_nb]
      cases hηu : η'.1 u
      · exact (removeIsolated_apply_eq_false G τ u).mpr (Or.inl (by simp [τ, huΛ, hηu]))
      · rw [removeIsolated_apply_eq_true]; refine ⟨by simp [τ, huΛ, hηu], ?_⟩
        by_cases hexΛ : ∃ y ∈ Λ, G.Adj y u
        · have hnot : ¬ ∀ v, G.Adj u v → v ∉ Λ → η'.1 v = false := fun hall ↦
            h_iso (mem_isolatedBdy_iff.mpr ⟨hexΛ, huΛ, hηu, hall⟩)
          push Not at hnot; obtain ⟨v, hadj, hvΛ, hv_f⟩ := hnot
          exact ⟨v, hadj, by simp [τ, hvΛ, Bool.eq_true_of_not_eq_false hv_f]⟩
        · obtain ⟨v, hadj, hv_t⟩ := mem_secondLayerSpace_iff.mp η'.2 u hηu
          have hvΛ : v ∉ Λ := fun hv ↦ hexΛ ⟨v, hv, hadj.symm⟩
          exact ⟨v, hadj, by simp [τ, hvΛ, hv_t]⟩
  exact lt_of_lt_of_le (bernoulliField_cylinder_pos hp K τ) (measure_mono hsub)

/-- Conditioned first-layer measure on `Λᶜ` (fixing `Λ` to `false` and `isolatedBdy` to `true`).
-/
noncomputable def baseCondMeasure {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    Measure (V → Bool) :=
  ProbabilityTheory.cond (bernoulliField V p) (baseCondSet hG ρ Λ η' n)

/-- Definitional unfolding of `baseCondMeasure`. -/
theorem baseCondMeasure_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    baseCondMeasure p hG ρ Λ η' n =
      ProbabilityTheory.cond (bernoulliField V p) (baseCondSet hG ρ Λ η' n) := by rfl

/-- For `p ∈ (0, 1)`, `baseCondMeasure p hG ρ Λ η' n` is a probability measure. -/
theorem isProbabilityMeasure_baseCondMeasure {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) :
    IsProbabilityMeasure (baseCondMeasure p hG ρ Λ η' n) := by
  rw [baseCondMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure
    (bernoulliField_baseCondSet_pos hG ρ hp Λ η' n).ne'

/-- Radius threshold ensuring the exterior boundary of `Λ` and its neighbors lie inside
`hG.ballFinset ρ n` whenever `radBound Λ ρ + 1 ≤ n`. -/
noncomputable def radBound {V : Type*} {G : SimpleGraph V} (Λ : Finset V) (ρ : V) : ℕ :=
  by classical exact if Λ.Nonempty then Λ.sup (G.dist ρ) + 1 else 0

/-- Definitional unfolding of `radBound`. -/
theorem radBound_def {V : Type*} {G : SimpleGraph V} (Λ : Finset V) (ρ : V) :
    radBound (G := G) Λ ρ = by
      classical exact if Λ.Nonempty then Λ.sup (G.dist ρ) + 1 else 0 := by rfl

/-- On a nonempty finset `Λ`, `radBound Λ ρ` equals `Λ.sup (G.dist ρ) + 1`. -/
theorem radBound_eq_sup {V : Type*} {G : SimpleGraph V} {Λ : Finset V} (ρ : V)
    (hΛ : Λ.Nonempty) : radBound (G := G) Λ ρ = Λ.sup (G.dist ρ) + 1 := by
  classical rw [radBound_def, ite_eq_left_iff.mpr (fun h ↦ absurd hΛ h)]

/-- Every vertex in the exterior boundary of `Λ` lies in `hG.ballFinset ρ N` whenever
`radBound Λ ρ ≤ N`. -/
theorem bdy_subset_ballFinset_of_radBound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) [G.LocallyFinite] {ρ : V} {Λ : Finset V} {N : ℕ}
    (hN : radBound (G := G) Λ ρ ≤ N) :
    ∀ u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ, u ∈ hG.ballFinset ρ N := by
  intro u hu; obtain ⟨y, hyΛ, hyu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
  have hrad : radBound (G := G) Λ ρ = Λ.sup (G.dist ρ) + 1 := radBound_eq_sup ρ ⟨y, hyΛ⟩
  rw [hG.mem_ballFinset_iff, SimpleGraph.vertexLength_def]
  have hdist : G.dist ρ u ≤ G.dist ρ y + 1 := by
    rcases adj_dist_cases hG (ρ := ρ) ((G.mem_neighborFinset y u).mp hyu) with h | h <;> omega
  exact hdist.trans ((Nat.add_le_add_right (Finset.le_sup hyΛ) 1).trans (hrad ▸ hN))

/-- When `radBound Λ ρ ≤ N` and `N + 1 ≤ n`, every exterior boundary vertex of `Λ` and all of
its graph neighbors belong to `hG.ballFinset ρ n`. -/
theorem hBn_of_radBound {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] {ρ : V} {Λ : Finset V} {N n : ℕ} (hN : radBound (G := G) Λ ρ ≤ N)
    (hNn : N + 1 ≤ n) :
    ∀ u ∈ Λ.biUnion (fun y ↦ G.neighborFinset y) \ Λ,
      u ∈ hG.ballFinset ρ n ∧ G.neighborFinset u ⊆ hG.ballFinset ρ n := fun u hu ↦
  let huN := bdy_subset_ballFinset_of_radBound hG hN u hu
  ⟨ballFinset_mono hG ρ (by omega) huN, fun _ hv ↦
    ballFinset_mono hG ρ hNn (adj_mem_ballFinset_succ hG huN ((G.mem_neighborFinset u _).mp hv))⟩

/-- Real measure of a Boolean singleton `{b}` under `bernoulliMeasure true false (unitClamp p)`.
-/
theorem bernoulliMeasure_real_singleton {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false (unitClamp p)).real {b} =
      if b then p else 1 - p := by
  cases b
  · rw [measureReal_def, ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
      (measurableSet_singleton _) (by simp) (by simp)]
    simp [unitInterval.coe_symm_eq, hp.1, hp.2]
  · rw [measureReal_def, ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
      (measurableSet_singleton _) (by simp) (by simp)]
    simp [hp.1, hp.2]

private noncomputable def baseSiteBranch4 {V : Type*} (p : ℝ) (G : SimpleGraph V)
    [G.LocallyFinite] (Λ : Finset V) (η' : secondLayerSpace G) (i : V) :
    Kernel (V → Bool) Bool where
  toFun ζ := by
    classical
    exact if ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ ζ j = true
      then Measure.dirac false else ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
  measurable' := by
    classical
    let E : Set (V → Bool) :=
      { ζ | ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ ζ j = true }
    have hE : MeasurableSet E := by
      rw [show E = ⋃ j ∈ (G.neighborFinset i).filter (fun j ↦ j ∉ Λ ∧ η'.1 j = false),
          { ζ : V → Bool | ζ j = true } from by
        ext ζ; simp [E, G.mem_neighborFinset, and_left_comm, and_assoc]]
      exact Finset.measurableSet_biUnion _ fun j _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply j)
    exact Measurable.ite hE measurable_const measurable_const

private lemma baseSiteBranch4_apply {V : Type*} (p : ℝ) (G : SimpleGraph V)
    [G.LocallyFinite] (Λ : Finset V) (η' : secondLayerSpace G) (i : V) (ζ : V → Bool) :
    baseSiteBranch4 p G Λ η' i ζ = by
      classical
      exact if ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ ζ j = true
        then Measure.dirac false
        else ProbabilityTheory.bernoulliMeasure true false (unitClamp p) := rfl

/-- Four-branch single-site Markov kernel on `V → Bool` matching the single-site conditionals of
`baseCondMeasure` inside `B_{n-1}`. -/
noncomputable def baseSiteKernel {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (i : V) : Kernel (V → Bool) Bool := by
  classical
  exact if i ∈ Λ then Kernel.const (V → Bool) (Measure.dirac false)
    else if η'.1 i = true then Kernel.const (V → Bool) (Measure.dirac true)
    else if ∃ u ∈ hG.ballFinset ρ n \ Λ, G.Adj i u ∧ η'.1 u = true then
      Kernel.const (V → Bool) (Measure.dirac false)
    else baseSiteBranch4 p G Λ η' i

/-- Pointwise evaluation of `baseSiteKernel`. -/
theorem baseSiteKernel_apply {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (i : V) (ζ : V → Bool) :
    baseSiteKernel p hG ρ Λ η' n i ζ = by
      classical
      exact if i ∈ Λ then Measure.dirac false
        else if η'.1 i = true then Measure.dirac true
        else if ∃ u ∈ hG.ballFinset ρ n \ Λ, G.Adj i u ∧ η'.1 u = true then Measure.dirac false
        else if ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ ζ j = true then
          Measure.dirac false
        else ProbabilityTheory.bernoulliMeasure true false (unitClamp p) := by
  classical
  dsimp only [baseSiteKernel]
  by_cases h1 : i ∈ Λ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), Kernel.const_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  by_cases h2 : η'.1 i = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), Kernel.const_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  by_cases h3 : ∃ u ∈ hG.ballFinset ρ n \ Λ, G.Adj i u ∧ η'.1 u = true
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), Kernel.const_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3), ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
    baseSiteBranch4_apply]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every `baseSiteKernel p hG ρ Λ η' n i` is a Markov kernel. -/
instance instIsMarkovKernelBaseSiteKernel {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (p : ℝ) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V)
    (η' : secondLayerSpace G) (n : ℕ) (i : V) :
    IsMarkovKernel (baseSiteKernel p hG ρ Λ η' n i) := by
  classical
  refine ⟨fun ζ ↦ ?_⟩; rw [baseSiteKernel_apply]
  split_ifs <;> infer_instance

private lemma baseSiteKernel_eq_of_eq_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (p : ℝ) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (i : V) {η ζ : V → Bool} (heq : ∀ k ∈ G.neighborFinset i, η k = ζ k) :
    baseSiteKernel p hG ρ Λ η' n i η = baseSiteKernel p hG ρ Λ η' n i ζ := by
  classical
  have hiff : (∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ η j = true) ↔
      (∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ ζ j = true) :=
    exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [heq j hj]
  rw [baseSiteKernel_apply, baseSiteKernel_apply]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦
    ite_congr rfl (fun _ ↦ rfl) fun _ ↦
    ite_congr rfl (fun _ ↦ rfl) fun _ ↦
    ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `baseSiteKernel p hG ρ Λ η' n i` depends only on coordinates distinct from `i`. -/
theorem baseSiteKernel_boundaryOnly {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (i : V) (η ζ : V → Bool) (heq : ∀ k, k ≠ i → η k = ζ k) :
    baseSiteKernel p hG ρ Λ η' n i η = baseSiteKernel p hG ρ Λ η' n i ζ :=
  baseSiteKernel_eq_of_eq_neighbor p hG ρ Λ η' n i fun k hk ↦
    heq k (G.ne_of_adj ((G.mem_neighborFinset i k).mp hk)).symm

/-- `baseSiteKernel p hG ρ Λ η' n i` is quasilocal (in fact local on `G.neighborFinset i`). -/
theorem baseSiteKernel_quasilocal {V : Type*} [DecidableEq V] {G : SimpleGraph V} (p : ℝ)
    (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V) (η' : secondLayerSpace G)
    (n : ℕ) (i : V) :
    ∀ ε > 0, ∃ U : Finset V, ∀ η ζ, (∀ k ∈ U, η k = ζ k) →
      probTvDist (baseSiteKernel p hG ρ Λ η' n i η)
        (baseSiteKernel p hG ρ Λ η' n i ζ) ≤ ε := fun _ hε ↦
  ⟨G.neighborFinset i, fun η ζ heq ↦ by
    rw [baseSiteKernel_eq_of_eq_neighbor p hG ρ Λ η' n i heq, probTvDist_self]; exact hε.le⟩

/-- Two boundary configurations agreeing on `B_{N+1}(ρ)` induce identical `baseSiteKernel`s on
`B_N(ρ)` whenever `N + 1 ≤ n₁` and `N + 1 ≤ n₂`. -/
theorem baseSiteKernel_eq_of_eq_on_ball {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (p : ℝ) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V)
    {η₁' η₂' : secondLayerSpace G} {N n₁ n₂ : ℕ} (hn₁ : N + 1 ≤ n₁) (hn₂ : N + 1 ≤ n₂)
    (heq : ∀ x ∈ hG.ballFinset ρ (N + 1), η₁'.1 x = η₂'.1 x)
    {i : V} (hi : i ∈ hG.ballFinset ρ N) :
    baseSiteKernel p hG ρ Λ η₁' n₁ i = baseSiteKernel p hG ρ Λ η₂' n₂ i := by
  classical
  have heqi : η₁'.1 i = η₂'.1 i := heq i (ballFinset_mono hG ρ (Nat.le_succ N) hi)
  have hnb : ∀ u, G.Adj i u → u ∈ hG.ballFinset ρ (N + 1) := fun _ hu ↦
    adj_mem_ballFinset_succ hG hi hu
  have hex_iff : (∃ u ∈ hG.ballFinset ρ n₁ \ Λ, G.Adj i u ∧ η₁'.1 u = true) ↔
      (∃ u ∈ hG.ballFinset ρ n₂ \ Λ, G.Adj i u ∧ η₂'.1 u = true) :=
    exists_congr fun u ↦
      ⟨fun ⟨hu, hadj, hη⟩ ↦ ⟨Finset.mem_sdiff.mpr ⟨ballFinset_mono hG ρ hn₂ (hnb u hadj),
          (Finset.mem_sdiff.mp hu).2⟩, hadj, heq u (hnb u hadj) ▸ hη⟩,
       fun ⟨hu, hadj, hη⟩ ↦ ⟨Finset.mem_sdiff.mpr ⟨ballFinset_mono hG ρ hn₁ (hnb u hadj),
          (Finset.mem_sdiff.mp hu).2⟩, hadj, (heq u (hnb u hadj)).symm ▸ hη⟩⟩
  have hiff : ∀ ζ : V → Bool,
      (∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η₁'.1 j = false ∧ ζ j = true) ↔
      (∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η₂'.1 j = false ∧ ζ j = true) := fun ζ ↦
    exists_congr fun j ↦ and_congr_right fun hj ↦ by
      rw [heq j (hnb j ((G.mem_neighborFinset i j).mp hj))]
  ext ζ s _; rw [baseSiteKernel_apply, baseSiteKernel_apply]
  have heq_ite : (if i ∈ Λ then Measure.dirac false
      else if η₁'.1 i = true then Measure.dirac true
      else if ∃ u ∈ hG.ballFinset ρ n₁ \ Λ, G.Adj i u ∧ η₁'.1 u = true then Measure.dirac false
      else if ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η₁'.1 j = false ∧ ζ j = true then
        Measure.dirac false
      else ProbabilityTheory.bernoulliMeasure true false (unitClamp p)) =
      (if i ∈ Λ then Measure.dirac false
      else if η₂'.1 i = true then Measure.dirac true
      else if ∃ u ∈ hG.ballFinset ρ n₂ \ Λ, G.Adj i u ∧ η₂'.1 u = true then Measure.dirac false
      else if ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η₂'.1 j = false ∧ ζ j = true then
        Measure.dirac false
      else ProbabilityTheory.bernoulliMeasure true false (unitClamp p)) :=
    ite_congr rfl (fun _ ↦ rfl) fun _ ↦
      ite_congr (by rw [heqi]) (fun _ ↦ rfl) fun _ ↦
      ite_congr (propext hex_iff) (fun _ ↦ rfl) fun _ ↦
      ite_congr (propext (hiff ζ)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [heq_ite]

/-- Dobrushin interdependence bound for `baseSiteKernel p hG ρ Λ η' n` on a tree of maximum
degree at most `dMax + 1`. -/
theorem baseSiteKernel_dobrushin_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V)
    (Λ : Finset V) (η' : secondLayerSpace G) (n : ℕ) {dMax : ℕ}
    (hdeg : ∀ x, G.degree x ≤ dMax + 1) (i : V) :
    (∀ j ∉ G.neighborFinset i, dobrushinEntry (baseSiteKernel p hG ρ Λ η' n) i j = 0) ∧
      (∀ j ∈ G.neighborFinset i, G.dist ρ j ≤ G.dist ρ i + 1) ∧
      ∑ j ∈ G.neighborFinset i, dobrushinEntry (baseSiteKernel p hG ρ Λ η' n) i j ≤
        ((dMax : ℝ) + 1) * p := by
  classical
  let π := baseSiteKernel p hG ρ Λ η' n
  have hzero : ∀ j ∉ G.neighborFinset i, dobrushinEntry π i j = 0 := fun j hj ↦
    le_antisymm (dobrushinEntryOn_le_of_forall le_rfl fun η _ ζ _ heq ↦ by
      rw [baseSiteKernel_eq_of_eq_neighbor p hG ρ Λ η' n i fun k hk ↦
        heq k (fun hkj ↦ hj (hkj ▸ hk)), probTvDist_self])
      (dobrushinEntry_nonneg π i j)
  have hdist : ∀ j ∈ G.neighborFinset i, G.dist ρ j ≤ G.dist ρ i + 1 := fun j hj ↦ by
    rcases adj_dist_cases hG (ρ := ρ) ((G.mem_neighborFinset i j).mp hj) with h | h <;> omega
  have hle_p : ∀ j : V, dobrushinEntry π i j ≤ p := fun j ↦
    dobrushinEntryOn_le_of_forall hp.1.le fun η _ ζ _ _ ↦ by
      dsimp only [π, baseSiteKernel]; split_ifs
      · simp [Kernel.const_apply, hp.1.le]
      · simp [Kernel.const_apply, hp.1.le]
      · simp [Kernel.const_apply, hp.1.le]
      · dsimp only [baseSiteBranch4, Kernel.coe_mk]
        let β := ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
        have htv : probTvDist (Measure.dirac false) β = p := by
          rw [probTvDist_dirac_left,
            bernoulliMeasure_real_singleton (Set.Ioo_subset_Icc_self hp) false]
          simp
        split_ifs
        · rw [probTvDist_self]; exact hp.1.le
        · exact htv.le
        · rw [probTvDist_comm, htv]
        · rw [probTvDist_self]; exact hp.1.le
  have hsum : ∑ j ∈ G.neighborFinset i, dobrushinEntry π i j ≤ ((dMax : ℝ) + 1) * p := calc
    ∑ j ∈ G.neighborFinset i, dobrushinEntry π i j
      ≤ ∑ _ ∈ G.neighborFinset i, p := Finset.sum_le_sum fun j _ ↦ hle_p j
    _ = (G.degree i : ℝ) * p := by
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ ((dMax : ℝ) + 1) * p := mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg i) hp.1.le
  exact ⟨hzero, hdist, hsum⟩

private noncomputable def glueSite {V : Type*} [DecidableEq V] (i : V) (b : Bool)
    (τ : ↥({i}ᶜ : Set V) → Bool) : V → Bool :=
  fun k ↦ if h : k = i then b else τ ⟨k, h⟩

private lemma measurable_glueSite {V : Type*} [DecidableEq V] (i : V) :
    Measurable fun q : Bool × (↥({i}ᶜ : Set V) → Bool) ↦ glueSite i q.1 q.2 := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases h : k = i
  · simp only [glueSite, h, ↓reduceDIte]; exact measurable_fst
  · simp only [glueSite, h, ↓reduceDIte]
    exact (measurable_pi_apply (⟨k, h⟩ : ↥({i}ᶜ : Set V))).comp measurable_snd

private lemma bernoulliField_map_eval_domRestrict_eq {V : Type*} (p : ℝ) (i : V) :
    (bernoulliField V p).map (fun σ ↦ (σ i, ({i}ᶜ : Set V).domRestrict σ)) =
      (ProbabilityTheory.bernoulliMeasure true false (unitClamp p)).prod
        (Measure.infinitePi fun _ : ↥({i}ᶜ : Set V) ↦
          ProbabilityTheory.bernoulliMeasure true false (unitClamp p)) := by
  let β := ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
  let e₁ : (↥({i} : Set V) → Bool) → Bool := Function.eval ⟨i, Set.mem_singleton i⟩
  have he₁ : Measurable e₁ := measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set V))
  have hdisj : Disjoint ({i} : Set V) ({i}ᶜ) := disjoint_compl_right
  have hind := TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : V ↦ β) hdisj
  have hcomp : (fun σ : V → Bool ↦ (σ i, ({i}ᶜ : Set V).domRestrict σ)) =
      Prod.map e₁ id ∘ fun σ ↦ (({i} : Set V).domRestrict σ, ({i}ᶜ : Set V).domRestrict σ) := rfl
  have he₁_eq : (Measure.infinitePi fun _ : ↥({i} : Set V) ↦ β).map e₁ = β :=
    Measure.infinitePi_map_eval (fun _ : ↥({i} : Set V) ↦ β)
      (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set V))
  rw [bernoulliField_def, hcomp, ← Measure.map_map (he₁.prodMap measurable_id)
    ((Set.measurable_restrict ({i} : Set V)).prodMk (Set.measurable_restrict ({i}ᶜ : Set V))),
    hind, ← Measure.map_prod_map _ _ he₁ measurable_id, he₁_eq, Measure.map_id]

/-- Single-site DLR equation for `baseCondMeasure` and `baseSiteKernel` at every site inside
`hG.ballFinset ρ N` whenever `N + 1 ≤ n`. -/
theorem baseCondMeasure_siteDLR {V : Type*} [DecidableEq V] {G : SimpleGraph V} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hG : G.IsTree) [G.LocallyFinite] (ρ : V) (Λ : Finset V)
    (η' : secondLayerSpace G) {N n : ℕ} (hNn : N + 1 ≤ n) {i : V}
    (hi : i ∈ hG.ballFinset ρ N) {f : (V → Bool) → ℝ} (hf : Measurable f)
    {M : ℝ} (hf_bdd : ∀ σ, |f σ| ≤ M) :
    ∫ σ, f σ ∂(baseCondMeasure p hG ρ Λ η' n) =
      ∫ σ, siteCondExp (baseSiteKernel p hG ρ Λ η' n) i f σ
        ∂(baseCondMeasure p hG ρ Λ η' n) := by
  classical
  let Q := baseCondMeasure p hG ρ Λ η' n; let π := baseSiteKernel p hG ρ Λ η' n
  have := isProbabilityMeasure_baseCondMeasure hp hG ρ Λ η' n
  have hQ_ae : ∀ᵐ σ ∂Q, σ ∈ baseCondSet hG ρ Λ η' n := by
    rw [ae_iff]; dsimp only [Q]
    rw [baseCondMeasure_def, ProbabilityTheory.cond_apply
      (measurableSet_baseCondSet hG ρ Λ η' n),
      show {a | a ∉ baseCondSet hG ρ Λ η' n} = (baseCondSet hG ρ Λ η' n)ᶜ from rfl,
      Set.inter_compl_self, measure_empty, mul_zero]
  have hdirac_case : ∀ b : Bool, (∀ σ ∈ baseCondSet hG ρ Λ η' n, σ i = b) →
      (∀ σ ∈ baseCondSet hG ρ Λ η' n, π i σ = Measure.dirac b) →
      ∫ σ, f σ ∂Q = ∫ σ, siteCondExp π i f σ ∂Q := fun b hσb hπb ↦
    integral_congr_ae (hQ_ae.mono fun σ hσ ↦ by
      rw [siteCondExp_apply, hπb σ hσ, integral_dirac' (fun x ↦ f (updateCoord σ i x)) b
        (hf.comp (measurable_updateCoord_right σ i)).stronglyMeasurable,
        show updateCoord σ i b = σ from by
          ext k; rcases eq_or_ne k i with rfl | hki
          · rw [updateCoord_same, hσb σ hσ]
          · exact updateCoord_of_ne hki])
  by_cases hiΛ : i ∈ Λ
  · exact hdirac_case false (fun σ hσ ↦ (mem_baseCondSet_iff hG).mp hσ |>.1 i hiΛ)
      (fun σ _ ↦ by
        dsimp only [π]; rw [baseSiteKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hiΛ h)])
  by_cases hηi : η'.1 i = true
  · refine hdirac_case true (fun σ hσ ↦ ?_) fun σ _ ↦ by
      dsimp only [π]
      rw [baseSiteKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hiΛ),
        ite_eq_left_iff.mpr (fun h ↦ absurd hηi h)]
    have hb := (mem_baseCondSet_iff hG).mp hσ |>.2 i
      (Finset.mem_sdiff.mpr ⟨ballFinset_mono hG ρ (by omega) hi, hiΛ⟩)
    split_ifs at hb <;>
      [exact hb; (rw [hηi, removeIsolated_apply_eq_true] at hb; exact hb.1)]
  by_cases hadj_occ : ∃ u ∈ hG.ballFinset ρ n \ Λ, G.Adj i u ∧ η'.1 u = true
  · refine hdirac_case false (fun σ hσ ↦ ?_) fun σ _ ↦ by
      dsimp only [π]
      rw [baseSiteKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hiΛ),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hηi),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj_occ h)]
    obtain ⟨u, hu, hiu, hηu⟩ := hadj_occ
    have hb_all := (mem_baseCondSet_iff hG).mp hσ |>.2
    have hσu : σ u = true := by
      have hbu := hb_all u hu
      split_ifs at hbu <;>
        [exact hbu; (rw [hηu, removeIsolated_apply_eq_true] at hbu; exact hbu.1)]
    have hi_niso : i ∉ isolatedBdy G Λ η' := fun h ↦ hηi (mem_isolatedBdy_iff.mp h).2.2.1
    have hbi := hb_all i (Finset.mem_sdiff.mpr ⟨ballFinset_mono hG ρ (by omega) hi, hiΛ⟩)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_niso), Bool.eq_false_iff.mpr hηi,
      removeIsolated_apply_eq_false] at hbi
    exact hbi.elim id fun hnb ↦ absurd (hnb u hiu) (by simp [hσu])
  have hηif : η'.1 i = false := Bool.eq_false_iff.mpr hηi
  have hi_niso : i ∉ isolatedBdy G Λ η' := fun h ↦ hηi (mem_isolatedBdy_iff.mp h).2.2.1
  have hnb_false : ∀ u, G.Adj i u → u ∉ Λ → η'.1 u = false := fun u hadj huΛ ↦
    Bool.eq_false_iff.mpr fun htu ↦ hadj_occ ⟨u, Finset.mem_sdiff.mpr
      ⟨ballFinset_mono hG ρ hNn (adj_mem_ballFinset_succ hG hi hadj), huΛ⟩, hadj, htu⟩
  let Rest : Set (V → Bool) := { σ | (∀ y ∈ Λ, σ y = false) ∧
    ∀ u ∈ (hG.ballFinset ρ n \ Λ).erase i,
      if u ∈ isolatedBdy G Λ η' then σ u = true
      else removeIsolated G (updateCoord σ i false) u = η'.1 u }
  let P_i : (V → Bool) → Prop :=
    fun σ ↦ ∃ j ∈ G.neighborFinset i, j ∉ Λ ∧ η'.1 j = false ∧ σ j = true
  have hnb_upd : ∀ (σ : V → Bool) {u : V}, u ≠ i → ¬ G.Adj i u →
      ∀ w ∈ insert u (G.neighborFinset u), updateCoord σ i false w = σ w :=
    fun σ u hui hadj w hw ↦ updateCoord_of_ne fun hwi ↦ by
      subst hwi; exact (Finset.mem_insert.mp hw).elim hui.symm
        fun hwu ↦ hadj ((G.mem_neighborFinset u _).mp hwu).symm
  have hbase_iff : ∀ σ : V → Bool,
      σ ∈ baseCondSet hG ρ Λ η' n ↔ σ ∈ Rest ∧ (P_i σ → σ i = false) := fun σ ↦ by
    rw [mem_baseCondSet_iff]; constructor
    · rintro ⟨hΛ, hB⟩; refine ⟨⟨hΛ, fun u hu ↦ ?_⟩, fun ⟨j, hjnb, _, _, hσj⟩ ↦ ?_⟩
      · have hne := (Finset.mem_erase.mp hu).1; have huB := (Finset.mem_erase.mp hu).2
        have hbu := hB u huB; split_ifs at hbu ⊢
        · exact hbu
        · by_cases hadj : G.Adj i u
          · rw [hnb_false u hadj (Finset.mem_sdiff.mp huB).2,
              removeIsolated_apply_eq_false] at hbu ⊢
            exact hbu.elim (fun h ↦ Or.inl (by rw [updateCoord_of_ne hne]; exact h))
              fun hnb ↦ Or.inr fun w hwu ↦ by
                rcases eq_or_ne w i with rfl | hwi
                · simp
                · rw [updateCoord_of_ne hwi]; exact hnb w hwu
          · rw [removeIsolated_depends_on_closedNeighbor G (hnb_upd σ hne hadj), hbu]
      · have hbi := hB i (Finset.mem_sdiff.mpr ⟨ballFinset_mono hG ρ (by omega) hi, hiΛ⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_niso), hηif,
          removeIsolated_apply_eq_false] at hbi
        exact hbi.elim id fun hnb ↦
          absurd (hnb j ((G.mem_neighborFinset i j).mp hjnb)) (by simp [hσj])
    · rintro ⟨⟨hΛ, hR⟩, hP⟩; refine ⟨hΛ, fun u hu ↦ ?_⟩
      by_cases hui : u = i
      · subst hui; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_niso), hηif,
          removeIsolated_apply_eq_false]
        by_contra hcon; push Not at hcon; obtain ⟨hσu, j, hadj, hσj⟩ := hcon
        have hjΛ : j ∉ Λ := fun hj ↦ by have := hΛ j hj; simp [this] at hσj
        have huf := hP ⟨j, (G.mem_neighborFinset u j).mpr hadj, hjΛ, hnb_false j hadj hjΛ,
          Bool.eq_true_of_not_eq_false hσj⟩
        simp [huf] at hσu
      · have hbu := hR u (Finset.mem_erase.mpr ⟨hui, hu⟩); split_ifs at hbu ⊢
        · exact hbu
        · by_cases hadj : G.Adj i u
          · by_cases hσi : σ i = false
            · rwa [show updateCoord σ i false = σ from by
                ext k; rcases eq_or_ne k i with rfl | hki
                · rw [updateCoord_same, hσi]
                · exact updateCoord_of_ne hki] at hbu
            · have hσu : σ u = false := Bool.eq_false_iff.mpr fun htu ↦ hσi
                (hP ⟨u, (G.mem_neighborFinset i u).mpr hadj, (Finset.mem_sdiff.mp hu).2,
                  hnb_false u hadj (Finset.mem_sdiff.mp hu).2, htu⟩)
              rw [hnb_false u hadj (Finset.mem_sdiff.mp hu).2, removeIsolated_apply_eq_false]
              exact Or.inl hσu
          · rw [← removeIsolated_depends_on_closedNeighbor G (hnb_upd σ hui hadj), hbu]
  let β := ProbabilityTheory.bernoulliMeasure true false (unitClamp p)
  let μc : Measure (↥({i}ᶜ : Set V) → Bool) := Measure.infinitePi fun _ ↦ β
  have h_uncond : ∀ (g : (V → Bool) → ℝ), Measurable g → (∃ Mg, ∀ σ, |g σ| ≤ Mg) →
      ∫ σ in baseCondSet hG ρ Λ η' n, g σ ∂(bernoulliField V p) =
        ∫ τ, (∫ b, (baseCondSet hG ρ Λ η' n).indicator g (glueSite i b τ) ∂β) ∂μc := by
    intro g hg ⟨Mg, hg_bdd⟩
    let indg := (baseCondSet hG ρ Λ η' n).indicator g
    have hindg : Measurable indg := hg.indicator (measurableSet_baseCondSet hG ρ Λ η' n)
    have hint : Integrable (fun q : Bool × (↥({i}ᶜ : Set V) → Bool) ↦
        indg (glueSite i q.1 q.2)) (β.prod μc) :=
      Integrable.of_bound (hindg.comp (measurable_glueSite i)).aestronglyMeasurable (max Mg 0)
        (Eventually.of_forall fun q ↦ by
          dsimp only [indg]
          by_cases hq : glueSite i q.1 q.2 ∈ baseCondSet hG ρ Λ η' n
          · rw [Set.indicator_of_mem hq]; exact (hg_bdd _).trans (le_max_left _ _)
          · rw [Set.indicator_of_notMem hq, norm_zero]; exact le_max_right _ _)
    calc ∫ σ in baseCondSet hG ρ Λ η' n, g σ ∂(bernoulliField V p)
      _ = ∫ σ, indg (glueSite i (σ i) (({i}ᶜ : Set V).domRestrict σ)) ∂(bernoulliField V p) := by
        rw [← integral_indicator (measurableSet_baseCondSet hG ρ Λ η' n)]
        exact integral_congr_ae (Eventually.of_forall fun σ ↦ by
          dsimp only [indg]
          rw [show glueSite i (σ i) (({i}ᶜ : Set V).domRestrict σ) = σ from by
            ext k; by_cases hk : k = i <;> simp [glueSite, hk]])
      _ = ∫ q, indg (glueSite i q.1 q.2)
          ∂((bernoulliField V p).map fun σ ↦ (σ i, ({i}ᶜ : Set V).domRestrict σ)) := by
        rw [integral_map
          ((measurable_pi_apply i).prodMk (Set.measurable_restrict ({i}ᶜ : Set V))).aemeasurable
          (hindg.comp (measurable_glueSite i)).aestronglyMeasurable]
      _ = ∫ τ, (∫ b, indg (glueSite i b τ) ∂β) ∂μc := by
        rw [bernoulliField_map_eval_domRestrict_eq p i]
        exact MeasureTheory.integral_prod_symm _ hint
  have hP_eq_b : ∀ b : Bool, ∀ τ, P_i (glueSite i b τ) ↔ P_i (glueSite i false τ) := fun _ τ ↦
    exists_congr fun j ↦ and_congr_right fun hj ↦ by
      simp [glueSite, (G.ne_of_adj ((G.mem_neighborFinset i j).mp hj)).symm]
  have hRest_eq : ∀ b : Bool, ∀ τ, glueSite i b τ ∈ Rest ↔ glueSite i false τ ∈ Rest :=
    fun b τ ↦ and_congr (forall₂_congr fun y hyΛ ↦ by
      simp [glueSite, show y ≠ i from fun h ↦ hiΛ (h ▸ hyΛ)]) (forall₂_congr fun u hu ↦ by
      have hupd : updateCoord (glueSite i b τ) i false = updateCoord (glueSite i false τ) i false :=
        by ext k; rcases eq_or_ne k i with rfl | hki <;>
          [simp; simp [glueSite, updateCoord_of_ne hki, hki]]
      split_ifs <;> [simp [glueSite, (Finset.mem_erase.mp hu).1]; rw [hupd]])
  have hpi_glue : ∀ (b : Bool) (τ : ↥({i}ᶜ : Set V) → Bool), π i (glueSite i b τ) =
      if P_i (glueSite i false τ) then Measure.dirac false else β := fun b τ ↦ by
    dsimp only [π]
    rw [baseSiteKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hiΛ),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hηi),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hadj_occ)]
    by_cases hP : P_i (glueSite i false τ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hP_eq_b b τ).mpr hP) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hP h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hP_eq_b b τ).mp h) hP),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
  have houter_congr : ∀ τ : ↥({i}ᶜ : Set V) → Bool,
      ∫ b, (baseCondSet hG ρ Λ η' n).indicator f (glueSite i b τ) ∂β =
      ∫ b, (baseCondSet hG ρ Λ η' n).indicator (siteCondExp π i f)
        (glueSite i b τ) ∂β := fun τ ↦ by
    by_cases hR : glueSite i false τ ∈ Rest
    · by_cases hP : P_i (glueSite i false τ)
      · have hmem : ∀ b, glueSite i b τ ∈ baseCondSet hG ρ Λ η' n ↔ b = false := fun b ↦ by
          rw [hbase_iff, hRest_eq b τ, hP_eq_b b τ]; simp [hR, hP, glueSite]
        refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
        by_cases hb : b = false
        · subst hb; dsimp only
          rw [Set.indicator_of_mem ((hmem false).mpr rfl),
            Set.indicator_of_mem ((hmem false).mpr rfl), siteCondExp_apply, hpi_glue false τ,
            ite_eq_left_iff.mpr (fun h ↦ absurd hP h),
            integral_dirac' (fun x ↦ f (updateCoord (glueSite i false τ) i x)) false
              (hf.comp (measurable_updateCoord_right _ i)).stronglyMeasurable]
          congr 1; ext k; rcases eq_or_ne k i with rfl | hki <;>
            [simp [glueSite]; simp [glueSite, updateCoord_of_ne hki, hki]]
        · dsimp only
          rw [Set.indicator_of_notMem (mt (hmem b).mp hb),
            Set.indicator_of_notMem (mt (hmem b).mp hb)]
      · have hmem : ∀ b, glueSite i b τ ∈ baseCondSet hG ρ Λ η' n := fun b ↦ by
          rw [hbase_iff, hRest_eq b τ, hP_eq_b b τ]; exact ⟨hR, fun h ↦ absurd h hP⟩
        have hRHS : (fun b ↦ (baseCondSet hG ρ Λ η' n).indicator (siteCondExp π i f)
            (glueSite i b τ)) = fun _ ↦ ∫ b', f (glueSite i b' τ) ∂β := funext fun b ↦ by
          rw [Set.indicator_of_mem (hmem b), siteCondExp_apply, hpi_glue b τ,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hP)]
          congr 1; ext b'; congr 1; ext k; rcases eq_or_ne k i with rfl | hki <;>
            [simp [glueSite]; simp [glueSite, updateCoord_of_ne hki, hki]]
        rw [show (fun b ↦ (baseCondSet hG ρ Λ η' n).indicator f (glueSite i b τ)) =
            fun b ↦ f (glueSite i b τ) from funext fun b ↦ Set.indicator_of_mem (hmem b) _,
          hRHS, integral_const, probReal_univ, one_smul]
    · have hnot : ∀ b, glueSite i b τ ∉ baseCondSet hG ρ Λ η' n := fun b hm ↦
        hR ((hRest_eq b τ).mp ((hbase_iff _).mp hm).1)
      simp [Set.indicator_of_notMem (hnot _)]
  have hdiv : ∀ (g : (V → Bool) → ℝ), ∫ σ, g σ ∂Q =
      ((bernoulliField V p).real (baseCondSet hG ρ Λ η' n))⁻¹ *
        ∫ σ in baseCondSet hG ρ Λ η' n, g σ ∂(bernoulliField V p) := fun g ↦ by
    dsimp only [Q]; rw [baseCondMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def]
  rw [hdiv f, hdiv (siteCondExp π i f), h_uncond f hf ⟨M, hf_bdd⟩,
    h_uncond (siteCondExp π i f) (measurable_siteCondExp π i hf)
      ⟨M, abs_siteCondExp_le π i hf_bdd⟩,
    integral_congr_ae (Eventually.of_forall houter_congr)]

end DecoupledSiteSpecification

end Papers.arxiv_2304_03102
