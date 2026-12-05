module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Teddy Seidenfeld,
   "Constriction for sets of probabilities", arXiv:2301.05655, https://arxiv.org/abs/2301.05655.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2301_05655.Defs
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Finset.Interval
import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 4.1 (Background): Choquet Capacities, `k`-Monotone Orders, and Belief Functions

This module formalizes the capacity and belief-function background of Section 4.1 (`\label{data}`,
lines 486–527) of `arXiv:2301.05655` inside `namespace Papers.arxiv_2301_05655`
under standard Lean axioms:

1. **Normalized Choquet capacities and compatible cores (`\label{choq_def}`, lines 490–495)**:
   `IsNormChoquetCapacity`, `conjugateCap`, `compatibleCore`, `[0, 1]` bounds, complement
   conjugacy, credal envelope instances, and convexity of the compatible core.
2. **`k`-monotone and `k`-alternating capacities (`\label{k-order}`, `\eqref{k-mon}`,
   `\eqref{k-alt}`, lines 497–507)**: `IsKMonotoneCapacity`, `IsKAlternatingCapacity`,
   conjugacy duality `isKAlternatingCapacity_conjugateCap_iff`, order monotonicity, and the
   convex (`k = 2`) supermodularity/submodularity characterizations.
3. **Belief functions and Möbius mass functions (`\label{belief}`,
   `\eqref{mass_funct}`, lines 508–527)**: `IsBeliefFunction`, `finsetMass`, `beliefOfMass`,
   explicit alternating subset formula `finsetMass_eq_sum_powerset`, normalization and Möbius
   inversion uniqueness, Shafer's characterization `isBeliefFunction_iff_finsetMass_nonneg`, and
   exact envelope recovery on `compatibleCore ν` for finite discrete spaces.
-/

public section

namespace Papers.arxiv_2301_05655

open MeasureTheory Set
open scoped ENNReal Finset Function NNReal ProbabilityTheory

/-! ### 1. Normalized Choquet capacities, conjugate capacities, and compatible cores -/

section ChoquetCapacities

/-- **Conjugate set function** `A ↦ 1 - ν(Aᶜ)` associated with a set function `ν : Set Ω → ℝ`. -/
def conjugateCap {Ω : Type*} (ν : Set Ω → ℝ) (A : Set Ω) : ℝ :=
  1 - ν Aᶜ

/-- Definitional unfolding of `conjugateCap`. -/
theorem conjugateCap_def {Ω : Type*} (ν : Set Ω → ℝ) :
    conjugateCap ν = fun A ↦ 1 - ν Aᶜ := by
  rfl

@[simp, grind =] theorem conjugateCap_apply {Ω : Type*} (ν : Set Ω → ℝ) (A : Set Ω) :
    conjugateCap ν A = 1 - ν Aᶜ := by
  rfl

/-- Taking the conjugate set function twice recovers `ν` identically. -/
@[simp] theorem conjugateCap_conjugateCap {Ω : Type*} (ν : Set Ω → ℝ) :
    conjugateCap (conjugateCap ν) = ν := by
  ext A
  simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Normalized Choquet capacity** on `(Ω, 𝓕)`: `ν(∅) = 0`, `ν(Ω) = 1`, and monotonicity
`ν(A) ≤ ν(B)` for all measurable `A ⊆ B`. -/
def IsNormChoquetCapacity (ν : Set Ω → ℝ) : Prop :=
  ν ∅ = 0 ∧ ν Set.univ = 1 ∧
    ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B

/-- Definitional unfolding of `IsNormChoquetCapacity`. -/
theorem isNormChoquetCapacity_def (ν : Set Ω → ℝ) :
    IsNormChoquetCapacity ν =
      (ν ∅ = 0 ∧ ν Set.univ = 1 ∧
        ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B) := by
  rfl

@[simp, grind =] theorem isNormChoquetCapacity_iff {ν : Set Ω → ℝ} :
    IsNormChoquetCapacity ν ↔
      ν ∅ = 0 ∧ ν Set.univ = 1 ∧
        ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → ν A ≤ ν B := by
  rfl

/-- Value of a normalized Choquet capacity on `∅`. -/
theorem IsNormChoquetCapacity.apply_empty {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    ν ∅ = 0 :=
  hν.1

/-- Value of a normalized Choquet capacity on `Set.univ`. -/
theorem IsNormChoquetCapacity.apply_univ {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    ν Set.univ = 1 :=
  hν.2.1

/-- Monotonicity of a normalized Choquet capacity on measurable sets. -/
theorem IsNormChoquetCapacity.mono {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    ν A ≤ ν B :=
  hν.2.2 hA hB hAB

/-- Existence of a normalized Choquet capacity forces the state space `Ω` to be nonempty. -/
theorem IsNormChoquetCapacity.nonempty {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    Nonempty Ω := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr hemp
  have h01 : (1 : ℝ) = 0 := by rw [← hν.apply_univ, huniv, hν.apply_empty]
  norm_num at h01

/-- Every measurable event has nonnegative capacity under `IsNormChoquetCapacity`. -/
theorem IsNormChoquetCapacity.apply_nonneg {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν)
    {A : Set Ω} (hA : MeasurableSet A) : 0 ≤ ν A := by
  rw [← hν.apply_empty]
  exact hν.mono MeasurableSet.empty hA (Set.empty_subset A)

/-- Every measurable event has capacity at most `1` under `IsNormChoquetCapacity`. -/
theorem IsNormChoquetCapacity.apply_le_one {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν)
    {A : Set Ω} (hA : MeasurableSet A) : ν A ≤ 1 := by
  rw [← hν.apply_univ]
  exact hν.mono hA MeasurableSet.univ (Set.subset_univ A)

/-- Every measurable event maps into `[0, 1]` under `IsNormChoquetCapacity`. -/
theorem IsNormChoquetCapacity.apply_mem_Icc {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν)
    {A : Set Ω} (hA : MeasurableSet A) : ν A ∈ Set.Icc 0 1 :=
  ⟨hν.apply_nonneg hA, hν.apply_le_one hA⟩

/-- The conjugate of a normalized Choquet capacity is a normalized Choquet capacity. -/
theorem IsNormChoquetCapacity.conjugateCap {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    IsNormChoquetCapacity (conjugateCap ν) := by
  refine ⟨by simp [hν.apply_univ], by simp [hν.apply_empty], fun A B hA hB hAB ↦ ?_⟩
  simp only [conjugateCap_apply]
  linarith [hν.mono hB.compl hA.compl (Set.compl_subset_compl.mpr hAB)]

theorem isNormChoquetCapacity_conjugateCap_iff {ν : Set Ω → ℝ} :
    IsNormChoquetCapacity (conjugateCap ν) ↔ IsNormChoquetCapacity ν :=
  ⟨fun h ↦ conjugateCap_conjugateCap ν ▸ h.conjugateCap, IsNormChoquetCapacity.conjugateCap⟩

/-- For any nonempty credal set `𝓟`, `credalLowerProb 𝓟` is a normalized Choquet capacity. -/
theorem isNormChoquetCapacity_credalLowerProb {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) : IsNormChoquetCapacity (credalLowerProb 𝓟) :=
  ⟨credalLowerProb_empty_event 𝓟, credalLowerProb_univ h𝓟,
    fun _ _ _ _ hAB ↦ credalLowerProb_mono_set h𝓟 hAB⟩

/-- For any nonempty credal set `𝓟`, `credalUpperProb 𝓟` is a normalized Choquet capacity. -/
theorem isNormChoquetCapacity_credalUpperProb {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) : IsNormChoquetCapacity (credalUpperProb 𝓟) :=
  ⟨credalUpperProb_empty_event 𝓟, credalUpperProb_univ h𝓟,
    fun _ _ _ _ hAB ↦ credalUpperProb_mono_set h𝓟 hAB⟩

/-- On measurable sets, `credalUpperProb 𝓟` coincides with `conjugateCap (credalLowerProb 𝓟)`. -/
theorem credalUpperProb_eq_conjugateCap_credalLowerProb {𝓟 : Set (ProbabilityMeasure Ω)}
    (h𝓟 : 𝓟.Nonempty) {A : Set Ω} (hA : MeasurableSet A) :
    credalUpperProb 𝓟 A = conjugateCap (credalLowerProb 𝓟) A :=
  credalUpperProb_eq_one_sub_credalLowerProb_compl h𝓟 hA

/-- **Compatible core** `{P ∈ Δ(Ω, 𝓕) | ∀ A ∈ 𝓕, ν(A) ≤ P(A)}` of probability measures dominating
a set function `ν` on all measurable events. -/
def compatibleCore (ν : Set Ω → ℝ) : Set (ProbabilityMeasure Ω) :=
  {P : ProbabilityMeasure Ω | ∀ ⦃A : Set Ω⦄, MeasurableSet A → ν A ≤ (P : Measure Ω).real A}

/-- Definitional unfolding of `compatibleCore`. -/
theorem compatibleCore_def (ν : Set Ω → ℝ) :
    compatibleCore ν =
      {P : ProbabilityMeasure Ω |
        ∀ ⦃A : Set Ω⦄, MeasurableSet A → ν A ≤ (P : Measure Ω).real A} := by
  rfl

@[simp, grind =] theorem mem_compatibleCore_iff {ν : Set Ω → ℝ} {P : ProbabilityMeasure Ω} :
    P ∈ compatibleCore ν ↔ ∀ ⦃A : Set Ω⦄, MeasurableSet A → ν A ≤ (P : Measure Ω).real A := by
  rfl

/-- Every probability measure in `compatibleCore ν` is bounded above by `conjugateCap ν` on
measurable events. -/
theorem measureReal_le_conjugateCap_of_mem_compatibleCore {ν : Set Ω → ℝ}
    {P : ProbabilityMeasure Ω} (hP : P ∈ compatibleCore ν) {A : Set Ω} (hA : MeasurableSet A) :
    (P : Measure Ω).real A ≤ conjugateCap ν A := by
  rw [conjugateCap_apply]
  have hcompl : (P : Measure Ω).real A + (P : Measure Ω).real Aᶜ = 1 := by
    have hprob := probReal_univ (μ := (P : Measure Ω))
    rw [← Set.union_compl_self A,
      measureReal_union (Disjoint.symm disjoint_compl_left) hA.compl] at hprob
    exact hprob
  linarith [mem_compatibleCore_iff.mp hP hA.compl]

/-- Finite convex combinations preserve membership in `compatibleCore ν`. -/
theorem convexCombProbMeasure_mem_compatibleCore {ι : Type*} {ν : Set Ω → ℝ} {s : Finset ι}
    {w : ι → ℝ} (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1)
    {F : ι → ProbabilityMeasure Ω} (hF : ∀ i ∈ s, F i ∈ compatibleCore ν) :
    convexCombProbMeasure s w hw₀ hw₁ F ∈ compatibleCore ν := by
  rw [mem_compatibleCore_iff]
  intro A hA
  rw [convexCombProbMeasure_real_apply]
  calc ν A = (∑ i ∈ s, w i) * ν A := by rw [hw₁, one_mul]
    _ = ∑ i ∈ s, w i * ν A := Finset.sum_mul s w (ν A)
    _ ≤ ∑ i ∈ s, w i * (F i : Measure Ω).real A :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (mem_compatibleCore_iff.mp (hF i hi) hA) (hw₀ i hi)

/-- The compatible core is closed under finite convex hulls. -/
@[simp] theorem credalConvexHull_compatibleCore (ν : Set Ω → ℝ) :
    credalConvexHull (compatibleCore ν) = compatibleCore ν := by
  apply Set.Subset.antisymm
  · intro Q hQ
    rcases mem_credalConvexHull_iff.mp hQ with ⟨s, w, hw₀, hw₁, hs, rfl⟩
    exact convexCombProbMeasure_mem_compatibleCore hw₀ hw₁ fun P hP ↦ hs hP
  · exact subset_credalConvexHull (compatibleCore ν)

/-- Whenever `compatibleCore ν` is nonempty, `ν` is bounded above by the lower probability envelope
of `compatibleCore ν` on measurable events. -/
theorem le_credalLowerProb_compatibleCore {ν : Set Ω → ℝ} (hne : (compatibleCore ν).Nonempty)
    {A : Set Ω} (hA : MeasurableSet A) :
    ν A ≤ credalLowerProb (compatibleCore ν) A := by
  rw [credalLowerProb_eq_sInf_probValues]
  refine le_csInf (probValues_nonempty.mpr hne) fun r hr ↦ ?_
  rcases mem_probValues_iff.mp hr with ⟨P, hP, rfl⟩
  exact mem_compatibleCore_iff.mp hP hA

/-- Whenever `compatibleCore ν` is nonempty, the upper probability envelope of `compatibleCore ν`
is bounded above by `conjugateCap ν` on measurable events. -/
theorem credalUpperProb_compatibleCore_le {ν : Set Ω → ℝ} (hne : (compatibleCore ν).Nonempty)
    {A : Set Ω} (hA : MeasurableSet A) :
    credalUpperProb (compatibleCore ν) A ≤ conjugateCap ν A := by
  rw [credalUpperProb_eq_conjugateCap_credalLowerProb hne hA, conjugateCap_apply,
    conjugateCap_apply]
  linarith [le_credalLowerProb_compatibleCore hne hA.compl]

/-- Canonical coercion of a normalized Choquet capacity `ν` on a finite discrete measurable
space `Ω` to `ProbabilityTheory.FiniteCapacity Ω`. -/
@[expose] def toFiniteCapacity [Fintype Ω] [DiscreteMeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    ProbabilityTheory.FiniteCapacity Ω where
  toFun K := ν (K : Set Ω)
  map_empty' := by simpa using hν.apply_empty
  map_univ' := by simpa using hν.apply_univ
  mono' _ _ hAB :=
    hν.mono MeasurableSet.of_discrete MeasurableSet.of_discrete (Finset.coe_subset.mpr hAB)

/-- Definitional unfolding of `toFiniteCapacity`. -/
theorem toFiniteCapacity_def [Fintype Ω] [DiscreteMeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    ⇑(toFiniteCapacity hν) = fun K : Finset Ω ↦ ν (K : Set Ω) :=
  rfl

/-- Pointwise evaluation of `toFiniteCapacity`. -/
@[simp, grind =] theorem toFiniteCapacity_apply [Fintype Ω] [DiscreteMeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) (K : Finset Ω) :
    toFiniteCapacity hν K = ν (K : Set Ω) :=
  rfl

/-- On a finite discrete measurable space `Ω`, membership `P ∈ compatibleCore ν` is equivalent
to membership of its singleton mass vector `x ↦ P({x})` in
`ProbabilityTheory.capacityCore (toFiniteCapacity hν)`. -/
theorem mem_compatibleCore_iff_mem_capacityCore [Fintype Ω] [DiscreteMeasurableSpace Ω]
    {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) {P : ProbabilityMeasure Ω} :
    P ∈ compatibleCore ν ↔
      (fun x : Ω ↦ (P : Measure Ω).real {x}) ∈
        ProbabilityTheory.capacityCore (toFiniteCapacity hν) := by
  classical
  have hP_finset : ∀ K : Finset Ω,
      (P : Measure Ω).real (K : Set Ω) = ∑ x ∈ K, (P : Measure Ω).real {x} := by
    intro K
    induction K using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        measureReal_union (Set.disjoint_singleton_left.mpr ha) MeasurableSet.of_discrete, ih,
        Finset.sum_insert ha]
  have hp_dist : ProbabilityTheory.IsProbDist (fun x : Ω ↦ (P : Measure Ω).real {x}) := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, ?_⟩
    have huniv := hP_finset Finset.univ
    rw [Finset.coe_univ, probReal_univ] at huniv
    exact huniv.symm
  rw [mem_compatibleCore_iff, ProbabilityTheory.mem_capacityCore_iff]
  refine ⟨fun hP ↦ ⟨hp_dist, fun K ↦ ?_⟩, fun ⟨_, hdom⟩ A _ ↦ ?_⟩
  · rw [toFiniteCapacity_apply, ← hP_finset K]
    exact hP MeasurableSet.of_discrete
  · have hle := hdom A.toFinset
    rw [toFiniteCapacity_apply, ← hP_finset A.toFinset, Set.coe_toFinset] at hle
    exact hle

end ChoquetCapacities

/-! ### 2. `k`-monotone and `k`-alternating capacities -/

section KOrderCapacities

private lemma sum_powerset_filter_nonempty_neg_one_pow {α : Type*} {J : Finset α}
    (hJ : J.Nonempty) :
    ∑ I ∈ J.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#I - 1) = 1 := by
  classical
  have htot : (∑ I ∈ J.powerset, (-1 : ℝ) ^ #I) = 0 := by
    have hz := Finset.sum_powerset_neg_one_pow_card_of_nonempty hJ
    exact_mod_cast hz
  have hsplit : J.powerset.filter (·.Nonempty) = J.powerset.erase ∅ := by
    ext I
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [hsplit]
  have hempty : (∅ : Finset α) ∈ J.powerset := Finset.empty_mem_powerset J
  have hadd := Finset.add_sum_erase J.powerset (fun I ↦ (-1 : ℝ) ^ #I) hempty
  rw [htot, Finset.card_empty, pow_zero] at hadd
  have hneg : ∑ I ∈ J.powerset.erase ∅, (-1 : ℝ) ^ #I =
      -(∑ I ∈ J.powerset.erase ∅, (-1 : ℝ) ^ (#I - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
    have hcard : #I = (#I - 1) + 1 := (Nat.sub_add_cancel hne.card_pos).symm
    conv_lhs => rw [hcard]
    rw [pow_succ, mul_neg_one]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **`k`-monotone Choquet capacity** (Choquet capacity of order `k`): a normalized Choquet
capacity satisfying the inclusion-exclusion lower bound for every measurable `A` and `k`-tuple of
measurable subsets `S i ⊆ A`. -/
def IsKMonotoneCapacity (k : ℕ) (ν : Set Ω → ℝ) : Prop :=
  IsNormChoquetCapacity ν ∧
    ∀ (A : Set Ω) (S : Fin k → Set Ω),
      MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, S i ⊆ A) →
        (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i)) ≤ ν A

/-- Definitional unfolding of `IsKMonotoneCapacity`. -/
theorem isKMonotoneCapacity_def (k : ℕ) (ν : Set Ω → ℝ) :
    IsKMonotoneCapacity k ν =
      (IsNormChoquetCapacity ν ∧
        ∀ (A : Set Ω) (S : Fin k → Set Ω),
          MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, S i ⊆ A) →
            (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
              (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i)) ≤ ν A) := by
  rfl

@[simp, grind =] theorem isKMonotoneCapacity_iff {k : ℕ} {ν : Set Ω → ℝ} :
    IsKMonotoneCapacity k ν ↔
      IsNormChoquetCapacity ν ∧
        ∀ (A : Set Ω) (S : Fin k → Set Ω),
          MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, S i ⊆ A) →
            (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
              (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i)) ≤ ν A := by
  rfl

/-- **`k`-alternating capacity**: a normalized Choquet capacity satisfying the alternating union
upper bound for every measurable `A` and `k`-tuple of measurable supersets `A ⊆ S i`. -/
def IsKAlternatingCapacity (k : ℕ) (u : Set Ω → ℝ) : Prop :=
  IsNormChoquetCapacity u ∧
    ∀ (A : Set Ω) (S : Fin k → Set Ω),
      MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, A ⊆ S i) →
        u A ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
          (-1 : ℝ) ^ (#I - 1) * u (⋃ i ∈ I, S i)

/-- Definitional unfolding of `IsKAlternatingCapacity`. -/
theorem isKAlternatingCapacity_def (k : ℕ) (u : Set Ω → ℝ) :
    IsKAlternatingCapacity k u =
      (IsNormChoquetCapacity u ∧
        ∀ (A : Set Ω) (S : Fin k → Set Ω),
          MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, A ⊆ S i) →
            u A ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
              (-1 : ℝ) ^ (#I - 1) * u (⋃ i ∈ I, S i)) := by
  rfl

@[simp, grind =] theorem isKAlternatingCapacity_iff {k : ℕ} {u : Set Ω → ℝ} :
    IsKAlternatingCapacity k u ↔
      IsNormChoquetCapacity u ∧
        ∀ (A : Set Ω) (S : Fin k → Set Ω),
          MeasurableSet A → (∀ i, MeasurableSet (S i)) → (∀ i, A ⊆ S i) →
            u A ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty),
              (-1 : ℝ) ^ (#I - 1) * u (⋃ i ∈ I, S i) := by
  rfl

/-- **Conjugacy duality** for `1 ≤ k`: `conjugateCap ν` is `k`-alternating if and only if `ν` is
`k`-monotone. -/
theorem isKAlternatingCapacity_conjugateCap_iff {k : ℕ} (hk : 1 ≤ k) {ν : Set Ω → ℝ} :
    IsKAlternatingCapacity k (conjugateCap ν) ↔ IsKMonotoneCapacity k ν := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hones := sum_powerset_filter_nonempty_neg_one_pow huniv_ne
  let U := (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty)
  have hsum_eq : ∀ S : Fin k → Set Ω,
      (∑ I ∈ U, (-1 : ℝ) ^ (#I - 1) * conjugateCap ν (⋃ i ∈ I, S i)) =
        1 - ∑ I ∈ U, (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, (S i)ᶜ) := by
    intro S
    have hterm : ∀ I ∈ U, (-1 : ℝ) ^ (#I - 1) * conjugateCap ν (⋃ i ∈ I, S i) =
        (-1 : ℝ) ^ (#I - 1) - (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, (S i)ᶜ) := by
      intro I _
      simp only [conjugateCap_apply, Set.compl_iUnion, mul_sub, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hones]
  constructor
  · rintro ⟨hcap, halt⟩
    refine ⟨isNormChoquetCapacity_conjugateCap_iff.mp hcap, fun A S hA hS hSA ↦ ?_⟩
    have h := halt Aᶜ (fun i ↦ (S i)ᶜ) hA.compl (fun i ↦ (hS i).compl)
      (fun i ↦ Set.compl_subset_compl.mpr (hSA i))
    rw [hsum_eq] at h
    simp only [conjugateCap_apply, compl_compl] at h
    linarith
  · rintro ⟨hcap, hmon⟩
    refine ⟨hcap.conjugateCap, fun A S hA hS hAS ↦ ?_⟩
    have h := hmon Aᶜ (fun i ↦ (S i)ᶜ) hA.compl (fun i ↦ (hS i).compl)
      (fun i ↦ Set.compl_subset_compl.mpr (hAS i))
    rw [hsum_eq, conjugateCap_apply]
    linarith

private lemma fin2_powerset_filter_nonempty_sum (f : Finset (Fin 2) → ℝ) :
    (∑ I ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (·.Nonempty), f I) =
      f {0} + f {1} + f {0, 1} := by
  have heq : (Finset.univ : Finset (Fin 2)).powerset.filter (·.Nonempty) =
      ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  rw [heq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Convex capacity characterization (`k = 2`)**: `ν` is `2`-monotone if and only if `ν` is a
normalized Choquet capacity satisfying supermodularity `ν(A) + ν(B) - ν(A ∩ B) ≤ ν(A ∪ B)` for all
measurable `A, B`. -/
theorem isKMonotoneCapacity_two_iff {ν : Set Ω → ℝ} :
    IsKMonotoneCapacity 2 ν ↔
      IsNormChoquetCapacity ν ∧
        ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B →
          ν A + ν B - ν (A ∩ B) ≤ ν (A ∪ B) := by
  have heval : ∀ S : Fin 2 → Set Ω,
      (∑ I ∈ (Finset.univ : Finset (Fin 2)).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i)) =
        ν (S 0) + ν (S 1) - ν (S 0 ∩ S 1) := by
    intro S
    rw [fin2_powerset_filter_nonempty_sum]
    have h01 : #({0, 1} : Finset (Fin 2)) = 2 := by decide
    have hi01 : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), S i) = S 0 ∩ S 1 := by
      ext x; simp
    simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul, Finset.mem_singleton,
      iInter_iInter_eq_left, h01, hi01]
    norm_num
    ring
  constructor
  · rintro ⟨hcap, hmon⟩
    refine ⟨hcap, fun A B hA hB ↦ ?_⟩
    let S : Fin 2 → Set Ω := ![A, B]
    have hS_meas : ∀ i, MeasurableSet (S i) := Fin.forall_fin_two.mpr ⟨hA, hB⟩
    have hS_sub : ∀ i, S i ⊆ A ∪ B :=
      Fin.forall_fin_two.mpr ⟨Set.subset_union_left, Set.subset_union_right⟩
    have h := hmon (A ∪ B) S (hA.union hB) hS_meas hS_sub
    rw [heval] at h
    exact h
  · rintro ⟨hcap, hsup⟩
    refine ⟨hcap, fun A S hA hS hSA ↦ ?_⟩
    rw [heval]
    exact (hsup (hS 0) (hS 1)).trans
      (hcap.mono ((hS 0).union (hS 1)) hA (Set.union_subset (hSA 0) (hSA 1)))

/-- **Dual `2`-alternating submodularity**: if `ν` is `2`-monotone, then `conjugateCap ν` is
submodular (`u(A ∪ B) + u(A ∩ B) ≤ u(A) + u(B)`) on measurable sets. -/
theorem IsKMonotoneCapacity.conjugateCap_union_add_inter_le {ν : Set Ω → ℝ}
    (h2 : IsKMonotoneCapacity 2 ν) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    conjugateCap ν (A ∪ B) + conjugateCap ν (A ∩ B) ≤
      conjugateCap ν A + conjugateCap ν B := by
  have hsup := (isKMonotoneCapacity_two_iff.mp h2).2 hA.compl hB.compl
  simp only [conjugateCap_apply, Set.compl_union, Set.compl_inter]
  linarith

/-- If `ν` is `2`-monotone and `E` is measurable, then `ν E + ν Eᶜ ≤ 1`. -/
theorem IsKMonotoneCapacity.add_compl_le_one {ν : Set Ω → ℝ} (h2 : IsKMonotoneCapacity 2 ν)
    {E : Set Ω} (hE : MeasurableSet E) : ν E + ν Eᶜ ≤ 1 := by
  have hsup := (isKMonotoneCapacity_two_iff.mp h2).2 hE hE.compl
  rw [Set.inter_compl_self, Set.union_compl_self, h2.1.apply_empty, h2.1.apply_univ] at hsup
  linarith

/-- Every normalized Choquet capacity is vacuously `0`-monotone. -/
theorem isKMonotoneCapacity_zero {ν : Set Ω → ℝ} (hν : IsNormChoquetCapacity ν) :
    IsKMonotoneCapacity 0 ν := by
  refine ⟨hν, fun A _ hA _ _ ↦ ?_⟩
  have hemp : ((Finset.univ : Finset (Fin 0)).powerset.filter (·.Nonempty)) = ∅ := by decide
  rw [hemp, Finset.sum_empty]
  exact hν.apply_nonneg hA

/-- **Order monotonicity for `k`-monotone capacities**: if `j ≤ k`, every `k`-monotone
capacity is `j`-monotone. -/
theorem IsKMonotoneCapacity.of_le {j k : ℕ} (hjk : j ≤ k) {ν : Set Ω → ℝ}
    (hk : IsKMonotoneCapacity k ν) :
    IsKMonotoneCapacity j ν := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact isKMonotoneCapacity_zero hk.1
  · classical
    refine ⟨hk.1, fun A S hA hS hSA ↦ ?_⟩
    let i₀ : Fin j := ⟨0, hj⟩
    let φ : Fin k → Fin j := fun r ↦ if hr : r.val < j then ⟨r.val, hr⟩ else i₀
    let emb : Fin j ↪ Fin k :=
      ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hjk⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hφ_emb : ∀ i : Fin j, φ (emb i) = i := fun i ↦ by
      dsimp only [φ, emb]
      split_ifs with h
      · rfl
      · exact absurd i.isLt h
    have hemb_φ : ∀ {r : Fin k}, r.val < j → emb (φ r) = r := fun {r} hr ↦ by
      ext
      dsimp only [φ, emb]
      split_ifs
      rfl
    let S' : Fin k → Set Ω := fun r ↦ S (φ r)
    have hineq := hk.2 A S' hA (fun r ↦ hS (φ r)) (fun r ↦ hSA (φ r))
    have hinter_eq : ∀ I' : Finset (Fin k), (⋂ r ∈ I', S' r) = ⋂ i ∈ I'.image φ, S i := by
      intro I'
      ext x
      simp [S']
    let Uj : Finset (Finset (Fin j)) :=
      (Finset.univ : Finset (Fin j)).powerset.filter (·.Nonempty)
    let Uk : Finset (Finset (Fin k)) :=
      (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty)
    have hmaps : ∀ I' ∈ Uk, I'.image φ ∈ Uj := fun I' hI' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (Finset.mem_filter.mp hI').2.image φ⟩
    have hfib : (∑ I' ∈ Uk, (-1 : ℝ) ^ (#I' - 1) * ν (⋂ r ∈ I', S' r)) =
        ∑ I ∈ Uj, (∑ I' ∈ Uk with I'.image φ = I, (-1 : ℝ) ^ (#I' - 1)) * ν (⋂ i ∈ I, S i) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I' hI' ↦ ?_
      obtain ⟨_, himg⟩ := Finset.mem_filter.mp hI'
      rw [hinter_eq I', himg]
    have hcoeff : ∀ I ∈ Uj,
        (∑ I' ∈ Uk with I'.image φ = I, (-1 : ℝ) ^ (#I' - 1)) = (-1 : ℝ) ^ (#I - 1) := by
      intro I hI
      have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
      by_cases hi₀ : i₀ ∈ I
      · let A' : Finset (Fin k) := (I.erase i₀).map emb
        let extra : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ j ≤ r.val
        let D : Finset (Fin k) := insert (emb i₀) extra
        have hdisj : Disjoint A' D := by
          rw [Finset.disjoint_left]
          intro r hrA hrD
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hrA
          have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          rcases Finset.mem_insert.mp hrD with heq | hex
          · exact hine (emb.injective heq)
          · exact absurd i.isLt (not_lt_of_ge (Finset.mem_filter.mp hex).2)
        have hbij : (∑ I' ∈ Uk with I'.image φ = I, (-1 : ℝ) ^ (#I' - 1)) =
            ∑ S_D ∈ D.powerset.filter (·.Nonempty),
              (-1 : ℝ) ^ (#I - 1) * (-1 : ℝ) ^ (#S_D - 1) := by
          refine (Finset.sum_nbij (fun S_D ↦ A' ∪ S_D) ?_ ?_ ?_ ?_).symm
          · intro S_D hSD
            obtain ⟨hSDpow, ⟨r₀, hr₀⟩⟩ := Finset.mem_filter.mp hSD
            have hSDsub : S_D ⊆ D := Finset.mem_powerset.mp hSDpow
            have hφr₀ : φ r₀ = i₀ := by
              rcases Finset.mem_insert.mp (hSDsub hr₀) with rfl | hex
              · exact hφ_emb i₀
              · have hge : ¬ (r₀.val < j) := not_lt_of_ge (Finset.mem_filter.mp hex).2
                simp [φ, hge]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
                ⟨r₀, Finset.mem_union_right A' hr₀⟩⟩,
              ?_⟩
            ext i
            simp only [Finset.mem_image, Finset.mem_union]
            constructor
            · rintro ⟨r, hrA | hrS, rfl⟩
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hrA
                rw [hφ_emb]
                exact Finset.erase_subset i₀ I ha
              · rcases Finset.mem_insert.mp (hSDsub hrS) with rfl | hex
                · rwa [hφ_emb]
                · have hge : ¬ (r.val < j) := not_lt_of_ge (Finset.mem_filter.mp hex).2
                  simpa [φ, hge] using hi₀
            · intro hi
              by_cases hii₀ : i = i₀
              · exact ⟨r₀, Or.inr hr₀, hii₀ ▸ hφr₀⟩
              · exact ⟨emb i,
                  Or.inl (Finset.mem_map.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₀, hi⟩, rfl⟩),
                  hφ_emb i⟩
          · intro S₁ hS₁ S₂ hS₂ heq
            dsimp only at heq
            have h1 := Finset.union_sdiff_cancel_left
              (Disjoint.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) hdisj)
            have h2 := Finset.union_sdiff_cancel_left
              (Disjoint.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) hdisj)
            rw [← h1, ← h2, heq]
          · intro I' hI'
            obtain ⟨_, himg⟩ := Finset.mem_filter.mp hI'
            have hAI' : A' ⊆ I' := by
              intro r hrA
              obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hrA
              obtain ⟨hine, hiI⟩ := Finset.mem_erase.mp hi
              have him : i ∈ I'.image φ := himg ▸ hiI
              obtain ⟨r', hr', hφr'⟩ := Finset.mem_image.mp him
              have hr'lt : r'.val < j := by
                by_contra hnot
                have : φ r' = i₀ := by simp [φ, hnot]
                exact hine (hφr' ▸ this)
              have heq : r' = emb i := by rw [← hφr', hemb_φ hr'lt]
              exact heq ▸ hr'
            refine ⟨I' \ A', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun r hr ↦ ?_, ?_⟩,
              Finset.union_sdiff_of_subset hAI'⟩
            · obtain ⟨hrI', hrnA⟩ := Finset.mem_sdiff.mp hr
              have hφI : φ r ∈ I := himg ▸ Finset.mem_image_of_mem φ hrI'
              by_cases hφ : φ r = i₀
              · by_cases hrlt : r.val < j
                · exact Finset.mem_insert.mpr (Or.inl (by rw [← hφ, hemb_φ hrlt]))
                · exact Finset.mem_insert_of_mem
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hrlt⟩)
              · have hrlt : r.val < j := by
                  by_contra hnot
                  exact hφ (by simp [φ, hnot])
                exact absurd (Finset.mem_map.mpr
                  ⟨φ r, Finset.mem_erase.mpr ⟨hφ, hφI⟩, hemb_φ hrlt⟩) hrnA
            · have hi₀img : i₀ ∈ I'.image φ := himg ▸ hi₀
              obtain ⟨r, hrI', hφr⟩ := Finset.mem_image.mp hi₀img
              refine ⟨r, Finset.mem_sdiff.mpr ⟨hrI', fun hrA ↦ ?_⟩⟩
              obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hrA
              exact (Finset.mem_erase.mp hi).1 (hφr ▸ (hφ_emb i).symm)
          · intro S_D hSD
            have hdisjS : Disjoint A' S_D :=
              Disjoint.mono_right (Finset.mem_powerset.mp (Finset.mem_filter.mp hSD).1) hdisj
            have hcard : #(A' ∪ S_D) = (#I - 1) + #S_D := by
              rw [Finset.card_union_of_disjoint hdisjS, Finset.card_map,
                Finset.card_erase_of_mem hi₀]
            have hSDpos : 1 ≤ #S_D := (Finset.mem_filter.mp hSD).2.card_pos
            have hexp : #(A' ∪ S_D) - 1 = (#I - 1) + (#S_D - 1) := by omega
            rw [hexp, pow_add]
        rw [hbij, ← Finset.mul_sum,
          sum_powerset_filter_nonempty_neg_one_pow ⟨emb i₀, Finset.mem_insert_self _ _⟩, mul_one]
      · have hfilter_eq : (Uk.filter fun I' ↦ I'.image φ = I) = {I.map emb} := by
          ext I'
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
            Finset.mem_singleton, Uk]
          constructor
          · rintro ⟨⟨_, _⟩, himg⟩
            ext r
            simp only [Finset.mem_map]
            constructor
            · intro hr
              have hφI : φ r ∈ I := himg ▸ Finset.mem_image_of_mem φ hr
              have hrlt : r.val < j := by
                by_contra hnot
                have : φ r = i₀ := by simp [φ, hnot]
                exact hi₀ (this ▸ hφI)
              exact ⟨φ r, hφI, hemb_φ hrlt⟩
            · rintro ⟨i, hi, rfl⟩
              obtain ⟨r', hr', hφr'⟩ := Finset.mem_image.mp (himg ▸ hi)
              have hr'lt : r'.val < j := by
                by_contra hnot
                have : φ r' = i₀ := by simp [φ, hnot]
                exact hi₀ ((hφr'.symm.trans this) ▸ hi)
              have heq : r' = emb i := by rw [← hφr', hemb_φ hr'lt]
              exact heq ▸ hr'
          · rintro rfl
            refine ⟨Finset.Nonempty.map (f := emb) hIne, ?_⟩
            ext i
            simp only [Finset.mem_image, Finset.mem_map]
            constructor
            · rintro ⟨r, ⟨a, ha, rfl⟩, rfl⟩
              rw [hφ_emb]
              exact ha
            · intro hi
              exact ⟨emb i, ⟨i, hi, rfl⟩, hφ_emb i⟩
        rw [hfilter_eq, Finset.sum_singleton, Finset.card_map]
    have hsum_eq : (∑ I' ∈ Uk, (-1 : ℝ) ^ (#I' - 1) * ν (⋂ r ∈ I', S' r)) =
        ∑ I ∈ Uj, (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i) := by
      rw [hfib]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [hcoeff I hI]
    exact hsum_eq ▸ hineq

/-- On a finite discrete measurable space `Ω`, `2`-monotonicity of `ν` is equivalent to `ν`
being a normalized Choquet capacity whose induced `ProbabilityTheory.FiniteCapacity` is convex. -/
theorem isKMonotoneCapacity_two_iff_isConvexCapacity [Fintype Ω] [DecidableEq Ω]
    [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsKMonotoneCapacity 2 ν ↔
      ∃ hν : IsNormChoquetCapacity ν, ProbabilityTheory.IsConvexCapacity (toFiniteCapacity hν) := by
  classical
  rw [isKMonotoneCapacity_two_iff]
  constructor
  · rintro ⟨hν, hsup⟩
    refine ⟨hν, ProbabilityTheory.isConvexCapacity_iff.mpr fun A B ↦ ?_⟩
    simp only [toFiniteCapacity_apply, Finset.coe_union, Finset.coe_inter]
    linarith [hsup (MeasurableSet.of_discrete (s := (A : Set Ω)))
      (MeasurableSet.of_discrete (s := (B : Set Ω)))]
  · rintro ⟨hν, hconv⟩
    have hsup := ProbabilityTheory.isConvexCapacity_iff.mp hconv
    refine ⟨hν, fun A B _ _ ↦ ?_⟩
    have h := hsup A.toFinset B.toFinset
    simp only [toFiniteCapacity_apply, Finset.coe_union, Finset.coe_inter, Set.coe_toFinset] at h
    linarith

end KOrderCapacities

/-! ### 3. Belief functions, Möbius mass functions, and Shafer's characterization -/

section BeliefFunctions

/-- **Belief function** (totally monotone / `∞`-monotone Choquet capacity): a normalized Choquet
capacity that is `k`-monotone for every `k ≥ 1`. -/
def IsBeliefFunction {Ω : Type*} [MeasurableSpace Ω] (ν : Set Ω → ℝ) : Prop :=
  IsNormChoquetCapacity ν ∧ ∀ k : ℕ, 1 ≤ k → IsKMonotoneCapacity k ν

/-- Definitional unfolding of `IsBeliefFunction`. -/
theorem isBeliefFunction_def {Ω : Type*} [MeasurableSpace Ω] (ν : Set Ω → ℝ) :
    IsBeliefFunction ν = (IsNormChoquetCapacity ν ∧ ∀ k : ℕ, 1 ≤ k → IsKMonotoneCapacity k ν) := by
  rfl

@[simp, grind =] theorem isBeliefFunction_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsBeliefFunction ν ↔ IsNormChoquetCapacity ν ∧ ∀ k : ℕ, 1 ≤ k → IsKMonotoneCapacity k ν := by
  rfl

/-- Every belief function is a normalized Choquet capacity. -/
theorem IsBeliefFunction.isNormChoquetCapacity {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (h : IsBeliefFunction ν) : IsNormChoquetCapacity ν :=
  h.1

/-- Every belief function is `k`-monotone for every `k : ℕ`. -/
theorem IsBeliefFunction.isKMonotoneCapacity {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (h : IsBeliefFunction ν) (k : ℕ) : IsKMonotoneCapacity k ν := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isKMonotoneCapacity_zero h.1
  · exact h.2 k hk

/-- Every belief function is `2`-monotone (convex). -/
theorem IsBeliefFunction.twoMonotone {Ω : Type*} [MeasurableSpace Ω] {ν : Set Ω → ℝ}
    (h : IsBeliefFunction ν) : IsKMonotoneCapacity 2 ν :=
  h.2 2 (by norm_num)

/-- **Möbius mass function** `m : Finset Ω → ℝ` associated with a set function `ν : Set Ω → ℝ`
via the lower Möbius transform on `Finset Ω`. -/
def finsetMass {Ω : Type*} [DecidableEq Ω] (ν : Set Ω → ℝ) : Finset Ω → ℝ :=
  Order.moebiusLowerTransform (fun B : Finset Ω ↦ ν (B : Set Ω))

/-- Definitional unfolding of `finsetMass`. -/
theorem finsetMass_def {Ω : Type*} [DecidableEq Ω] (ν : Set Ω → ℝ) :
    finsetMass ν = Order.moebiusLowerTransform (fun B : Finset Ω ↦ ν (B : Set Ω)) := by
  rfl

@[simp, grind =] theorem finsetMass_apply {Ω : Type*} [DecidableEq Ω] (ν : Set Ω → ℝ)
    (A : Finset Ω) :
    finsetMass ν A = Order.moebiusLowerTransform (fun B : Finset Ω ↦ ν (B : Set Ω)) A := by
  rfl

/-- **Explicit alternating subset formula** for the Möbius mass function:
`m(A) = ∑_{B ⊆ A} (-1)^#(A \ B) ν(B)`. -/
theorem finsetMass_eq_sum_powerset {Ω : Type*} [DecidableEq Ω] (ν : Set Ω → ℝ) (A : Finset Ω) :
    finsetMass ν A = ∑ B ∈ A.powerset, (-1 : ℝ) ^ #(A \ B) * ν (B : Set Ω) := by
  rw [finsetMass_apply, Order.moebiusLowerTransform_apply]
  have hIic : Finset.Iic A = A.powerset := by
    ext B; simp
  rw [hIic]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBA : B ⊆ A := Finset.mem_powerset.mp hB
  rw [zsmul_eq_mul, IncidenceAlgebra.intCast_mu, IncidenceAlgebra.mu_finset_of_subset hBA,
    ← Finset.card_sdiff_of_subset hBA]

/-- If `ν(∅) = 0`, the Möbius mass of `∅` vanishes: `m(∅) = 0`. -/
theorem finsetMass_empty {Ω : Type*} [DecidableEq Ω] {ν : Set Ω → ℝ} (h0 : ν ∅ = 0) :
    finsetMass ν ∅ = 0 := by
  rw [finsetMass_eq_sum_powerset]
  simp [h0]

/-- **Lower zeta inversion**: for every finite event `A : Finset Ω`,
`ν(A) = ∑_{B ⊆ A} m(B)`. -/
theorem apply_coe_eq_sum_finsetMass {Ω : Type*} [DecidableEq Ω] (ν : Set Ω → ℝ) (A : Finset Ω) :
    ν (A : Set Ω) = ∑ B ∈ A.powerset, finsetMass ν B := by
  have h := congr_fun (Order.zetaLowerTransform_moebiusLowerTransform
    (fun B : Finset Ω ↦ ν (B : Set Ω))) A
  rw [Order.zetaLowerTransform_apply] at h
  have hIic : Finset.Iic A = A.powerset := by ext B; simp
  rw [hIic] at h
  exact h.symm

/-- **Uniqueness of the Möbius mass function**: if `ν(A) = ∑_{B ⊆ A} m(B)` holds for all
`A : Finset Ω`, then `m = finsetMass ν`. -/
theorem eq_finsetMass_of_forall_sum_eq {Ω : Type*} [DecidableEq Ω] {ν : Set Ω → ℝ}
    {m : Finset Ω → ℝ} (h : ∀ A : Finset Ω, ν (A : Set Ω) = ∑ B ∈ A.powerset, m B) :
    m = finsetMass ν := by
  have hzeta : (fun A : Finset Ω ↦ ν (A : Set Ω)) = Order.zetaLowerTransform m := by
    ext A
    rw [h A, Order.zetaLowerTransform_apply]
    have hIic : Finset.Iic A = A.powerset := by ext B; simp
    rw [hIic]
  rw [finsetMass_def, hzeta, Order.moebiusLowerTransform_zetaLowerTransform]

/-- On a finite state space `Ω`, every subset `A : Set Ω` satisfies
`ν(A) = ∑_{B ⊆ A} finsetMass ν B`. -/
theorem apply_eq_sum_finsetMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ν : Set Ω → ℝ)
    (A : Set Ω) :
    ν A = ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
      Finset.univ, finsetMass ν B := by
  classical
  let Af : Finset Ω := A.toFinset
  have hA : (Af : Set Ω) = A := Set.coe_toFinset A
  conv_lhs => rw [← hA]
  rw [apply_coe_eq_sum_finsetMass ν Af]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext B
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hA]
  exact Finset.coe_subset

/-- If `ν(Ω) = 1` on a finite state space `Ω`, the Möbius masses sum to `1`:
`∑_{B ⊆ Ω} m(B) = 1`. -/
theorem sum_finsetMass_eq_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {ν : Set Ω → ℝ}
    (h1 : ν Set.univ = 1) :
    ∑ B : Finset Ω, finsetMass ν B = 1 := by
  have h := apply_coe_eq_sum_finsetMass ν (Finset.univ : Finset Ω)
  have hp : (Finset.univ : Finset Ω).powerset = Finset.univ := by ext B; simp
  rw [Finset.coe_univ, h1, hp] at h
  exact h.symm

/-- **Set function generated by a mass assignment** `m : Finset Ω → ℝ` via
`A ↦ ∑_{B ⊆ A} m(B)`, defined via `ProbabilityTheory.beliefFn`. -/
noncomputable def beliefOfMass {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) (A : Set Ω) : ℝ := by
  classical exact ProbabilityTheory.beliefFn m A.toFinset

/-- Definitional unfolding of `beliefOfMass`. -/
theorem beliefOfMass_def {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) :
    beliefOfMass m = fun A : Set Ω ↦
      ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
        Finset.univ, m B := by
  ext A
  classical
  rw [beliefOfMass, ProbabilityTheory.beliefFn_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext B
  simp [Finset.subset_iff, Set.subset_def]

@[simp, grind =] theorem beliefOfMass_apply {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ)
    (A : Set Ω) :
    beliefOfMass m A =
      ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ (B : Set Ω) ⊆ A) (Classical.decPred _)
        Finset.univ, m B :=
  congr_fun (beliefOfMass_def m) A

/-- Evaluating `beliefOfMass m` on `(A : Set Ω)` coincides with `ProbabilityTheory.beliefFn m A`. -/
theorem beliefOfMass_coe_eq_beliefFn {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ)
    (A : Finset Ω) :
    beliefOfMass m (A : Set Ω) = ProbabilityTheory.beliefFn m A := by
  classical
  dsimp only [beliefOfMass]
  rw [Finset.toFinset_coe]

/-- Evaluating `conjugateCap (beliefOfMass m)` on `(A : Set Ω)` coincides with
`ProbabilityTheory.plausibilityFn m A`. -/
theorem conjugateCap_beliefOfMass_coe_eq_plausibilityFn {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m : Finset Ω → ℝ) (A : Finset Ω) :
    conjugateCap (beliefOfMass m) (A : Set Ω) = ProbabilityTheory.plausibilityFn m A := by
  rw [conjugateCap_apply, ← Finset.coe_compl, beliefOfMass_coe_eq_beliefFn,
    ProbabilityTheory.plausibilityFn_apply]

/-- Evaluating `beliefOfMass m` on `(A : Set Ω)` sums `m` over `A.powerset`. -/
theorem beliefOfMass_coe {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) (A : Finset Ω) :
    beliefOfMass m (A : Set Ω) = ∑ B ∈ A.powerset, m B := by
  rw [beliefOfMass_coe_eq_beliefFn, ProbabilityTheory.beliefFn_apply]

/-- Value of `beliefOfMass m` at `∅`. -/
theorem beliefOfMass_empty {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) :
    beliefOfMass m ∅ = m ∅ := by
  simpa using beliefOfMass_coe m (∅ : Finset Ω)

/-- Value of `beliefOfMass m` at `Set.univ`. -/
theorem beliefOfMass_univ {Ω : Type*} [Fintype Ω] (m : Finset Ω → ℝ) :
    beliefOfMass m Set.univ = ∑ B : Finset Ω, m B := by
  rw [← Finset.coe_univ, beliefOfMass_coe, Finset.powerset_univ]

/-- The Möbius mass function of `beliefOfMass m` recovers `m` identically. -/
@[simp] theorem finsetMass_beliefOfMass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (m : Finset Ω → ℝ) :
    finsetMass (beliefOfMass m) = m :=
  (eq_finsetMass_of_forall_sum_eq (beliefOfMass_coe m)).symm

/-- **Shafer's characterization of finite belief functions**: on a finite discrete measurable
space `Ω`, `ν` is a belief function if and only if `ν(∅) = 0`, `ν(Ω) = 1`, and its Möbius mass
function `finsetMass ν` is pointwise nonnegative. -/
theorem isBeliefFunction_iff_finsetMass_nonneg {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsBeliefFunction ν ↔ ν ∅ = 0 ∧ ν Set.univ = 1 ∧ ∀ B : Finset Ω, 0 ≤ finsetMass ν B := by
  let _instFin := Fintype.ofFinite Ω
  constructor
  · rintro ⟨hcap, hmon⟩
    refine ⟨hcap.apply_empty, hcap.apply_univ, fun A ↦ ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · rw [finsetMass_empty hcap.apply_empty]
    · have hk : 1 ≤ #A := hAne.card_pos
      let e : Fin #A ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      let S : Fin #A → Set Ω := fun i ↦ ((A.erase (e i).1) : Set Ω)
      have hS_sub : ∀ i, S i ⊆ (A : Set Ω) := fun i ↦
        Finset.coe_subset.mpr (Finset.erase_subset (e i).1 A)
      have hineq := (hmon #A hk).2 (A : Set Ω) S MeasurableSet.of_discrete
        (fun _ ↦ MeasurableSet.of_discrete) hS_sub
      let U := (Finset.univ : Finset (Fin #A)).powerset.filter (·.Nonempty)
      let φ : Finset (Fin #A) → Finset Ω := fun I ↦ A \ I.image (fun i ↦ (e i).1)
      let ψ : Finset Ω → Finset (Fin #A) := fun B ↦ Finset.univ.filter fun i ↦ (e i).1 ∉ B
      have he_inj : Function.Injective (fun i : Fin #A ↦ (e i).1) := fun i j hij ↦
        e.injective (Subtype.ext hij)
      have hbij : ∑ I ∈ U, (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i) =
          ∑ B ∈ A.powerset.erase A, (-1 : ℝ) ^ (#(A \ B) - 1) * ν (B : Set Ω) := by
        refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
        · intro I hI
          have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
          obtain ⟨i₀, hi₀⟩ := hIne
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.sdiff_subset⟩
          intro hEq
          have hmem : (e i₀).1 ∈ φ I := by rw [hEq]; exact (e i₀).2
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem _ hi₀)
        · intro B hB
          have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
          have hBne : B ≠ A := Finset.ne_of_mem_erase hB
          obtain ⟨x, hxA, hxB⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hBA, hBne⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          refine ⟨e.symm ⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa using hxB
        · intro I _
          ext i
          simp only [ψ, φ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            (e i).2, not_and, Classical.not_not, Finset.mem_image, he_inj.eq_iff, exists_eq_right,
            forall_const]
        · intro B hB
          have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
          ext x
          simp only [φ, ψ, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨hxA, hnot⟩
            by_contra hxB
            exact hnot ⟨e.symm ⟨x, hxA⟩, by simpa using hxB, by simp⟩
          · intro hxB
            exact ⟨hBA hxB, by rintro ⟨i, hi, rfl⟩; exact hi hxB⟩
        · intro I hI
          have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
          have hsdiff : A \ φ I = I.image (fun i ↦ (e i).1) := by
            ext x
            simp only [φ, Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨hxA, hnot⟩
              by_contra hnone
              exact hnot ⟨hxA, hnone⟩
            · rintro ⟨i, hi, rfl⟩
              exact ⟨(e i).2, fun hnot ↦ hnot.2 ⟨i, hi, rfl⟩⟩
          have hcard : #(A \ φ I) = #I := by
            rw [hsdiff, Finset.card_image_of_injective I he_inj]
          have hinter : (⋂ i ∈ I, S i) = ((φ I) : Set Ω) := by
            obtain ⟨i₀, hi₀⟩ := hIne
            ext x
            simp only [S, φ, Set.mem_iInter, Finset.mem_coe, Finset.mem_erase, Finset.mem_sdiff,
              Finset.mem_image]
            constructor
            · intro hall
              refine ⟨(hall i₀ hi₀).2, ?_⟩
              rintro ⟨i, hi, rfl⟩
              exact (hall i hi).1 rfl
            · rintro ⟨hxA, hnot⟩ i hi
              exact ⟨fun hEq ↦ hnot ⟨i, hi, hEq.symm⟩, hxA⟩
          rw [hcard, hinter]
      rw [hbij] at hineq
      rw [finsetMass_eq_sum_powerset]
      have hA_mem : A ∈ A.powerset := Finset.mem_powerset.mpr Subset.rfl
      rw [← Finset.add_sum_erase _ _ hA_mem, Finset.sdiff_self, Finset.card_empty, pow_zero,
        one_mul]
      have hneg : ∑ B ∈ A.powerset.erase A, (-1 : ℝ) ^ #(A \ B) * ν (B : Set Ω) =
          -(∑ B ∈ A.powerset.erase A, (-1 : ℝ) ^ (#(A \ B) - 1) * ν (B : Set Ω)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
        have hBne : B ≠ A := Finset.ne_of_mem_erase hB
        have hsne : (A \ B).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub ↦ hBne (Finset.Subset.antisymm hBA hsub)
        have hcard : #(A \ B) = (#(A \ B) - 1) + 1 := (Nat.sub_add_cancel hsne.card_pos).symm
        conv_lhs => rw [hcard]
        rw [pow_succ]
        ring
      linarith
  · rintro ⟨h0, h1, hnn⟩
    classical
    have hcap : IsNormChoquetCapacity ν := by
      refine ⟨h0, h1, fun A B _ _ hAB ↦ ?_⟩
      rw [apply_eq_sum_finsetMass ν A, apply_eq_sum_finsetMass ν B]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun C _ ↦ ?_
      split_ifs with hCA hCB
      · exact le_rfl
      · exact absurd (hCA.trans hAB) hCB
      · exact hnn C
      · exact le_rfl
    refine ⟨hcap, fun k _ ↦ ⟨hcap, fun A S _ _ hSA ↦ ?_⟩⟩
    let m := finsetMass ν
    let U := (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty)
    let J : Finset Ω → Finset (Fin k) := fun B ↦
      Finset.univ.filter fun i : Fin k ↦ (B : Set Ω) ⊆ S i
    have hexp : ∀ I ∈ U, (-1 : ℝ) ^ (#I - 1) * ν (⋂ i ∈ I, S i) =
        ∑ B : Finset Ω, (if I ⊆ J B then (-1 : ℝ) ^ (#I - 1) * m B else 0) := by
      intro I _
      rw [apply_eq_sum_finsetMass ν (⋂ i ∈ I, S i), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      have hiff : ((B : Set Ω) ⊆ ⋂ i ∈ I, S i) ↔ I ⊆ J B := by
        simp [J, Finset.subset_iff, Set.subset_iInter_iff]
      by_cases h1' : (B : Set Ω) ⊆ ⋂ i ∈ I, S i
      · simp only [h1', ↓reduceIte, hiff.mp h1']; rfl
      · simp only [h1', ↓reduceIte, show ¬(I ⊆ J B) from fun h2' ↦ h1' (hiff.mpr h2')]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    rw [apply_eq_sum_finsetMass ν A, Finset.sum_filter]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    have hinner : (∑ I ∈ U, if I ⊆ J B then (-1 : ℝ) ^ (#I - 1) * m B else 0) =
        (∑ I ∈ (J B).powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#I - 1)) * m B := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp [U, Finset.subset_iff, and_comm]
    rw [hinner]
    rcases (J B).eq_empty_or_nonempty with hJe | hJne
    · rw [hJe]
      simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.not_nonempty_empty,
        ↓reduceIte, Finset.sum_empty, zero_mul]
      split_ifs
      · exact hnn B
      · exact le_rfl
    · rw [sum_powerset_filter_nonempty_neg_one_pow hJne, one_mul]
      obtain ⟨i₀, hi₀⟩ := hJne
      have hBA : (B : Set Ω) ⊆ A :=
        ((Finset.mem_filter.mp hi₀).2).trans (hSA i₀)
      simp only [hBA, ↓reduceIte]
      exact le_rfl

/-- Any `ProbabilityTheory.IsMassFunction m` generates a belief function `beliefOfMass m`. -/
theorem isBeliefFunction_beliefOfMass_of_isMassFunction {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {m : Finset Ω → ℝ} (hm : ProbabilityTheory.IsMassFunction m) :
    IsBeliefFunction (beliefOfMass m) := by
  classical
  have hcap : IsNormChoquetCapacity (beliefOfMass m) := by
    refine ⟨by rw [beliefOfMass_empty, hm.map_empty],
      by rw [beliefOfMass_univ, hm.sum_eq_one], fun A B _ _ hAB ↦ ?_⟩
    dsimp only [beliefOfMass]
    exact ProbabilityTheory.beliefFn_mono hm.nonneg (Set.toFinset_subset_toFinset.mpr hAB)
  refine ⟨hcap, fun k _ ↦ ⟨hcap, fun A S _ _ hSA ↦ ?_⟩⟩
  let U := (Finset.univ : Finset (Fin k)).powerset.filter (·.Nonempty)
  let J : Finset Ω → Finset (Fin k) := fun B ↦
    Finset.univ.filter fun i : Fin k ↦ (B : Set Ω) ⊆ S i
  have hexp : ∀ I ∈ U, (-1 : ℝ) ^ (#I - 1) * beliefOfMass m (⋂ i ∈ I, S i) =
      ∑ B : Finset Ω, (if I ⊆ J B then (-1 : ℝ) ^ (#I - 1) * m B else 0) := by
    intro I _
    rw [beliefOfMass_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hiff : ((B : Set Ω) ⊆ ⋂ i ∈ I, S i) ↔ I ⊆ J B := by
      simp [J, Finset.subset_iff, Set.subset_iInter_iff]
    by_cases h1' : (B : Set Ω) ⊆ ⋂ i ∈ I, S i
    · simp only [h1', ↓reduceIte, hiff.mp h1']
    · simp only [h1', ↓reduceIte, show ¬(I ⊆ J B) from fun h2' ↦ h1' (hiff.mpr h2')]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  rw [beliefOfMass_apply, Finset.sum_filter]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  have hinner : (∑ I ∈ U, if I ⊆ J B then (-1 : ℝ) ^ (#I - 1) * m B else 0) =
      (∑ I ∈ (J B).powerset.filter (·.Nonempty), (-1 : ℝ) ^ (#I - 1)) * m B := by
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I
    simp [U, Finset.subset_iff, and_comm]
  rw [hinner]
  rcases (J B).eq_empty_or_nonempty with hJe | hJne
  · rw [hJe]
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.not_nonempty_empty,
      ↓reduceIte, Finset.sum_empty, zero_mul]
    split_ifs
    · exact hm.nonneg B
    · exact le_rfl
  · rw [sum_powerset_filter_nonempty_neg_one_pow hJne, one_mul]
    obtain ⟨i₀, hi₀⟩ := hJne
    have hBA : (B : Set Ω) ⊆ A :=
      ((Finset.mem_filter.mp hi₀).2).trans (hSA i₀)
    simp only [hBA, ↓reduceIte]
    exact le_rfl

/-- Any nonnegative mass assignment `m` with `m(∅) = 0` and `∑_B m(B) = 1` generates a belief
function `beliefOfMass m` on a finite measurable space. -/
theorem isBeliefFunction_beliefOfMass {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] {m : Finset Ω → ℝ} (h0 : m ∅ = 0)
    (h1 : ∑ B : Finset Ω, m B = 1) (hnn : ∀ B : Finset Ω, 0 ≤ m B) :
    IsBeliefFunction (beliefOfMass m) :=
  isBeliefFunction_beliefOfMass_of_isMassFunction ⟨hnn, h0, h1⟩

/-- On a finite discrete measurable space `Ω`, `IsBeliefFunction ν` is equivalent to `ν` being
a normalized Choquet capacity whose induced `ProbabilityTheory.FiniteCapacity` satisfies
`ProbabilityTheory.IsBeliefFunction`. -/
theorem isBeliefFunction_iff_finiteCapacity_isBeliefFunction {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} :
    IsBeliefFunction ν ↔
      ∃ hν : IsNormChoquetCapacity ν,
        ProbabilityTheory.IsBeliefFunction (toFiniteCapacity hν) := by
  classical
  constructor
  · intro hbel
    refine ⟨hbel.isNormChoquetCapacity, ?_⟩
    obtain ⟨h0, h1, hnn⟩ := isBeliefFunction_iff_finsetMass_nonneg.mp hbel
    let m := finsetMass ν
    have hm0 : m ∅ = 0 := finsetMass_empty h0
    have hm1 : ∑ B : Finset Ω, m B = 1 := sum_finsetMass_eq_one h1
    let S : Finset (Finset Ω) := (Finset.univ : Finset (Finset Ω)).erase ∅
    let q : S → ℝ := fun B ↦ m B.1
    have hq_sum : ∑ B : S, q B = 1 := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Finset Ω)) m (Finset.mem_univ ∅)
      rw [hm0, zero_add, hm1] at hadd
      dsimp only [q]
      rw [Finset.sum_coe_sort S m, hadd]
    have hq : ProbabilityTheory.IsProbDist q := ⟨fun B ↦ hnn B.1, hq_sum⟩
    let cap : ProbabilityTheory.FiniteCapacity Ω :=
      ProbabilityTheory.FiniteCapacity.finsetMix hq
        (fun B : S ↦ ProbabilityTheory.FiniteCapacity.unanimity
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase B.2)))
    have hcap_bel : ProbabilityTheory.IsBeliefFunction cap :=
      ProbabilityTheory.isBeliefFunction_finsetMix hq
        (fun B : S ↦ ProbabilityTheory.isBeliefFunction_unanimity
          (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase B.2)))
    have hcap_eq : toFiniteCapacity hbel.isNormChoquetCapacity = cap := by
      refine DFunLike.ext _ _ fun K ↦ ?_
      rw [toFiniteCapacity_apply, apply_coe_eq_sum_finsetMass ν K]
      simp only [cap, ProbabilityTheory.FiniteCapacity.finsetMix_apply,
        ProbabilityTheory.FiniteCapacity.unanimity_apply, q]
      let g : Finset Ω → ℝ := fun B ↦ m B * if B ⊆ K then 1 else 0
      have hcoe : (∑ B : S, m B.1 * if B.1 ⊆ K then (1 : ℝ) else 0) = ∑ B ∈ S, g B :=
        Finset.sum_coe_sort S g
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Finset Ω)) g (Finset.mem_univ ∅)
      have hg0 : g ∅ = 0 := by simp [g, hm0]
      rw [hg0, zero_add] at hadd
      rw [hcoe, hadd]
      have hpow : K.powerset = Finset.univ.filter (· ⊆ K) := by
        ext B
        simp
      rw [hpow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      dsimp only [g]
      by_cases hBK : B ⊆ K <;> simp only [hBK, ↓reduceIte, mul_one, mul_zero]; rfl
    rwa [hcap_eq]
  · rintro ⟨hν, hbel⟩
    refine ⟨hν, fun k _ ↦ ⟨hν, fun A S _ _ hSA ↦ ?_⟩⟩
    let K : Fin k → Finset Ω := fun i ↦ (S i).toFinset
    have hspec := hbel k K
    have hbi : ((Finset.univ.biUnion K : Finset Ω) : Set Ω) ⊆ A := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨i, _, hxi⟩ := hx
      exact hSA i (Set.mem_toFinset.mp hxi)
    have hle : (toFiniteCapacity hν) (Finset.univ.biUnion K) ≤ ν A := by
      rw [toFiniteCapacity_apply]
      exact hν.mono MeasurableSet.of_discrete MeasurableSet.of_discrete hbi
    refine le_trans ?_ (hspec.trans hle)
    refine le_of_eq (Finset.sum_congr rfl fun J hJ ↦ ?_)
    have hJne : J.Nonempty := (Finset.mem_filter.mp hJ).2
    have hfold : ((J.fold (· ∩ ·) Finset.univ K : Finset Ω) : Set Ω) = ⋂ i ∈ J, S i := by
      have hinf : J.fold (· ∩ ·) Finset.univ K = J.inf' hJne K :=
        (Finset.inf'_eq_inf hJne K).symm
      rw [hinf]
      ext x
      simp [K]
    have hpow : (-1 : ℝ) ^ (#J - 1) = (-1 : ℝ) ^ (#J + 1) := by
      have hJpos : 1 ≤ #J := hJne.card_pos
      have hcard : #J + 1 = (#J - 1) + 2 := by omega
      rw [hcard, pow_add]
      norm_num
    rw [toFiniteCapacity_apply, hfold, hpow]

/-- For any mass function `m` on a finite discrete measurable space `Ω`, membership
`P ∈ compatibleCore (beliefOfMass m)` is equivalent to membership of its singleton mass vector
`x ↦ P({x})` in `ProbabilityTheory.beliefCredalSet m`. -/
theorem mem_compatibleCore_beliefOfMass_iff_mem_beliefCredalSet {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {m : Finset Ω → ℝ}
    (hm : ProbabilityTheory.IsMassFunction m) {P : ProbabilityMeasure Ω} :
    P ∈ compatibleCore (beliefOfMass m) ↔
      (fun x : Ω ↦ (P : Measure Ω).real {x}) ∈ ProbabilityTheory.beliefCredalSet m := by
  have hν : IsNormChoquetCapacity (beliefOfMass m) :=
    (isBeliefFunction_beliefOfMass_of_isMassFunction hm).isNormChoquetCapacity
  rw [mem_compatibleCore_iff_mem_capacityCore hν, ProbabilityTheory.mem_capacityCore_iff,
    ProbabilityTheory.mem_beliefCredalSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun K ↦ ?_
  rw [toFiniteCapacity_apply, beliefOfMass_coe_eq_beliefFn]

/-- Every mass `finsetMass ν B` of a belief function lies in `[0, 1]`. -/
theorem IsBeliefFunction.finsetMass_mem_Icc {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ} (hbel : IsBeliefFunction ν)
    (B : Finset Ω) : finsetMass ν B ∈ Set.Icc 0 1 := by
  let _instFin := Fintype.ofFinite Ω
  have hnn := (isBeliefFunction_iff_finsetMass_nonneg.mp hbel).2.2
  refine ⟨hnn B, ?_⟩
  rw [← sum_finsetMass_eq_one hbel.1.apply_univ]
  exact Finset.single_le_sum (fun C _ ↦ hnn C) (Finset.mem_univ B)

/-- **Plausibility / conjugate formula**: for any set function `ν` with `ν(Ω) = 1` on a finite
state space, `conjugateCap ν A` equals the sum of `finsetMass ν B` over focal sets `B` meeting
`A`. -/
theorem conjugateCap_eq_sum_finsetMass_inter_nonempty {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {ν : Set Ω → ℝ} (h1 : ν Set.univ = 1) (A : Set Ω) :
    conjugateCap ν A =
      ∑ B ∈ @Finset.filter (Finset Ω) (fun B ↦ ((B : Set Ω) ∩ A).Nonempty)
        (Classical.decPred _) Finset.univ, finsetMass ν B := by
  classical
  rw [conjugateCap_apply, ← sum_finsetMass_eq_one h1, apply_eq_sum_finsetMass ν Aᶜ]
  rw [Finset.sum_filter, Finset.sum_filter]
  have hterm : ∀ B : Finset Ω, finsetMass ν B -
      (if (B : Set Ω) ⊆ Aᶜ then finsetMass ν B else 0) =
      if ((B : Set Ω) ∩ A).Nonempty then finsetMass ν B else 0 := by
    intro B
    have hiff : ((B : Set Ω) ⊆ Aᶜ) ↔ ¬ ((B : Set Ω) ∩ A).Nonempty := by
      rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_iff_inter_eq_empty,
        Set.not_nonempty_iff_eq_empty]
    by_cases hBA : (B : Set Ω) ⊆ Aᶜ
    · simp only [hBA, ↓reduceIte, hiff.mp hBA, sub_self]
    · have hne : ((B : Set Ω) ∩ A).Nonempty := by
        by_contra hnone
        exact hBA (hiff.mpr hnone)
      simp only [hBA, ↓reduceIte, hne, sub_zero]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun B _ ↦ hterm B

/-- **Finite compatible-core nonemptiness and lower envelope recovery**: for any belief function
`ν` on a finite discrete measurable space `Ω`, `compatibleCore ν` is nonempty and
`credalLowerProb (compatibleCore ν) A = ν A` for every `A : Set Ω`. -/
theorem credalLowerProb_compatibleCore_of_isBeliefFunction {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) :
    (compatibleCore ν).Nonempty ∧
      ∀ A : Set Ω, credalLowerProb (compatibleCore ν) A = ν A := by
  classical
  let _instFin := Fintype.ofFinite Ω
  obtain ⟨ω₀⟩ := hbel.1.nonempty
  obtain ⟨h0, h1, hnn⟩ := isBeliefFunction_iff_finsetMass_nonneg.mp hbel
  let m := finsetMass ν
  have hm0 : m ∅ = 0 := finsetMass_empty h0
  have hm1 : ∑ B : Finset Ω, m B = 1 := sum_finsetMass_eq_one h1
  let diracP : Ω → ProbabilityMeasure Ω := fun x ↦
    ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
  have hdirac_real : ∀ (x : Ω) (C : Set Ω),
      (diracP x : Measure Ω).real C = if x ∈ C then 1 else 0 := by
    intro x C
    rw [measureReal_def]
    change ((Measure.dirac x) C).toReal = if x ∈ C then 1 else 0
    rw [Measure.dirac_apply' x MeasurableSet.of_discrete]
    by_cases hx : x ∈ C <;> simp [hx]
  have hexists_att : ∀ A : Set Ω, ∃ P ∈ compatibleCore ν, (P : Measure Ω).real A = ν A := by
    intro A
    let sel : Finset Ω → Ω := fun B ↦
      if hdiff : (B.filter (· ∉ A)).Nonempty then hdiff.choose
      else if hB : B.Nonempty then hB.choose
      else ω₀
    have hsel_mem : ∀ {B : Finset Ω}, B.Nonempty → sel B ∈ B := by
      intro B hB
      dsimp only [sel]
      split_ifs with hdiff
      · exact (Finset.mem_filter.mp hdiff.choose_spec).1
      · exact hB.choose_spec
    have hsel_avoid : ∀ {B : Finset Ω}, B.Nonempty → ¬ ((B : Set Ω) ⊆ A) → sel B ∉ A := by
      intro B _ hnot
      have hdiff : (B.filter (· ∉ A)).Nonempty := by
        obtain ⟨x, hxB, hxA⟩ := Set.not_subset.mp hnot
        exact ⟨x, Finset.mem_filter.mpr ⟨hxB, hxA⟩⟩
      dsimp only [sel]
      split_ifs
      exact (Finset.mem_filter.mp hdiff.choose_spec).2
    let P := convexCombProbMeasure Finset.univ m (fun B _ ↦ hnn B) hm1 (fun B ↦ diracP (sel B))
    refine ⟨P, ?_, ?_⟩
    · rw [mem_compatibleCore_iff]
      intro C _
      rw [convexCombProbMeasure_real_apply, apply_eq_sum_finsetMass ν C, Finset.sum_filter]
      refine Finset.sum_le_sum fun B _ ↦ ?_
      rw [hdirac_real]
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · change (if (↑(∅ : Finset Ω) : Set Ω) ⊆ C then m ∅ else 0) ≤
            m ∅ * if sel ∅ ∈ C then 1 else 0
        rw [hm0]; norm_num
      · change (if (B : Set Ω) ⊆ C then m B else 0) ≤ m B * if sel B ∈ C then 1 else 0
        have hmB : 0 ≤ m B := hnn B
        split_ifs with hBC hxC
        · linarith
        · exact absurd (hBC (hsel_mem hBne)) hxC
        · linarith
        · linarith
    · rw [convexCombProbMeasure_real_apply, apply_eq_sum_finsetMass ν A, Finset.sum_filter]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [hdirac_real]
      rcases B.eq_empty_or_nonempty with rfl | hBne
      · change m ∅ * (if sel ∅ ∈ A then 1 else 0) =
            if (↑(∅ : Finset Ω) : Set Ω) ⊆ A then m ∅ else 0
        rw [hm0]; split_ifs <;> norm_num
      · change m B * (if sel B ∈ A then 1 else 0) = if (B : Set Ω) ⊆ A then m B else 0
        by_cases hBA : (B : Set Ω) ⊆ A
        · have hxA : sel B ∈ A := hBA (hsel_mem hBne)
          simp only [hxA, hBA, ↓reduceIte, mul_one]
        · have hxA : sel B ∉ A := hsel_avoid hBne hBA
          simp only [hxA, hBA, ↓reduceIte, mul_zero]
  obtain ⟨P₀, hP₀, _⟩ := hexists_att Set.univ
  have hne : (compatibleCore ν).Nonempty := ⟨P₀, hP₀⟩
  refine ⟨hne, fun A ↦ le_antisymm ?_
    (le_credalLowerProb_compatibleCore hne MeasurableSet.of_discrete)⟩
  obtain ⟨PA, hPA, hPA_eq⟩ := hexists_att A
  exact (credalLowerProb_le_of_mem hPA A).trans_eq hPA_eq

/-- **Finite compatible-core upper envelope recovery**: for any belief function `ν` on a finite
discrete measurable space `Ω`, `credalUpperProb (compatibleCore ν) A = conjugateCap ν A`. -/
theorem credalUpperProb_compatibleCore_of_isBeliefFunction {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {ν : Set Ω → ℝ}
    (hbel : IsBeliefFunction ν) (A : Set Ω) :
    credalUpperProb (compatibleCore ν) A = conjugateCap ν A := by
  obtain ⟨hne, hlow⟩ := credalLowerProb_compatibleCore_of_isBeliefFunction hbel
  rw [credalUpperProb_eq_conjugateCap_credalLowerProb hne MeasurableSet.of_discrete,
    conjugateCap_apply, hlow Aᶜ, conjugateCap_apply]

end BeliefFunctions

end Papers.arxiv_2301_05655
