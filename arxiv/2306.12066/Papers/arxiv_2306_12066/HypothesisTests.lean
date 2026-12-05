module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Fout, Bailey K. Fosdick, "Fr\'echet
   Covariance and MANOVA Tests for Random Objects in Multiple Metric Spaces", arXiv:2306.12066,
   https://arxiv.org/abs/2306.12066. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12066.ManovaStatistics
public import PaperLib.Statistics.Resampling.PermutationTest
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
public import TauCeti.Probability.Quantile

/-!
# Global Multi-Space Fréchet MANOVA Hypothesis Tests and Type I Error Control

This module formalizes the seven global multi-group, multi-space Fréchet MANOVA hypothesis tests,
their Bonferroni multiple-testing corrections, and finite-sample Type I error guarantees under
group-label exchangeability from Section 5.4 and Section 6.3 of Fout and Fosdick
(`arXiv:2306.12066v1`), proved under standard Lean axioms.

## Main declarations

* `pooledObservations`, `unpoolObservations`, `PooledPerm`, `AllMomentsNullLaw`,
  `isGroupInvariantLaw_pooledPi`: bijection between grouped multi-space samples and pooled arrays
  indexed by `Σ j : Fin J, Fin (n j)`, the i.i.d. multi-group null law, and its invariance under
  pooled group-label permutations `DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j)))`.
* `measureReal_iUnion_le_bonferroni`, `card_upperTriangularPairs`,
  `cast_card_upperTriangularPairs`, `bonferroniLevel_upperTriangularPairs`: familywise error rate
  bound under Bonferroni adjustment and exact count $S(S+1)/2$ of upper-triangular space pairs.
* `rejectsRiemEuc`, `rejectsRiemAIRM`, `rejectsRiemLERM`, `rejectsFrechetAnovaAsymp`,
  `rejectsFrechetAnovaPerm`, `rejectsPillaiFrechetPerm`, `pillaiFTransform`,
  `rejectsPillaiDistFTest` (plus Monte Carlo $+1$ counterparts `*MC`): the seven global multi-space
  MANOVA tests.
* `typeIError_rejectsRiemEuc_le`, `typeIError_rejectsRiemAIRM_le`, `typeIError_rejectsRiemLERM_le`,
  `typeIError_rejectsFrechetAnovaPerm_le`, `typeIError_rejectsPillaiFrechetPerm_le`,
  `typeIError_rejectsFrechetAnovaAsymp_le`, `typeIError_rejectsPillaiDistFTest_le` (plus `*MC_le`
  and `*_pi_le` counterparts): finite-sample Type I error bounds $\le \alpha$ for all five
  permutation tests and reference-law calibration for $\bm{T_{\mathrm{FA}}}$ and
  $\bm{\Lambda_{\mathrm{pillai}, d}}$.

## Source correspondence and errata

* Section 5.4 (`main.tex` lines 501–536) and Section 6 (`main.tex` lines 540, 773–798).
* As noted by the authors (`main.tex` lines 493–495, 522–524, 534, 788–790), asymptotic
  $\chi^2_{J-1}$ convergence of off-diagonal covariance ANOVA statistics $T_{ss'}$ is conjectural;
  `typeIError_rejectsFrechetAnovaAsymp_le` states exact conditional familywise calibration when
  each marginal/pairwise statistic follows `chiSquaredMeasure (J - 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_12066

open MeasureTheory ProbabilityTheory Finset Matrix Set
open scoped ENNReal NNReal BigOperators ProbabilityTheory Matrix.Norms.Frobenius

/-! ### 1. Pooled Multi-Group Observations and Group-Label Exchangeability -/

section PooledExchangeability

/-- Group of pooled group-observation label permutations `DomMulAct (Equiv.Perm (Σ j, Fin (n j)))`
acting by domain reindexing on `(Σ j : Fin J, Fin (n j)) → α`. -/
def PooledPerm (J : ℕ) (n : Fin J → ℕ) : Type :=
  DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j)))

/-- Group structure on `PooledPerm J n`, inherited from `DomMulAct`. -/
instance instGroupPooledPerm (J : ℕ) (n : Fin J → ℕ) : Group (PooledPerm J n) :=
  inferInstanceAs (Group (DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j)))))

/-- Finiteness of `PooledPerm J n`, inherited from `DomMulAct`. -/
instance instFintypePooledPerm (J : ℕ) (n : Fin J → ℕ) : Fintype (PooledPerm J n) :=
  inferInstanceAs (Fintype (DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j)))))

/-- Nonemptiness of `PooledPerm J n`. -/
instance instNonemptyPooledPerm (J : ℕ) (n : Fin J → ℕ) : Nonempty (PooledPerm J n) :=
  ⟨1⟩

/-- Discrete measurable space on `PooledPerm J n`. -/
instance instMeasurableSpacePooledPerm (J : ℕ) (n : Fin J → ℕ) :
    MeasurableSpace (PooledPerm J n) :=
  ⊤

/-- Singleton sets in `PooledPerm J n` are measurable. -/
instance instMeasurableSingletonClassPooledPerm (J : ℕ) (n : Fin J → ℕ) :
    MeasurableSingletonClass (PooledPerm J n) :=
  ⟨fun _ ↦ trivial⟩

/-- Domain-reindexing action of `PooledPerm J n` on pooled observation arrays. -/
instance instMulActionPooledPerm (J : ℕ) (n : Fin J → ℕ) {α : Type*} :
    MulAction (PooledPerm J n) ((Σ j : Fin J, Fin (n j)) → α) :=
  inferInstanceAs
    (MulAction (DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j))))
      ((Σ j : Fin J, Fin (n j)) → α))

/-- Measurability of constant scalar multiplication by `PooledPerm J n` on pooled observation
arrays. -/
instance instMeasurableConstSMulPooledPerm (J : ℕ) (n : Fin J → ℕ) {α : Type*}
    [MeasurableSpace α] :
    MeasurableConstSMul (PooledPerm J n) ((Σ j : Fin J, Fin (n j)) → α) :=
  inferInstanceAs
    (MeasurableConstSMul (DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j))))
      ((Σ j : Fin J, Fin (n j)) → α))

/-- Multiplicative equivalence identifying `PooledPerm J n` with
`DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j)))`. -/
def pooledPermEquiv (J : ℕ) (n : Fin J → ℕ) :
    PooledPerm J n ≃* DomMulAct (Equiv.Perm (Σ j : Fin J, Fin (n j))) :=
  MulEquiv.refl _

/-- Underlying label permutation `Equiv.Perm (Σ j : Fin J, Fin (n j))` of a `PooledPerm J n`
element. -/
def PooledPerm.toPerm {J : ℕ} {n : Fin J → ℕ} (g : PooledPerm J n) :
    Equiv.Perm (Σ j : Fin J, Fin (n j)) :=
  DomMulAct.mk.symm g

/-- Constructor embedding a label permutation `σ` into `PooledPerm J n`. -/
def PooledPerm.ofPerm {J : ℕ} {n : Fin J → ℕ} (σ : Equiv.Perm (Σ j : Fin J, Fin (n j))) :
    PooledPerm J n :=
  DomMulAct.mk σ

@[simp]
theorem PooledPerm.toPerm_ofPerm {J : ℕ} {n : Fin J → ℕ}
    (σ : Equiv.Perm (Σ j : Fin J, Fin (n j))) :
    (PooledPerm.ofPerm σ).toPerm = σ := by rfl

@[simp]
theorem PooledPerm.ofPerm_toPerm {J : ℕ} {n : Fin J → ℕ} (g : PooledPerm J n) :
    PooledPerm.ofPerm g.toPerm = g := by rfl

@[simp, grind =]
theorem PooledPerm.smul_apply {J : ℕ} {n : Fin J → ℕ} {α : Type*} (g : PooledPerm J n)
    (x : (Σ j : Fin J, Fin (n j)) → α) (p : Σ j : Fin J, Fin (n j)) :
    (g • x) p = x (g.toPerm p) := by rfl

variable {S : Type*} {Ω : S → Type*} {J : ℕ} {n : Fin J → ℕ}

/-- Pooled representation of a multi-group, multi-space sample
`X : ∀ (j : Fin J) (s : S), Fin (n j) → Ω s` as an observation family indexed by
`p : Σ j : Fin J, Fin (n j)` taking values in `∀ s : S, Ω s`. -/
def pooledObservations (X : ∀ (j : Fin J) (s : S), Fin (n j) → Ω s)
    (p : Σ j : Fin J, Fin (n j)) (s : S) : Ω s :=
  X p.1 s p.2

/-- Definitional unfolding of `pooledObservations`. -/
theorem pooledObservations_def (X : ∀ (j : Fin J) (s : S), Fin (n j) → Ω s) :
    pooledObservations X = fun p s ↦ X p.1 s p.2 := by rfl

/-- Evaluation of `pooledObservations` at a group-observation index `p` and space `s`. -/
@[simp, grind =]
theorem pooledObservations_apply (X : ∀ (j : Fin J) (s : S), Fin (n j) → Ω s)
    (p : Σ j : Fin J, Fin (n j)) (s : S) :
    pooledObservations X p s = X p.1 s p.2 := by rfl

/-- Inverse of `pooledObservations`, reconstructing the grouped multi-space sample from a pooled
observation array `x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s`. -/
def unpoolObservations (x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)
    (j : Fin J) (s : S) (i : Fin (n j)) : Ω s :=
  x ⟨j, i⟩ s

/-- Definitional unfolding of `unpoolObservations`. -/
theorem unpoolObservations_def (x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) :
    unpoolObservations x = fun j s i ↦ x ⟨j, i⟩ s := by rfl

/-- Evaluation of `unpoolObservations` at group `j`, space `s`, and within-group index `i`. -/
@[simp, grind =]
theorem unpoolObservations_apply (x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)
    (j : Fin J) (s : S) (i : Fin (n j)) :
    unpoolObservations x j s i = x ⟨j, i⟩ s := by rfl

/-- Unpooling after pooling recovers the original grouped multi-space sample. -/
@[simp]
theorem unpoolObservations_pooledObservations (X : ∀ (j : Fin J) (s : S), Fin (n j) → Ω s) :
    unpoolObservations (pooledObservations X) = X := by rfl

/-- Pooling after unpooling recovers the original pooled observation array. -/
@[simp]
theorem pooledObservations_unpoolObservations (x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) :
    pooledObservations (unpoolObservations x) = x := by
  ext ⟨j, i⟩ s; rfl

/-- Strong multi-group exchangeability null hypothesis under which all pooled observations across
all `J` groups are independent and identically distributed with a common joint probability law
`μ₀` on `∀ s : S, Ω s`. -/
def AllMomentsNullLaw [∀ s, MeasurableSpace (Ω s)]
    (P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)) : Prop :=
  ∃ μ₀ : Measure (∀ s : S, Ω s), IsProbabilityMeasure μ₀ ∧
    P = Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀

/-- Definitional unfolding of `AllMomentsNullLaw`. -/
theorem allMomentsNullLaw_def [∀ s, MeasurableSpace (Ω s)]
    (P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)) :
    AllMomentsNullLaw P = (∃ μ₀ : Measure (∀ s : S, Ω s), IsProbabilityMeasure μ₀ ∧
      P = Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀) := by rfl

/-- Equivalence characterization of `AllMomentsNullLaw`. -/
@[simp, grind =]
theorem allMomentsNullLaw_iff [∀ s, MeasurableSpace (Ω s)]
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} :
    AllMomentsNullLaw P ↔ ∃ μ₀ : Measure (∀ s : S, Ω s), IsProbabilityMeasure μ₀ ∧
      P = Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀ := by rfl

/-- Every homogeneous product probability law satisfies `AllMomentsNullLaw`. -/
theorem allMomentsNullLaw_pi [∀ s, MeasurableSpace (Ω s)]
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀] :
    AllMomentsNullLaw (J := J) (n := n) (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀) :=
  ⟨μ₀, inferInstance, rfl⟩

/-- Any measure satisfying `AllMomentsNullLaw` is a probability measure. -/
theorem AllMomentsNullLaw.isProbabilityMeasure [∀ s, MeasurableSpace (Ω s)]
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} (hP : AllMomentsNullLaw P) :
    IsProbabilityMeasure P := by
  rcases hP with ⟨μ₀, _, rfl⟩; infer_instance

/-- Under an i.i.d. pooled product measure with $\sigma$-finite common law `μ₀`, the joint sample
distribution is invariant under arbitrary permutations of group-observation labels. -/
theorem isGroupInvariantLaw_pooledPi [∀ s, MeasurableSpace (Ω s)]
    (μ₀ : Measure (∀ s : S, Ω s)) [SigmaFinite μ₀] :
    IsGroupInvariantLaw (PooledPerm J n)
      (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀) := by
  rw [isGroupInvariantLaw_iff]
  intro g
  let σ := DomMulAct.mk.symm g
  have hfg : (fun x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s ↦ g • x) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Σ j : Fin J, Fin (n j) ↦ ∀ s : S, Ω s) σ.symm) := by
    ext x p s
    change x (σ p) s = MeasurableEquiv.piCongrLeft (fun _ ↦ ∀ s : S, Ω s) σ.symm x p s
    rw [← σ.symm_apply_apply p]
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfg]
  exact (measurePreserving_piCongrLeft (fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀) σ.symm).map_eq

/-- Every law satisfying `AllMomentsNullLaw` is invariant under pooled group-label permutations. -/
theorem AllMomentsNullLaw.isGroupInvariantLaw [∀ s, MeasurableSpace (Ω s)]
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} (hP : AllMomentsNullLaw P) :
    IsGroupInvariantLaw (PooledPerm J n) P := by
  rcases hP with ⟨μ₀, _, rfl⟩; exact isGroupInvariantLaw_pooledPi μ₀

end PooledExchangeability

/-! ### 2. Bonferroni Familywise Error Control and Upper-Triangular Pair Counting -/

section Bonferroni

/-- General Bonferroni union bound: if a nonempty finite family of events `E : ι → Set 𝒳`
satisfies `P.real (E i) ≤ α / |ι|` for every `i`, then `P.real (⋃ i, E i) ≤ α`. -/
theorem measureReal_iUnion_le_bonferroni {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (hcard : 0 < Fintype.card ι) (P : Measure 𝒳) {α : ℝ} {E : ι → Set 𝒳}
    (hE : ∀ i : ι, P.real (E i) ≤ α / (Fintype.card ι : ℝ)) :
    P.real (⋃ i : ι, E i) ≤ α := by
  calc
    P.real (⋃ i : ι, E i) ≤ ∑ i : ι, P.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _i : ι, (α / (Fintype.card ι : ℝ)) := Finset.sum_le_sum fun i _ ↦ hE i
    _ = (Fintype.card ι : ℝ) * (α / (Fintype.card ι : ℝ)) := by simp
    _ = α := mul_div_cancel₀ α (Nat.cast_ne_zero.mpr hcard.ne')

/-- Predicate form of Bonferroni familywise error rate control for `{x | ∃ i, Q i x}`. -/
theorem measureReal_exists_le_bonferroni {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (hcard : 0 < Fintype.card ι) (P : Measure 𝒳) {α : ℝ} {Q : ι → 𝒳 → Prop}
    (hQ : ∀ i : ι, P.real {x : 𝒳 | Q i x} ≤ α / (Fintype.card ι : ℝ)) :
    P.real {x : 𝒳 | ∃ i : ι, Q i x} ≤ α := by
  rw [Set.ofPred_exists Q]
  exact measureReal_iUnion_le_bonferroni hcard P hQ

private lemma measureReal_union3_le_bonferroni {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    {α : ℝ} {E₁ E₂ E₃ : Set 𝒳}
    (h₁ : P.real E₁ ≤ α / 3) (h₂ : P.real E₂ ≤ α / 3) (h₃ : P.real E₃ ≤ α / 3) :
    P.real (E₁ ∪ (E₂ ∪ E₃)) ≤ α := by
  have hu₁ : P.real (E₁ ∪ (E₂ ∪ E₃)) ≤ P.real E₁ + P.real (E₂ ∪ E₃) :=
    measureReal_union_le E₁ (E₂ ∪ E₃)
  have hu₂ : P.real (E₂ ∪ E₃) ≤ P.real E₂ + P.real E₃ := measureReal_union_le E₂ E₃
  linarith

private lemma two_mul_card_upperTriangular_fintype (S : Type*) [Fintype S] [LinearOrder S] :
    2 * Fintype.card {p : S × S // p.1 ≤ p.2} = Fintype.card S * (Fintype.card S + 1) := by
  set U : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ p.1 ≤ p.2
  set L : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ p.2 ≤ p.1
  have hcardU : Fintype.card {p : S × S // p.1 ≤ p.2} = U.card := Fintype.card_of_subtype U
    fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hUL : U.card = L.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hunion : U ∪ L = Finset.univ := by
    ext p
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : (U ∩ L).card = Fintype.card S := by
    have hdiag : U ∩ L = Finset.univ.image (fun s : S ↦ (s, s)) := by
      ext ⟨s₁, s₂⟩
      simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨s₁, ⟨rfl, le_antisymm h₁ h₂⟩⟩,
        fun ⟨a, ha₁, ha₂⟩ ↦ ⟨ha₁.symm.trans_le ha₂.le, ha₂.symm.trans_le ha₁.le⟩⟩
    rw [hdiag, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ]
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion, hinter, Finset.card_univ, Fintype.card_prod, ← hUL] at hsum
  linarith [hcardU, hsum]

private lemma card_upperTriangular_fintype (S : Type*) [Fintype S] [LinearOrder S] :
    Fintype.card {p : S × S // p.1 ≤ p.2} = Fintype.card S * (Fintype.card S + 1) / 2 := by
  rw [← two_mul_card_upperTriangular_fintype S, Nat.mul_div_right _ zero_lt_two]

private lemma cast_card_upperTriangular_fintype (S : Type*) [Fintype S] [LinearOrder S] :
    (Fintype.card {p : S × S // p.1 ≤ p.2} : ℝ) =
      (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (Fintype.card {p : S × S // p.1 ≤ p.2} : ℝ) =
      (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1) := by
    exact_mod_cast two_mul_card_upperTriangular_fintype S
  linarith

private lemma bonferroniLevel_upperTriangular_fintype (S : Type*) [Fintype S] [LinearOrder S]
    (α : ℝ) :
    α / (Fintype.card {p : S × S // p.1 ≤ p.2} : ℝ) =
      2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) := by
  rw [cast_card_upperTriangular_fintype, div_div_eq_mul_div, mul_comm α 2]

/-- The number of upper-triangular index pairs `{p : Fin S × Fin S // p.1 ≤ p.2}` equals
`S * (S + 1) / 2`. -/
theorem card_upperTriangularPairs (S : ℕ) :
    Fintype.card {p : Fin S × Fin S // p.1 ≤ p.2} = S * (S + 1) / 2 := by
  simpa using card_upperTriangular_fintype (Fin S)

/-- Real-cast cardinality `(Fintype.card {p : Fin S × Fin S // p.1 ≤ p.2} : ℝ) =
S * (S + 1) / 2`. -/
theorem cast_card_upperTriangularPairs (S : ℕ) :
    (Fintype.card {p : Fin S × Fin S // p.1 ≤ p.2} : ℝ) = (S : ℝ) * ((S : ℝ) + 1) / 2 := by
  simpa using cast_card_upperTriangular_fintype (Fin S)

/-- Dividing `α` by `Fintype.card {p : Fin S × Fin S // p.1 ≤ p.2}` yields the Bonferroni level
`2 * α / (S * (S + 1))`. -/
theorem bonferroniLevel_upperTriangularPairs (S : ℕ) (α : ℝ) :
    α / (Fintype.card {p : Fin S × Fin S // p.1 ≤ p.2} : ℝ) =
      2 * α / ((S : ℝ) * ((S : ℝ) + 1)) := by
  simpa using bonferroniLevel_upperTriangular_fintype (Fin S) α

end Bonferroni

/-! ### 3. Fréchet ANOVA Pair Statistics and Pillai–Bartlett F-Transformation -/

section ComponentStatistics

/-- Upper-triangular Fréchet ANOVA component statistic on pooled data `x` at pair
`p : {p : S × S // p.1 ≤ p.2}`, equal to `anovaTStat` on the diagonal (`p.1.1 = p.1.2`) and
`covAnovaTStat` off the diagonal (`p.1.1 < p.1.2`). -/
def pooledFrechetAnovaPairStat {S : Type*} [LinearOrder S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (p : {p : S × S // p.1 ≤ p.2}) (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : ℝ :=
  if p.1.1 = p.1.2 then
    anovaTStat (fun j ↦ unpoolObservations x j p.1.1) (μ_pool x p.1.1) (fun j ↦ μ_grp x j p.1.1)
  else
    covAnovaTStat (fun j ↦ unpoolObservations x j p.1.1) (fun j ↦ unpoolObservations x j p.1.2)
      (μ_pool x p.1.1) (μ_pool x p.1.2) (fun j ↦ μ_grp x j p.1.1) (fun j ↦ μ_grp x j p.1.2)

/-- Definitional unfolding of `pooledFrechetAnovaPairStat`. -/
theorem pooledFrechetAnovaPairStat_def {S : Type*} [LinearOrder S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (p : {p : S × S // p.1 ≤ p.2}) :
    pooledFrechetAnovaPairStat μ_pool μ_grp p = fun x ↦
      if p.1.1 = p.1.2 then
        anovaTStat (fun j ↦ unpoolObservations x j p.1.1) (μ_pool x p.1.1)
          (fun j ↦ μ_grp x j p.1.1)
      else
        covAnovaTStat (fun j ↦ unpoolObservations x j p.1.1) (fun j ↦ unpoolObservations x j p.1.2)
          (μ_pool x p.1.1) (μ_pool x p.1.2)
          (fun j ↦ μ_grp x j p.1.1) (fun j ↦ μ_grp x j p.1.2) := by rfl

/-- Pointwise evaluation of `pooledFrechetAnovaPairStat`. -/
@[simp, grind =]
theorem pooledFrechetAnovaPairStat_apply {S : Type*} [LinearOrder S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (p : {p : S × S // p.1 ≤ p.2}) (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) :
    pooledFrechetAnovaPairStat μ_pool μ_grp p x =
      if p.1.1 = p.1.2 then
        anovaTStat (fun j ↦ unpoolObservations x j p.1.1) (μ_pool x p.1.1)
          (fun j ↦ μ_grp x j p.1.1)
      else
        covAnovaTStat (fun j ↦ unpoolObservations x j p.1.1) (fun j ↦ unpoolObservations x j p.1.2)
          (μ_pool x p.1.1) (μ_pool x p.1.2)
          (fun j ↦ μ_grp x j p.1.1) (fun j ↦ μ_grp x j p.1.2) := by rfl

/-- By diagonal consistency (`covAnovaTStat_self`), `pooledFrechetAnovaPairStat` coincides
uniformly across both diagonal and off-diagonal pairs with `covAnovaTStat`. -/
theorem pooledFrechetAnovaPairStat_eq_covAnovaTStat {S : Type*} [LinearOrder S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (p : {p : S × S // p.1 ≤ p.2}) (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) :
    pooledFrechetAnovaPairStat μ_pool μ_grp p x =
      covAnovaTStat (fun j ↦ unpoolObservations x j p.1.1) (fun j ↦ unpoolObservations x j p.1.2)
        (μ_pool x p.1.1) (μ_pool x p.1.2)
        (fun j ↦ μ_grp x j p.1.1) (fun j ↦ μ_grp x j p.1.2) := by
  rw [pooledFrechetAnovaPairStat_apply]
  rcases p with ⟨⟨s, s'⟩, _⟩
  by_cases h : s = s'
  · subst h; simp [covAnovaTStat_self]
  · simp [h]

/-- Pooled adapted Fréchet Pillai–Bartlett trace statistic $\Lambda_{\mathrm{pillai}}$. -/
def pooledPillaiFrechetStat {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : ℝ :=
  pillaiFrechetTrace (pooledSampleFrechetCovMatrix (unpoolObservations x) (μ_pool x))
    (sampleGroupMeanFrechetCovMatrix (unpoolObservations x) (μ_grp x))

/-- Definitional unfolding of `pooledPillaiFrechetStat`. -/
theorem pooledPillaiFrechetStat_def {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) :
    pooledPillaiFrechetStat μ_pool μ_grp = fun x ↦
      pillaiFrechetTrace (pooledSampleFrechetCovMatrix (unpoolObservations x) (μ_pool x))
        (sampleGroupMeanFrechetCovMatrix (unpoolObservations x) (μ_grp x)) := by rfl

/-- Pointwise evaluation of `pooledPillaiFrechetStat`. -/
@[simp, grind =]
theorem pooledPillaiFrechetStat_apply {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) :
    pooledPillaiFrechetStat μ_pool μ_grp x =
      pillaiFrechetTrace (pooledSampleFrechetCovMatrix (unpoolObservations x) (μ_pool x))
        (sampleGroupMeanFrechetCovMatrix (unpoolObservations x) (μ_grp x)) := by rfl

/-- Numerator degrees of freedom $s_0 b_0 = \min(J - 1, S) \max(J - 1, S)$ for the classical
Pillai–Bartlett $F$-approximation with `S` spaces and `J` groups. -/
def pillaiDF1 (S J : ℕ) : ℝ := ((min (J - 1) S : ℕ) : ℝ) * ((max (J - 1) S : ℕ) : ℝ)

/-- Definitional unfolding of `pillaiDF1`. -/
theorem pillaiDF1_def (S J : ℕ) :
    pillaiDF1 S J = ((min (J - 1) S : ℕ) : ℝ) * ((max (J - 1) S : ℕ) : ℝ) := by rfl

/-- `pillaiDF1 S J` is strictly positive whenever `2 ≤ J` and `1 ≤ S`. -/
theorem pillaiDF1_pos {S J : ℕ} (hS : 1 ≤ S) (hJ : 2 ≤ J) : 0 < pillaiDF1 S J := by
  rw [pillaiDF1_def]
  have hmin : 0 < min (J - 1) S := lt_min (by omega) (by omega)
  have hmax : 0 < max (J - 1) S := lt_of_lt_of_le hmin min_le_max
  positivity

/-- Denominator degrees of freedom $s_0 (N - J - S + s_0)$ for the classical Pillai–Bartlett
$F$-approximation with `S` spaces, `J` groups, and total sample size `N`. -/
def pillaiDF2 (S J N : ℕ) : ℝ :=
  ((min (J - 1) S : ℕ) : ℝ) * ((N : ℝ) - (J : ℝ) - (S : ℝ) + ((min (J - 1) S : ℕ) : ℝ))

/-- Definitional unfolding of `pillaiDF2`. -/
theorem pillaiDF2_def (S J N : ℕ) : pillaiDF2 S J N = ((min (J - 1) S : ℕ) : ℝ) *
    ((N : ℝ) - (J : ℝ) - (S : ℝ) + ((min (J - 1) S : ℕ) : ℝ)) := by rfl

/-- `pillaiDF2 S J N` is strictly positive whenever `2 ≤ J`, `1 ≤ S`, and `J + S ≤ N`. -/
theorem pillaiDF2_pos {S J N : ℕ} (hS : 1 ≤ S) (hJ : 2 ≤ J) (hN : J + S ≤ N) :
    0 < pillaiDF2 S J N := by
  rw [pillaiDF2_def]
  have hminR : (1 : ℝ) ≤ ((min (J - 1) S : ℕ) : ℝ) := by exact_mod_cast le_min (by omega) hS
  have hNR : (J : ℝ) + (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact mul_pos (by linarith) (by linarith)

/-- Standard Pillai–Bartlett $F$-transformation
$F = \frac{(N - J - S + s_0) \Lambda}{b_0 (s_0 - \Lambda)}$ where $s_0 = \min(J - 1, S)$ and
$b_0 = \max(J - 1, S)$. -/
def pillaiFTransform (S J N : ℕ) (Λ : ℝ) : ℝ :=
  (((N : ℝ) - (J : ℝ) - (S : ℝ) + ((min (J - 1) S : ℕ) : ℝ)) * Λ) /
    (((max (J - 1) S : ℕ) : ℝ) * (((min (J - 1) S : ℕ) : ℝ) - Λ))

/-- Definitional unfolding of `pillaiFTransform`. -/
theorem pillaiFTransform_def (S J N : ℕ) (Λ : ℝ) : pillaiFTransform S J N Λ =
    (((N : ℝ) - (J : ℝ) - (S : ℝ) + ((min (J - 1) S : ℕ) : ℝ)) * Λ) /
      (((max (J - 1) S : ℕ) : ℝ) * (((min (J - 1) S : ℕ) : ℝ) - Λ)) := by rfl

/-- Pooled distance-based Pillai–Bartlett $F$-transformed statistic built from `pillaiDistTrace`. -/
def pooledPillaiDistFStat {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : ℝ :=
  pillaiFTransform (Fintype.card S) J (totalSampleSize n)
    (pillaiDistTrace (unpoolObservations x) (μ_grp x))

/-- Definitional unfolding of `pooledPillaiDistFStat`. -/
theorem pooledPillaiDistFStat_def {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) :
    pooledPillaiDistFStat μ_grp = fun x ↦ pillaiFTransform (Fintype.card S) J (totalSampleSize n)
      (pillaiDistTrace (unpoolObservations x) (μ_grp x)) := by rfl

/-- Pointwise evaluation of `pooledPillaiDistFStat`. -/
@[simp, grind =]
theorem pooledPillaiDistFStat_apply {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
    [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) :
    pooledPillaiDistFStat μ_grp x = pillaiFTransform (Fintype.card S) J (totalSampleSize n)
      (pillaiDistTrace (unpoolObservations x) (μ_grp x)) := by rfl

end ComponentStatistics

/-! ### 4. The Seven Global Multi-Space Fréchet MANOVA Hypothesis Tests -/

section GlobalTests

section RiemannianAndPillaiTests

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
  [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}

/-- **(1) Global Euclidean Riemannian permutation test ($\bm{R_{\mathrm{Euc}}}$)**: rejects at
nominal level `α` if the exact group-label permutation $p$-value of any of `riemMeanStatEuc`,
`riemCovStatEuc`, or `riemCorrStatEuc` is at most `α / 3`. -/
def rejectsRiemEuc (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  randomizationPValue (PooledPerm J n)
      (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3

/-- Definitional unfolding of `rejectsRiemEuc`. -/
theorem rejectsRiemEuc_def (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsRiemEuc μ_pool μ_grp α x =
      (randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemEuc`. -/
@[simp, grind =]
theorem rejectsRiemEuc_iff {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsRiemEuc μ_pool μ_grp α x ↔
      randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x ≤ α / 3 := by rfl

/-- Monte Carlo $+1$ permutation counterpart of $\bm{R_{\mathrm{Euc}}}$ using `B` label
permutations `g`. -/
def rejectsRiemEucMC {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) : Prop :=
  monteCarloPValue (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
      α / 3 ∨
    monteCarloPValue (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
    monteCarloPValue (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x g ≤ α / 3

/-- Definitional unfolding of `rejectsRiemEucMC`. -/
theorem rejectsRiemEucMC_def {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) :
    rejectsRiemEucMC μ_pool μ_grp α x g =
      (monteCarloPValue (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemEucMC`. -/
@[simp, grind =]
theorem rejectsRiemEucMC_iff {B : ℕ} {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} {g : Fin B → PooledPerm J n} :
    rejectsRiemEucMC μ_pool μ_grp α x g ↔
      monteCarloPValue (fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3 := by rfl

/-- **(2) Global affine-invariant Riemannian permutation test ($\bm{R_{\mathrm{AIRM}}}$)**:
rejects at nominal level `α` if the exact permutation $p$-value of any of `riemMeanStatAIRM`,
`riemCovStatAIRM`, or `riemCorrStatAIRM` is at most `α / 3`. -/
def rejectsRiemAIRM (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  randomizationPValue (PooledPerm J n)
      (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3

/-- Definitional unfolding of `rejectsRiemAIRM`. -/
theorem rejectsRiemAIRM_def (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsRiemAIRM μ_pool μ_grp α x =
      (randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemAIRM`. -/
@[simp, grind =]
theorem rejectsRiemAIRM_iff {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsRiemAIRM μ_pool μ_grp α x ↔
      randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 := by rfl

/-- Monte Carlo $+1$ permutation counterpart of $\bm{R_{\mathrm{AIRM}}}$. -/
def rejectsRiemAIRMMC {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) : Prop :=
  monteCarloPValue (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
      α / 3 ∨
    monteCarloPValue (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
    monteCarloPValue (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3

/-- Definitional unfolding of `rejectsRiemAIRMMC`. -/
theorem rejectsRiemAIRMMC_def {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) :
    rejectsRiemAIRMMC μ_pool μ_grp α x g =
      (monteCarloPValue (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemAIRMMC`. -/
@[simp, grind =]
theorem rejectsRiemAIRMMC_iff {B : ℕ} {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} {g : Fin B → PooledPerm J n} :
    rejectsRiemAIRMMC μ_pool μ_grp α x g ↔
      monteCarloPValue (fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3 := by rfl

/-- **(3) Global log-Euclidean Riemannian permutation test ($\bm{R_{\mathrm{LERM}}}$)**: rejects
at nominal level `α` if the exact permutation $p$-value of any of `riemMeanStatLERM`,
`riemCovStatLERM`, or `riemCorrStatLERM` is at most `α / 3`. -/
def rejectsRiemLERM (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  randomizationPValue (PooledPerm J n)
      (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
    randomizationPValue (PooledPerm J n)
      (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3

/-- Definitional unfolding of `rejectsRiemLERM`. -/
theorem rejectsRiemLERM_def (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsRiemLERM μ_pool μ_grp α x =
      (randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemLERM`. -/
@[simp, grind =]
theorem rejectsRiemLERM_iff {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsRiemLERM μ_pool μ_grp α x ↔
      randomizationPValue (PooledPerm J n)
          (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 ∨
        randomizationPValue (PooledPerm J n)
          (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x ≤ α / 3 := by rfl

/-- Monte Carlo $+1$ permutation counterpart of $\bm{R_{\mathrm{LERM}}}$. -/
def rejectsRiemLERMMC {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) : Prop :=
  monteCarloPValue (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
      α / 3 ∨
    monteCarloPValue (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
    monteCarloPValue (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3

/-- Definitional unfolding of `rejectsRiemLERMMC`. -/
theorem rejectsRiemLERMMC_def {B : ℕ} (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) :
    rejectsRiemLERMMC μ_pool μ_grp α x g =
      (monteCarloPValue (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3) := by rfl

/-- Equivalence characterization of `rejectsRiemLERMMC`. -/
@[simp, grind =]
theorem rejectsRiemLERMMC_iff {B : ℕ} {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} {g : Fin B → PooledPerm J n} :
    rejectsRiemLERMMC μ_pool μ_grp α x g ↔
      monteCarloPValue (fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y)) x g ≤
          α / 3 ∨
        monteCarloPValue (fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y)) x g ≤ α / 3 ∨
        monteCarloPValue (fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y)) x g ≤
          α / 3 := by rfl

/-- **(6) Adapted Fréchet Pillai–Bartlett permutation test ($\bm{\Lambda_{\mathrm{pillai}}}$)**:
rejects at nominal level `α` when the exact group-label permutation $p$-value of
`pooledPillaiFrechetStat` is at most `α`. -/
def rejectsPillaiFrechetPerm (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  randomizationPValue (PooledPerm J n) (pooledPillaiFrechetStat μ_pool μ_grp) x ≤ α

/-- Definitional unfolding of `rejectsPillaiFrechetPerm`. -/
theorem rejectsPillaiFrechetPerm_def (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsPillaiFrechetPerm μ_pool μ_grp α x =
      (randomizationPValue (PooledPerm J n) (pooledPillaiFrechetStat μ_pool μ_grp) x ≤ α) := by rfl

/-- Equivalence characterization of `rejectsPillaiFrechetPerm`. -/
@[simp, grind =]
theorem rejectsPillaiFrechetPerm_iff {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsPillaiFrechetPerm μ_pool μ_grp α x ↔
      randomizationPValue (PooledPerm J n) (pooledPillaiFrechetStat μ_pool μ_grp) x ≤ α := by rfl

/-- Monte Carlo $+1$ permutation counterpart of $\bm{\Lambda_{\mathrm{pillai}}}$. -/
def rejectsPillaiFrechetPermMC {B : ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) : Prop :=
  monteCarloPValue (pooledPillaiFrechetStat μ_pool μ_grp) x g ≤ α

/-- Definitional unfolding of `rejectsPillaiFrechetPermMC`. -/
theorem rejectsPillaiFrechetPermMC_def {B : ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) :
    rejectsPillaiFrechetPermMC μ_pool μ_grp α x g =
      (monteCarloPValue (pooledPillaiFrechetStat μ_pool μ_grp) x g ≤ α) := by rfl

/-- Equivalence characterization of `rejectsPillaiFrechetPermMC`. -/
@[simp, grind =]
theorem rejectsPillaiFrechetPermMC_iff {B : ℕ}
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} {g : Fin B → PooledPerm J n} :
    rejectsPillaiFrechetPermMC μ_pool μ_grp α x g ↔
      monteCarloPValue (pooledPillaiFrechetStat μ_pool μ_grp) x g ≤ α := by rfl

/-- **(7) Distance-based Pillai–Bartlett $F$-test ($\bm{\Lambda_{\mathrm{pillai}, d}}$)**: rejects
at nominal level `α` when `pooledPillaiDistFStat` exceeds the $1 - \alpha$ upper quantile of
`fisherSnedecorMeasure (pillaiDF1 |S| J) (pillaiDF2 |S| J N)`. -/
def rejectsPillaiDistFTest (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s)
    (α : ℝ) (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  (TauCeti.Probability.fisherSnedecorMeasure (pillaiDF1 (Fintype.card S) J)
      (pillaiDF2 (Fintype.card S) J (totalSampleSize n))).upperQuantile (1 - α) <
    pooledPillaiDistFStat μ_grp x

/-- Definitional unfolding of `rejectsPillaiDistFTest`. -/
theorem rejectsPillaiDistFTest_def
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsPillaiDistFTest μ_grp α x =
      ((TauCeti.Probability.fisherSnedecorMeasure (pillaiDF1 (Fintype.card S) J)
          (pillaiDF2 (Fintype.card S) J (totalSampleSize n))).upperQuantile (1 - α) <
        pooledPillaiDistFStat μ_grp x) := by rfl

/-- Equivalence characterization of `rejectsPillaiDistFTest`. -/
@[simp, grind =]
theorem rejectsPillaiDistFTest_iff
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsPillaiDistFTest μ_grp α x ↔
      (TauCeti.Probability.fisherSnedecorMeasure (pillaiDF1 (Fintype.card S) J)
          (pillaiDF2 (Fintype.card S) J (totalSampleSize n))).upperQuantile (1 - α) <
        pooledPillaiDistFStat μ_grp x := by rfl

end RiemannianAndPillaiTests

section FrechetAnovaGlobalTests

variable {S : Type*} [Fintype S] [LinearOrder S] {Ω : S → Type*}
  [∀ s, PseudoMetricSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}

/-- **(4) Global asymptotic Fréchet ANOVA test ($\bm{T_{\mathrm{FA}}}$)**: rejects at nominal
level `α` if any of the `|S|(|S| + 1) / 2` statistics `pooledFrechetAnovaPairStat` exceeds the
$1 - 2\alpha / (|S|(|S| + 1))$ upper quantile of `chiSquaredMeasure (J - 1)`. -/
def rejectsFrechetAnovaAsymp (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  ∃ p : {p : S × S // p.1 ≤ p.2},
    (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)).upperQuantile
        (1 - 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) <
      pooledFrechetAnovaPairStat μ_pool μ_grp p x

/-- Definitional unfolding of `rejectsFrechetAnovaAsymp`. -/
theorem rejectsFrechetAnovaAsymp_def
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsFrechetAnovaAsymp μ_pool μ_grp α x =
      (∃ p : {p : S × S // p.1 ≤ p.2},
        (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)).upperQuantile
            (1 - 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) <
          pooledFrechetAnovaPairStat μ_pool μ_grp p x) := by rfl

/-- Equivalence characterization of `rejectsFrechetAnovaAsymp`. -/
@[simp, grind =]
theorem rejectsFrechetAnovaAsymp_iff
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsFrechetAnovaAsymp μ_pool μ_grp α x ↔
      ∃ p : {p : S × S // p.1 ≤ p.2},
        (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)).upperQuantile
            (1 - 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) <
          pooledFrechetAnovaPairStat μ_pool μ_grp p x := by rfl

/-- Decomposition of `rejectsFrechetAnovaAsymp` into the `|S|` marginal `anovaTStat` tests and the
`|S|(|S| - 1) / 2` strict-pair `covAnovaTStat` tests. -/
theorem rejectsFrechetAnovaAsymp_iff_diag_or_lt
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsFrechetAnovaAsymp μ_pool μ_grp α x ↔
      (∃ s : S, (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)).upperQuantile
          (1 - 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) <
        anovaTStat (fun j ↦ unpoolObservations x j s) (μ_pool x s) (fun j ↦ μ_grp x j s)) ∨
      (∃ s s' : S, s < s' ∧ (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)).upperQuantile
          (1 - 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) <
        covAnovaTStat (fun j ↦ unpoolObservations x j s) (fun j ↦ unpoolObservations x j s')
          (μ_pool x s) (μ_pool x s') (fun j ↦ μ_grp x j s) (fun j ↦ μ_grp x j s')) := by
  rw [rejectsFrechetAnovaAsymp_iff]
  constructor
  · rintro ⟨⟨⟨s, s'⟩, hle⟩, hgt⟩
    rw [pooledFrechetAnovaPairStat_apply] at hgt; dsimp only at hle hgt
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl ⟨s, by simpa using hgt⟩
    · exact Or.inr ⟨s, s', hlt, by simpa [hlt.ne] using hgt⟩
  · rintro (⟨s, hs⟩ | ⟨s, s', hlt, hss'⟩)
    · exact ⟨⟨(s, s), le_rfl⟩, by simpa [pooledFrechetAnovaPairStat_apply] using hs⟩
    · exact ⟨⟨(s, s'), hlt.le⟩, by simpa [pooledFrechetAnovaPairStat_apply, hlt.ne] using hss'⟩

/-- **(5) Global permutation Fréchet ANOVA test ($\bm{T_{\mathrm{FA, perm}}}$)**: rejects at
nominal level `α` if any of the `|S|(|S| + 1) / 2` statistics has exact group-label permutation
$p$-value at most `2 * α / (|S| * (|S| + 1))`. -/
def rejectsFrechetAnovaPerm (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : Prop :=
  ∃ p : {p : S × S // p.1 ≤ p.2},
    randomizationPValue (PooledPerm J n) (pooledFrechetAnovaPairStat μ_pool μ_grp p) x ≤
      2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))

/-- Definitional unfolding of `rejectsFrechetAnovaPerm`. -/
theorem rejectsFrechetAnovaPerm_def
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) : rejectsFrechetAnovaPerm μ_pool μ_grp α x =
      (∃ p : {p : S × S // p.1 ≤ p.2},
        randomizationPValue (PooledPerm J n) (pooledFrechetAnovaPairStat μ_pool μ_grp p) x ≤
          2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) := by rfl

/-- Equivalence characterization of `rejectsFrechetAnovaPerm`. -/
@[simp, grind =]
theorem rejectsFrechetAnovaPerm_iff
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} : rejectsFrechetAnovaPerm μ_pool μ_grp α x ↔
      ∃ p : {p : S × S // p.1 ≤ p.2},
        randomizationPValue (PooledPerm J n) (pooledFrechetAnovaPairStat μ_pool μ_grp p) x ≤
          2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) := by rfl

/-- Monte Carlo $+1$ permutation counterpart of $\bm{T_{\mathrm{FA, perm}}}$. -/
def rejectsFrechetAnovaPermMC {B : ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) : Prop :=
  ∃ p : {p : S × S // p.1 ≤ p.2},
    monteCarloPValue (pooledFrechetAnovaPairStat μ_pool μ_grp p) x g ≤
      2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))

/-- Definitional unfolding of `rejectsFrechetAnovaPermMC`. -/
theorem rejectsFrechetAnovaPermMC_def {B : ℕ}
    (μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s)
    (μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s) (α : ℝ)
    (x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) (g : Fin B → PooledPerm J n) :
    rejectsFrechetAnovaPermMC μ_pool μ_grp α x g =
      (∃ p : {p : S × S // p.1 ≤ p.2},
        monteCarloPValue (pooledFrechetAnovaPairStat μ_pool μ_grp p) x g ≤
          2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1))) := by rfl

/-- Equivalence characterization of `rejectsFrechetAnovaPermMC`. -/
@[simp, grind =]
theorem rejectsFrechetAnovaPermMC_iff {B : ℕ}
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → ∀ s, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s, Ω s) → Fin J → ∀ s, Ω s} {α : ℝ}
    {x : (Σ j : Fin J, Fin (n j)) → ∀ s, Ω s} {g : Fin B → PooledPerm J n} :
    rejectsFrechetAnovaPermMC μ_pool μ_grp α x g ↔
      ∃ p : {p : S × S // p.1 ≤ p.2},
        monteCarloPValue (pooledFrechetAnovaPairStat μ_pool μ_grp p) x g ≤
          2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) := by rfl

end FrechetAnovaGlobalTests

end GlobalTests

/-! ### 5. Finite-Sample Type I Error Control and Reference-Law Calibration -/

section TypeIErrorGuarantees

private lemma three_stat_perm_bound {G 𝒳 : Type*} [Group G] [Fintype G] [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T₁ T₂ T₃ : 𝒳 → ℝ}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hT₃ : Measurable T₃) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : 𝒳 | randomizationPValue G T₁ x ≤ α / 3 ∨
      randomizationPValue G T₂ x ≤ α / 3 ∨ randomizationPValue G T₃ x ≤ α / 3} ≤ α := by
  have hα3 : 0 ≤ α / 3 := div_nonneg hα (by norm_num)
  have heq : {x : 𝒳 | randomizationPValue G T₁ x ≤ α / 3 ∨
      randomizationPValue G T₂ x ≤ α / 3 ∨ randomizationPValue G T₃ x ≤ α / 3} =
      {x | randomizationPValue G T₁ x ≤ α / 3} ∪
        ({x | randomizationPValue G T₂ x ≤ α / 3} ∪ {x | randomizationPValue G T₃ x ≤ α / 3}) := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
  rw [heq]
  exact measureReal_union3_le_bonferroni P
    (measureReal_randomizationPValue_le G hP hT₁ hα3)
    (measureReal_randomizationPValue_le G hP hT₂ hα3)
    (measureReal_randomizationPValue_le G hP hT₃ hα3)

private lemma three_stat_mc_bound {G 𝒳 : Type*} {B : ℕ} [Group G] [Finite G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳]
    [MulAction G 𝒳] [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T₁ T₂ T₃ : 𝒳 → ℝ}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hT₃ : Measurable T₃) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T₁ p.1 p.2 ≤ α / 3 ∨
        monteCarloPValue T₂ p.1 p.2 ≤ α / 3 ∨ monteCarloPValue T₃ p.1 p.2 ≤ α / 3} ≤ α := by
  have hα3 : 0 ≤ α / 3 := div_nonneg hα (by norm_num)
  have heq : {p : 𝒳 × (Fin B → G) | monteCarloPValue T₁ p.1 p.2 ≤ α / 3 ∨
      monteCarloPValue T₂ p.1 p.2 ≤ α / 3 ∨ monteCarloPValue T₃ p.1 p.2 ≤ α / 3} =
      {p | monteCarloPValue T₁ p.1 p.2 ≤ α / 3} ∪
        ({p | monteCarloPValue T₂ p.1 p.2 ≤ α / 3} ∪
          {p | monteCarloPValue T₃ p.1 p.2 ≤ α / 3}) := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]
  rw [heq]
  exact measureReal_union3_le_bonferroni _
    (measureReal_prod_monteCarloPValue_le hP hT₁ hα3)
    (measureReal_prod_monteCarloPValue_le hP hT₂ hα3)
    (measureReal_prod_monteCarloPValue_le hP hT₃ hα3)

section PermutationTypeIError

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : S → Type*}
  [∀ s, PseudoMetricSpace (Ω s)] [∀ s, MeasurableSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
  {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
  {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}

/-- Finite-sample Type I error control ($\le \alpha$) for $\bm{R_{\mathrm{Euc}}}$ under any
group-label permutation invariant probability law `P`. -/
theorem typeIError_rejectsRiemEuc_le
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) : P.real {x | rejectsRiemEuc μ_pool μ_grp α x} ≤ α :=
  three_stat_perm_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for $\bm{R_{\mathrm{Euc}}}$ under i.i.d. pooled product law. -/
theorem typeIError_rejectsRiemEuc_pi_le (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsRiemEuc μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsRiemEuc_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{Euc}}}$. -/
theorem typeIError_rejectsRiemEucMC_le {B : ℕ}
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemEucMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  three_stat_mc_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{Euc}}}$ under i.i.d. null law. -/
theorem typeIError_rejectsRiemEucMC_pi_le {B : ℕ}
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatEuc (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatEuc (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatEuc (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemEucMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  typeIError_rejectsRiemEucMC_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for $\bm{R_{\mathrm{AIRM}}}$ under any
group-label permutation invariant probability law `P`. -/
theorem typeIError_rejectsRiemAIRM_le
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) : P.real {x | rejectsRiemAIRM μ_pool μ_grp α x} ≤ α :=
  three_stat_perm_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for $\bm{R_{\mathrm{AIRM}}}$ under i.i.d. pooled product law. -/
theorem typeIError_rejectsRiemAIRM_pi_le (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsRiemAIRM μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsRiemAIRM_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{AIRM}}}$. -/
theorem typeIError_rejectsRiemAIRMMC_le {B : ℕ}
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemAIRMMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  three_stat_mc_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{AIRM}}}$ under i.i.d. null law. -/
theorem typeIError_rejectsRiemAIRMMC_pi_le {B : ℕ}
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatAIRM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatAIRM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatAIRM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemAIRMMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  typeIError_rejectsRiemAIRMMC_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for $\bm{R_{\mathrm{LERM}}}$ under any
group-label permutation invariant probability law `P`. -/
theorem typeIError_rejectsRiemLERM_le
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) : P.real {x | rejectsRiemLERM μ_pool μ_grp α x} ≤ α :=
  three_stat_perm_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for $\bm{R_{\mathrm{LERM}}}$ under i.i.d. pooled product law. -/
theorem typeIError_rejectsRiemLERM_pi_le (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsRiemLERM μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsRiemLERM_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{LERM}}}$. -/
theorem typeIError_rejectsRiemLERMMC_le {B : ℕ}
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hMean : Measurable fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemLERMMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  three_stat_mc_bound hP hMean hCov hCorr hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{R_{\mathrm{LERM}}}$ under i.i.d. null law. -/
theorem typeIError_rejectsRiemLERMMC_pi_le {B : ℕ}
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hMean : Measurable fun y ↦ riemMeanStatLERM (unpoolObservations y) (μ_pool y) (μ_grp y))
    (hCov : Measurable fun y ↦ riemCovStatLERM (unpoolObservations y) (μ_grp y))
    (hCorr : Measurable fun y ↦ riemCorrStatLERM (unpoolObservations y) (μ_grp y))
    {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsRiemLERMMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  typeIError_rejectsRiemLERMMC_le (isGroupInvariantLaw_pooledPi μ₀) hMean hCov hCorr hα

/-- Finite-sample Type I error control ($\le \alpha$) for $\bm{\Lambda_{\mathrm{pillai}}}$ under
any group-label permutation invariant probability law `P`. -/
theorem typeIError_rejectsPillaiFrechetPerm_le
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hStat : Measurable (pooledPillaiFrechetStat μ_pool μ_grp)) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x | rejectsPillaiFrechetPerm μ_pool μ_grp α x} ≤ α :=
  measureReal_randomizationPValue_le _ hP hStat hα

/-- Type I error ($\le \alpha$) for $\bm{\Lambda_{\mathrm{pillai}}}$ under i.i.d. null law. -/
theorem typeIError_rejectsPillaiFrechetPerm_pi_le
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hStat : Measurable (pooledPillaiFrechetStat μ_pool μ_grp)) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsPillaiFrechetPerm μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsPillaiFrechetPerm_le (isGroupInvariantLaw_pooledPi μ₀) hStat hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{\Lambda_{\mathrm{pillai}}}$. -/
theorem typeIError_rejectsPillaiFrechetPermMC_le {B : ℕ}
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hStat : Measurable (pooledPillaiFrechetStat μ_pool μ_grp)) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsPillaiFrechetPermMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  measureReal_prod_monteCarloPValue_le hP hStat hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{\Lambda_{\mathrm{pillai}}}$ under i.i.d. -/
theorem typeIError_rejectsPillaiFrechetPermMC_pi_le {B : ℕ}
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hStat : Measurable (pooledPillaiFrechetStat μ_pool μ_grp)) {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsPillaiFrechetPermMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  typeIError_rejectsPillaiFrechetPermMC_le (isGroupInvariantLaw_pooledPi μ₀) hStat hα

end PermutationTypeIError

section FrechetAnovaAndParametricCalibration

variable {S : Type*} [Fintype S] [LinearOrder S] {Ω : S → Type*}
  [∀ s, PseudoMetricSpace (Ω s)] [∀ s, MeasurableSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}
  {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
  {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}

private lemma card_upperTriangular_pos [Nonempty S] :
    0 < Fintype.card {p : S × S // p.1 ≤ p.2} := by
  obtain ⟨s₀⟩ := ‹Nonempty S›; exact Fintype.card_pos_iff.mpr ⟨⟨(s₀, s₀), le_rfl⟩⟩

/-- Finite-sample Type I error control ($\le \alpha$) for $\bm{T_{\mathrm{FA, perm}}}$ under any
group-label permutation invariant probability law `P` when `[Nonempty S]`. -/
theorem typeIError_rejectsFrechetAnovaPerm_le [Nonempty S]
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hStat : ∀ p : {p : S × S // p.1 ≤ p.2},
      Measurable (pooledFrechetAnovaPairStat μ_pool μ_grp p))
    {α : ℝ} (hα : 0 ≤ α) : P.real {x | rejectsFrechetAnovaPerm μ_pool μ_grp α x} ≤ α := by
  refine measureReal_exists_le_bonferroni card_upperTriangular_pos P fun p ↦ ?_
  rw [bonferroniLevel_upperTriangular_fintype]
  exact measureReal_randomizationPValue_le _ hP (hStat p) (by positivity)

/-- Type I error ($\le \alpha$) for $\bm{T_{\mathrm{FA, perm}}}$ under i.i.d. pooled product law. -/
theorem typeIError_rejectsFrechetAnovaPerm_pi_le [Nonempty S]
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hStat : ∀ p : {p : S × S // p.1 ≤ p.2},
      Measurable (pooledFrechetAnovaPairStat μ_pool μ_grp p))
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsFrechetAnovaPerm μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsFrechetAnovaPerm_le (isGroupInvariantLaw_pooledPi μ₀) hStat hα

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{T_{\mathrm{FA, perm}}}$ when `[Nonempty S]`. -/
theorem typeIError_rejectsFrechetAnovaPermMC_le {B : ℕ} [Nonempty S]
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (PooledPerm J n) P)
    (hStat : ∀ p : {p : S × S // p.1 ≤ p.2},
      Measurable (pooledFrechetAnovaPairStat μ_pool μ_grp p))
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsFrechetAnovaPermMC μ_pool μ_grp α q.1 q.2} ≤ α := by
  refine measureReal_exists_le_bonferroni card_upperTriangular_pos _ fun p ↦ ?_
  rw [bonferroniLevel_upperTriangular_fintype]
  exact measureReal_prod_monteCarloPValue_le hP (hStat p) (by positivity)

/-- Type I error ($\le \alpha$) for Monte Carlo $\bm{T_{\mathrm{FA, perm}}}$ under i.i.d. -/
theorem typeIError_rejectsFrechetAnovaPermMC_pi_le {B : ℕ} [Nonempty S]
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    (hStat : ∀ p : {p : S × S // p.1 ≤ p.2},
      Measurable (pooledFrechetAnovaPairStat μ_pool μ_grp p))
    {α : ℝ} (hα : 0 ≤ α) :
    ((Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (PooledPerm J n)))).real
      {q | rejectsFrechetAnovaPermMC μ_pool μ_grp α q.1 q.2} ≤ α :=
  typeIError_rejectsFrechetAnovaPermMC_le (isGroupInvariantLaw_pooledPi μ₀) hStat hα

private lemma hasLaw_upperQuantile_tail_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {T : 𝒳 → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hT : HasLaw T ν P) {level : ℝ} (hlevel : 0 < level) :
    P.real {x : 𝒳 | ν.upperQuantile (1 - level) < T x} ≤ level := by
  have heq : P.real {x : 𝒳 | ν.upperQuantile (1 - level) < T x} =
      ν.real (Set.Ioi (ν.upperQuantile (1 - level))) :=
    hT.measureReal_eq (p := fun y ↦ ν.upperQuantile (1 - level) < y) measurableSet_Ioi
  rw [heq, Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith [Measure.le_cdf_upperQuantile ν (sub_lt_self 1 hlevel)]

private lemma hasLaw_upperQuantile_tail_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {T : 𝒳 → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hT : HasLaw T ν P) {level : ℝ}
    (hlevel0 : 0 < level) (hlevel1 : level < 1) :
    P.real {x : 𝒳 | ν.upperQuantile (1 - level) < T x} = level := by
  have heq : P.real {x : 𝒳 | ν.upperQuantile (1 - level) < T x} =
      ν.real (Set.Ioi (ν.upperQuantile (1 - level))) :=
    hT.measureReal_eq (p := fun y ↦ ν.upperQuantile (1 - level) < y) measurableSet_Ioi
  rw [heq, Measure.measureReal_Ioi_eq_one_sub_cdf,
    Measure.cdf_upperQuantile ν (sub_pos.mpr hlevel1) (sub_lt_self 1 hlevel0)]
  ring

/-- Reference-law calibration for $\bm{T_{\mathrm{FA}}}$: if `2 ≤ J`, `[Nonempty S]`, `0 < α`, and
each of the `|S|(|S| + 1) / 2` Fréchet ANOVA statistics `pooledFrechetAnovaPairStat` has law
`chiSquaredMeasure (J - 1)` under `P`, then the familywise rejection probability of
`rejectsFrechetAnovaAsymp` is at most `α`. -/
theorem typeIError_rejectsFrechetAnovaAsymp_le [Nonempty S] (hJ : 2 ≤ J)
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)}
    (hlaw : ∀ p : {p : S × S // p.1 ≤ p.2},
      HasLaw (pooledFrechetAnovaPairStat μ_pool μ_grp p)
        (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {x | rejectsFrechetAnovaAsymp μ_pool μ_grp α x} ≤ α := by
  have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((J : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have hlevel : 0 < 2 * α / ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) + 1)) := by
    have : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  refine measureReal_exists_le_bonferroni card_upperTriangular_pos P fun p ↦ ?_
  rw [bonferroniLevel_upperTriangular_fintype]
  exact hasLaw_upperQuantile_tail_le (hlaw p) hlevel

end FrechetAnovaAndParametricCalibration

section PillaiDistFCalibration

/-- Exact size `= α` for any test comparing a statistic with law `fisherSnedecorMeasure df₁ df₂`
(`0 < df₁`, `0 < df₂`) against its $1 - \alpha$ upper quantile (`0 < α`, `α < 1`). -/
theorem measureReal_fisherSnedecor_upperQuantile_lt_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} {T : 𝒳 → ℝ} {df₁ df₂ : ℝ} (hdf₁ : 0 < df₁) (hdf₂ : 0 < df₂)
    (hT : HasLaw T (TauCeti.Probability.fisherSnedecorMeasure df₁ df₂) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {x : 𝒳 |
      (TauCeti.Probability.fisherSnedecorMeasure df₁ df₂).upperQuantile (1 - α) < T x} = α := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.fisherSnedecorMeasure df₁ df₂) :=
    TauCeti.Probability.isProbabilityMeasure_fisherSnedecorMeasure hdf₁ hdf₂
  have _ : NullSingletonClass (TauCeti.Probability.fisherSnedecorMeasure df₁ df₂) := by
    rw [TauCeti.Probability.fisherSnedecorMeasure_eq_withDensity]; infer_instance
  exact hasLaw_upperQuantile_tail_eq hT hα0 hα1

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  {Ω : S → Type*} [∀ s, PseudoMetricSpace (Ω s)] [∀ s, MeasurableSpace (Ω s)]
  {J : ℕ} {n : Fin J → ℕ}

/-- Exact size `= α` for $\bm{\Lambda_{\mathrm{pillai}, d}}$ (`rejectsPillaiDistFTest`) when the
$F$-transformed distance Pillai statistic follows its reference Fisher–Snedecor law. -/
theorem typeIError_rejectsPillaiDistFTest_eq (hJ : 2 ≤ J)
    (hN : J + Fintype.card S ≤ totalSampleSize n)
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hlaw : HasLaw (pooledPillaiDistFStat μ_grp)
      (TauCeti.Probability.fisherSnedecorMeasure (pillaiDF1 (Fintype.card S) J)
        (pillaiDF2 (Fintype.card S) J (totalSampleSize n))) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {x | rejectsPillaiDistFTest μ_grp α x} = α :=
  measureReal_fisherSnedecor_upperQuantile_lt_eq
    (pillaiDF1_pos (Nat.succ_le_of_lt Fintype.card_pos) hJ)
    (pillaiDF2_pos (Nat.succ_le_of_lt Fintype.card_pos) hJ hN) hlaw hα0 hα1

/-- Type I error bound `≤ α` for $\bm{\Lambda_{\mathrm{pillai}, d}}$ (`rejectsPillaiDistFTest`)
under its reference Fisher–Snedecor law (`0 < α`). -/
theorem typeIError_rejectsPillaiDistFTest_le (hJ : 2 ≤ J)
    (hN : J + Fintype.card S ≤ totalSampleSize n)
    {P : Measure ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s)}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hlaw : HasLaw (pooledPillaiDistFStat μ_grp)
      (TauCeti.Probability.fisherSnedecorMeasure (pillaiDF1 (Fintype.card S) J)
        (pillaiDF2 (Fintype.card S) J (totalSampleSize n))) P)
    {α : ℝ} (hα0 : 0 < α) :
    P.real {x | rejectsPillaiDistFTest μ_grp α x} ≤ α := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.fisherSnedecorMeasure
      (pillaiDF1 (Fintype.card S) J) (pillaiDF2 (Fintype.card S) J (totalSampleSize n))) :=
    TauCeti.Probability.isProbabilityMeasure_fisherSnedecorMeasure
      (pillaiDF1_pos (Nat.succ_le_of_lt Fintype.card_pos) hJ)
      (pillaiDF2_pos (Nat.succ_le_of_lt Fintype.card_pos) hJ hN)
  exact hasLaw_upperQuantile_tail_le hlaw hα0

end PillaiDistFCalibration

end TypeIErrorGuarantees

/-! ### 6. Measurability of Pooled Statistics on Separable Borel Metric Spaces -/

section MeasurabilityVerification

variable {S : Type*} {Ω : S → Type*} [∀ s, MeasurableSpace (Ω s)] {J : ℕ} {n : Fin J → ℕ}

private lemma measurable_unpool_eval (j : Fin J) (s : S) (i : Fin (n j)) :
    Measurable fun x : (Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s ↦ unpoolObservations x j s i :=
  (measurable_pi_apply s).comp (measurable_pi_apply (⟨j, i⟩ : Σ j : Fin J, Fin (n j)))

private lemma measurable_grp_eval
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_grp : Measurable μ_grp) (j : Fin J) (s : S) :
    Measurable fun x ↦ μ_grp x j s :=
  (measurable_pi_apply s).comp ((measurable_pi_apply j).comp hμ_grp)

variable [∀ s, PseudoMetricSpace (Ω s)] [∀ s, OpensMeasurableSpace (Ω s)]
  [∀ s, SecondCountableTopology (Ω s)]

private lemma measurable_sampleFrechetCov_comp {𝒳 : Type*} [MeasurableSpace 𝒳] {m : ℕ}
    {s s' : S} {X₁ : 𝒳 → Fin m → Ω s} {X₂ : 𝒳 → Fin m → Ω s'} {μ₁ : 𝒳 → Ω s} {μ₂ : 𝒳 → Ω s'}
    (hX₁ : ∀ i, Measurable fun x ↦ X₁ x i) (hX₂ : ∀ i, Measurable fun x ↦ X₂ x i)
    (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂) :
    Measurable fun x ↦ sampleFrechetCov (X₁ x) (X₂ x) (μ₁ x) (μ₂ x) := by
  simp_rw [sampleFrechetCov_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((hX₁ i).dist hμ₁).mul ((hX₂ i).dist hμ₂))

private lemma measurable_pooledSampleFrechetCov_comp
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
    (hμ_pool : Measurable μ_pool) (s s' : S) :
    Measurable fun x ↦ pooledSampleFrechetCov
      (fun j ↦ unpoolObservations x j s) (fun j ↦ unpoolObservations x j s')
      (μ_pool x s) (μ_pool x s') := by
  simp_rw [pooledSampleFrechetCov_def]
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun i _ ↦
    ((measurable_unpool_eval j s i).dist ((measurable_pi_apply s).comp hμ_pool)).mul
      ((measurable_unpool_eval j s' i).dist ((measurable_pi_apply s').comp hμ_pool)))

private lemma measurable_spdDistEuc_comp {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype S]
    {A B : 𝒳 → Matrix S S ℝ}
    (hA : ∀ s s', Measurable fun x ↦ A x s s') (hB : ∀ s s', Measurable fun x ↦ B x s s') :
    Measurable fun x ↦ spdDistEuc (A x) (B x) := by
  have hfn : (fun x ↦ spdDistEuc (A x) (B x)) = fun x ↦
      √(∑ s : S, ∑ s' : S, (A x s' s - B x s' s) * (A x s' s - B x s' s)) := by
    ext x
    rw [← Real.sqrt_sq (spdDistEuc_nonneg (A x) (B x)), spdDistEuc_def,
      frobenius_norm_sq_eq_trace_transpose_mul]; rfl
  rw [hfn]
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun s _ ↦
    Finset.measurable_sum _ fun s' _ ↦ ((hA s' s).sub (hB s' s)).mul ((hA s' s).sub (hB s' s)))

/-- On second-countable Borel metric spaces, `riemMeanStatEuc` on pooled data is measurable
whenever `μ_pool` and `μ_grp` are measurable. -/
theorem measurable_riemMeanStatEuc_pooled [Fintype S]
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_pool : Measurable μ_pool) (hμ_grp : Measurable μ_grp) :
    Measurable fun x ↦ riemMeanStatEuc (unpoolObservations x) (μ_pool x) (μ_grp x) := by
  simp_rw [riemMeanStatEuc_def]
  refine measurable_spdDistEuc_comp (fun s s' ↦ ?_) (fun s s' ↦ ?_)
  · simp_rw [pooledSampleFrechetCovMatrix_apply]
    exact measurable_pooledSampleFrechetCov_comp hμ_pool s s'
  · simp_rw [sampleGroupMeanFrechetCovMatrix_apply]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
      (measurable_sampleFrechetCov_comp (measurable_unpool_eval j s) (measurable_unpool_eval j s')
        (measurable_grp_eval hμ_grp j s) (measurable_grp_eval hμ_grp j s'))

/-- On second-countable Borel metric spaces, `riemCovStatEuc` on pooled data is measurable
whenever `μ_grp` is measurable. -/
theorem measurable_riemCovStatEuc_pooled [Fintype S]
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_grp : Measurable μ_grp) :
    Measurable fun x ↦ riemCovStatEuc (unpoolObservations x) (μ_grp x) := by
  simp_rw [riemCovStatEuc_def]
  have hentry : ∀ (j : Fin J) (s s' : S),
      Measurable fun x ↦ sampleFrechetCovMatrix (unpoolObservations x j) (μ_grp x j) s s' :=
    fun j s s' ↦ by
      simp_rw [sampleFrechetCovMatrix_apply]
      exact measurable_sampleFrechetCov_comp (measurable_unpool_eval j s)
        (measurable_unpool_eval j s') (measurable_grp_eval hμ_grp j s)
        (measurable_grp_eval hμ_grp j s')
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
    measurable_const.mul (measurable_spdDistEuc_comp (hentry j) (hentry j'))

/-- On second-countable Borel metric spaces, `riemCorrStatEuc` on pooled data is measurable
whenever `μ_grp` is measurable. -/
theorem measurable_riemCorrStatEuc_pooled [Fintype S] [DecidableEq S]
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_grp : Measurable μ_grp) :
    Measurable fun x ↦ riemCorrStatEuc (unpoolObservations x) (μ_grp x) := by
  have hcorr : ∀ (j : Fin J) (s s' : S), Measurable fun x ↦
      sampleCenteredCorrMatrix (unpoolObservations x j) (μ_grp x j) s s' := fun j s s' ↦ by
    simp_rw [sampleCenteredCorrMatrix_apply]
    by_cases h : s = s'
    · simp [h]
    · simp only [h, ↓reduceIte, sampleCenteredFrechetCorr_def, sampleCenteredFrechetCov_def,
        sampleMeanDist_def]
      have hd : ∀ (t : S) (i : Fin (n j)), Measurable fun x ↦
          dist (unpoolObservations x j t i) (μ_grp x j t) :=
        fun t i ↦ (measurable_unpool_eval j t i).dist (measurable_grp_eval hμ_grp j t)
      have hm : ∀ t : S, Measurable fun x ↦
          (n j : ℝ)⁻¹ * ∑ i : Fin (n j), dist (unpoolObservations x j t i) (μ_grp x j t) :=
        fun t ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hd t i)
      have hvar : ∀ t : S, Measurable fun x ↦ (n j : ℝ)⁻¹ * ∑ i : Fin (n j),
          (dist (unpoolObservations x j t i) (μ_grp x j t) -
            (n j : ℝ)⁻¹ * ∑ k : Fin (n j), dist (unpoolObservations x j t k) (μ_grp x j t)) ^ 2 :=
        fun t ↦ measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦ ((hd t i).sub (hm t)).pow_const 2)
      exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hd s i).sub (hm s)).mul ((hd s' i).sub (hm s')))).div
        (Real.continuous_sqrt.measurable.comp ((hvar s).mul (hvar s')))
  simp_rw [riemCorrStatEuc_def]
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
    measurable_const.mul (measurable_spdDistEuc_comp (hcorr j) (hcorr j'))

/-- On second-countable Borel metric spaces, every `pooledFrechetAnovaPairStat` is measurable
whenever `μ_pool` and `μ_grp` are measurable. -/
theorem measurable_pooledFrechetAnovaPairStat [LinearOrder S]
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_pool : Measurable μ_pool) (hμ_grp : Measurable μ_grp) (p : {p : S × S // p.1 ≤ p.2}) :
    Measurable (pooledFrechetAnovaPairStat μ_pool μ_grp p) := by
  rw [funext (pooledFrechetAnovaPairStat_eq_covAnovaTStat μ_pool μ_grp p)]
  set s := p.1.1; set s' := p.1.2
  have hcov : ∀ j : Fin J, Measurable fun x ↦
      sampleFrechetCov (unpoolObservations x j s) (unpoolObservations x j s')
        (μ_grp x j s) (μ_grp x j s') := fun j ↦
    measurable_sampleFrechetCov_comp (measurable_unpool_eval j s) (measurable_unpool_eval j s')
      (measurable_grp_eval hμ_grp j s) (measurable_grp_eval hμ_grp j s')
  have hvar : ∀ j : Fin J, Measurable fun x ↦
      sampleVarOfFrechetCov (unpoolObservations x j s) (unpoolObservations x j s')
        (μ_grp x j s) (μ_grp x j s') := fun j ↦ by
    simp_rw [sampleVarOfFrechetCov_def]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (((measurable_unpool_eval j s i).dist (measurable_grp_eval hμ_grp j s)).pow_const 2).mul
        (((measurable_unpool_eval j s' i).dist
          (measurable_grp_eval hμ_grp j s')).pow_const 2))).sub ((hcov j).pow_const 2)
  have hU : Measurable fun x ↦ covAnovaUStat
      (fun j ↦ unpoolObservations x j s) (fun j ↦ unpoolObservations x j s')
      (fun j ↦ μ_grp x j s) (fun j ↦ μ_grp x j s') := by
    simp_rw [covAnovaUStat_def]
    exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun j' _ ↦
      (measurable_const.div ((hvar j).mul (hvar j'))).mul (((hcov j).sub (hcov j')).pow_const 2)
  have hF : Measurable fun x ↦ covAnovaFStat
      (fun j ↦ unpoolObservations x j s) (fun j ↦ unpoolObservations x j s')
      (μ_pool x s) (μ_pool x s') (fun j ↦ μ_grp x j s) (fun j ↦ μ_grp x j s') := by
    simp_rw [covAnovaFStat_def]
    exact (measurable_pooledSampleFrechetCov_comp hμ_pool s s').sub
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hcov j))
  simp_rw [covAnovaTStat_def]
  exact ((measurable_const.mul hU).div
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.div (hvar j))).add
    ((measurable_const.mul (hF.pow_const 2)).div
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hvar j)))

/-- Unconditional i.i.d. Type I error control ($\le \alpha$) for $\bm{R_{\mathrm{Euc}}}$ on
second-countable Borel metric spaces given measurable selectors `μ_pool` and `μ_grp`. -/
theorem typeIError_rejectsRiemEuc_pi_le_of_measurable [Fintype S] [DecidableEq S]
    (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_pool : Measurable μ_pool) (hμ_grp : Measurable μ_grp) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsRiemEuc μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsRiemEuc_pi_le μ₀ (measurable_riemMeanStatEuc_pooled hμ_pool hμ_grp)
    (measurable_riemCovStatEuc_pooled hμ_grp) (measurable_riemCorrStatEuc_pooled hμ_grp) hα

/-- Unconditional i.i.d. Type I error control ($\le \alpha$) for $\bm{T_{\mathrm{FA, perm}}}$ on
second-countable Borel metric spaces given measurable selectors `μ_pool` and `μ_grp`. -/
theorem typeIError_rejectsFrechetAnovaPerm_pi_le_of_measurable [Fintype S] [LinearOrder S]
    [Nonempty S] (μ₀ : Measure (∀ s : S, Ω s)) [IsProbabilityMeasure μ₀]
    {μ_pool : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → ∀ s : S, Ω s}
    {μ_grp : ((Σ j : Fin J, Fin (n j)) → ∀ s : S, Ω s) → Fin J → ∀ s : S, Ω s}
    (hμ_pool : Measurable μ_pool) (hμ_grp : Measurable μ_grp) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Σ j : Fin J, Fin (n j) ↦ μ₀).real
      {x | rejectsFrechetAnovaPerm μ_pool μ_grp α x} ≤ α :=
  typeIError_rejectsFrechetAnovaPerm_pi_le μ₀
    (measurable_pooledFrechetAnovaPairStat hμ_pool hμ_grp) hα

end MeasurabilityVerification

end Papers.arxiv_2306_12066
