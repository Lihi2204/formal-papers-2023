module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicha Khenkhok, "The translation invariant
   product measure problem in non-sigma finite case", arXiv:2309.17247 (v1),
   https://arxiv.org/abs/2309.17247v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_17247.DiagonalProduct

/-!
# Counterexample Product Measure and Failure of Vertical Translation Invariance

This module formalizes Section 3 and the main theorem of Nicha Khenkhok, *"The translation
invariant product measure problem in non-sigma finite case"*, `arXiv:2309.17247v1`
(https://arxiv.org/abs/2309.17247v1).

On $([0, 1] \times \mathbb{R}, \mathcal{A} \otimes \mathcal{B})$ with counting measure on $[0, 1]$
and Lebesgue measure on $\mathbb{R}$, we define the diagonal embedding $f(x) = (x, x)$, construct
the singular diagonal measure $\xi(E) = \nu(f^{-1}(E \cap \Delta))$ following the paper's explicit
$\sigma$-additivity derivation, and form the product measure $\eta = \rho + \xi$. Evaluating
$\eta(\Delta) = 1 \neq 0 = \eta(\Delta + 1)$ establishes the main theorem and refutes
`TranslationInvariantProductMeasureConjecture`. We also formalize the parametric family
$\eta_t = \rho + t \xi$ ($t \in [0, \infty)$) exhibiting infinitely many distinct product measures.

## Main declarations

* `Papers.arxiv_2309_17247.diagEmbedding`: the measurable diagonal embedding
  $x \mapsto (x, x)$ from `[0, 1]` to `[0, 1] × ℝ`.
* `Papers.arxiv_2309_17247.xiSetFun`, `Papers.arxiv_2309_17247.xiSetFun_iUnion`,
  `Papers.arxiv_2309_17247.xiMeasure`: the diagonal measure $\xi(E) = \nu(f^{-1}(E \cap \Delta))$
  and its identification with `Measure.map diagEmbedding volume`.
* `Papers.arxiv_2309_17247.etaMeasure`, `Papers.arxiv_2309_17247.isProductMeasure_etaMeasure`:
  the counterexample product measure $\eta = \rho + \xi$, verified by the three-case rectangle
  argument.
* `Papers.arxiv_2309_17247.exists_not_verticalShift_invariant_productMeasure`: main theorem
  (`main.tex`, Theorem at lines 172–174) asserting the existence of a product measure space failing
  vertical translation invariance.
* `Papers.arxiv_2309_17247.not_translationInvariantProductMeasureConjecture`: refutation of the
  Section 1 conjecture.
* `Papers.arxiv_2309_17247.etaFamilyMeasure`,
  `Papers.arxiv_2309_17247.injective_etaFamilyMeasure`: infinite family of distinct product
  measures on `[0, 1] × ℝ` (abstract remark).

## Source correspondence

* Section 3 (`main.tex`, lines 153–171):
  `Papers.arxiv_2309_17247.diagEmbedding`,
  `Papers.arxiv_2309_17247.measurable_diagEmbedding`,
  `Papers.arxiv_2309_17247.xiSetFun`,
  `Papers.arxiv_2309_17247.xiSetFun_empty`,
  `Papers.arxiv_2309_17247.xiSetFun_iUnion`,
  `Papers.arxiv_2309_17247.xiMeasure`,
  `Papers.arxiv_2309_17247.xiMeasure_apply`,
  `Papers.arxiv_2309_17247.xiMeasure_eq_map`,
  `Papers.arxiv_2309_17247.xiMeasure_le_one`.
* Section 3 Theorem (`main.tex`, lines 172–209):
  `Papers.arxiv_2309_17247.etaMeasure`,
  `Papers.arxiv_2309_17247.isProductMeasure_etaMeasure`,
  `Papers.arxiv_2309_17247.etaMeasure_diagonalSet`,
  `Papers.arxiv_2309_17247.etaMeasure_verticalShift_diagonalSet_one`,
  `Papers.arxiv_2309_17247.exists_not_verticalShift_invariant_productMeasure`,
  `Papers.arxiv_2309_17247.not_translationInvariantProductMeasureConjecture`.
* Abstract (`main.tex`, lines 113–115):
  `Papers.arxiv_2309_17247.etaFamilyMeasure`,
  `Papers.arxiv_2309_17247.isProductMeasure_etaFamilyMeasure`,
  `Papers.arxiv_2309_17247.injective_etaFamilyMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17247

open MeasureTheory Set Function unitInterval
open scoped ENNReal NNReal unitInterval

/-! ### 1. The Singular Diagonal Measure $\xi$ -/

section DiagonalMeasure

/-- The diagonal embedding $f(x) = (x, x)$ from `[0, 1]` into `[0, 1] × ℝ`. -/
@[expose] def diagEmbedding (x : I) : I × ℝ :=
  (x, (x : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2309_17247.diagEmbedding`. -/
lemma diagEmbedding_def : diagEmbedding = fun x : I ↦ (x, (x : ℝ)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2309_17247.diagEmbedding`. -/
@[simp, grind =]
lemma diagEmbedding_apply (x : I) : diagEmbedding x = (x, (x : ℝ)) :=
  rfl

/-- The diagonal embedding `Papers.arxiv_2309_17247.diagEmbedding` is continuous. -/
theorem continuous_diagEmbedding : Continuous diagEmbedding :=
  continuous_id.prodMk continuous_subtype_val

/-- The diagonal embedding `Papers.arxiv_2309_17247.diagEmbedding` is measurable. -/
theorem measurable_diagEmbedding : Measurable diagEmbedding :=
  continuous_diagEmbedding.measurable

/-- Every preimage of a set under `diagEmbedding` equals the preimage of its intersection with
$\Delta$. -/
theorem preimage_diagEmbedding_inter_diagonalSet (E : Set (I × ℝ)) :
    diagEmbedding ⁻¹' (E ∩ diagonalSet) = diagEmbedding ⁻¹' E := by
  ext x
  simp [diagEmbedding]

/-- The set function $\xi(E) = \nu(f^{-1}[E \cap \Delta])$ on subsets of `[0, 1] × ℝ`. -/
@[expose] noncomputable def xiSetFun (E : Set (I × ℝ)) : ℝ≥0∞ :=
  volume (diagEmbedding ⁻¹' (E ∩ diagonalSet))

/-- Definitional unfolding of `Papers.arxiv_2309_17247.xiSetFun`. -/
lemma xiSetFun_def (E : Set (I × ℝ)) :
    xiSetFun E = volume (diagEmbedding ⁻¹' (E ∩ diagonalSet)) :=
  rfl

/-- `xiSetFun` vanishes on the empty set. -/
@[simp]
theorem xiSetFun_empty : xiSetFun ∅ = 0 := by
  simp [xiSetFun]

/-- Countable additivity of `xiSetFun` on pairwise disjoint measurable sets, following the
explicit identity chain in Section 3 of the paper. -/
theorem xiSetFun_iUnion {E : ℕ → Set (I × ℝ)} (hE : ∀ n, MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) :
    xiSetFun (⋃ n, E n) = ∑' n, xiSetFun (E n) := by
  have hmeas : ∀ n, MeasurableSet (diagEmbedding ⁻¹' (E n ∩ diagonalSet)) := fun n ↦
    measurable_diagEmbedding ((hE n).inter measurableSet_diagonalSet)
  have hdisj : Pairwise (Disjoint on fun n ↦ diagEmbedding ⁻¹' (E n ∩ diagonalSet)) := by
    intro m n hmn
    exact ((hd hmn).mono inter_subset_left inter_subset_left).preimage diagEmbedding
  calc
    xiSetFun (⋃ n, E n) = volume (diagEmbedding ⁻¹' ((⋃ n, E n) ∩ diagonalSet)) := rfl
    _ = volume (diagEmbedding ⁻¹' (⋃ n, E n ∩ diagonalSet)) := by rw [iUnion_inter]
    _ = volume (⋃ n, diagEmbedding ⁻¹' (E n ∩ diagonalSet)) := by rw [preimage_iUnion]
    _ = ∑' n, volume (diagEmbedding ⁻¹' (E n ∩ diagonalSet)) := measure_iUnion hdisj hmeas
    _ = ∑' n, xiSetFun (E n) := rfl

/-- The diagonal measure $\xi$ on $([0, 1] \times \mathbb{R}, \mathcal{A} \otimes \mathcal{B})$,
defined by $\xi(E) = \nu(f^{-1}[E \cap \Delta])$ on measurable sets. -/
@[expose] noncomputable def xiMeasure : Measure (I × ℝ) :=
  Measure.ofMeasurable (fun E _ ↦ xiSetFun E) xiSetFun_empty
    (fun _ hE hd ↦ xiSetFun_iUnion hE hd)

/-- Definitional unfolding of `Papers.arxiv_2309_17247.xiMeasure`. -/
lemma xiMeasure_def :
    xiMeasure =
      Measure.ofMeasurable (fun E _ ↦ xiSetFun E) xiSetFun_empty
        (fun _ hE hd ↦ xiSetFun_iUnion hE hd) :=
  rfl

/-- Evaluation of `Papers.arxiv_2309_17247.xiMeasure` on a measurable set $E$. -/
@[simp, grind =]
theorem xiMeasure_apply {E : Set (I × ℝ)} (hE : MeasurableSet E) :
    xiMeasure E = volume (diagEmbedding ⁻¹' (E ∩ diagonalSet)) :=
  Measure.ofMeasurable_apply E hE

/-- `xiMeasure` coincides with the pushforward of the Lebesgue probability measure on `[0, 1]`
under `diagEmbedding`. -/
theorem xiMeasure_eq_map :
    xiMeasure = Measure.map diagEmbedding (volume : Measure I) := by
  ext E hE
  rw [xiMeasure_apply hE, Measure.map_apply measurable_diagEmbedding hE,
    preimage_diagEmbedding_inter_diagonalSet]

/-- `xiMeasure` is bounded by $1$ on every set. -/
theorem xiMeasure_le_one (E : Set (I × ℝ)) : xiMeasure E ≤ 1 := by
  rw [xiMeasure_eq_map]
  calc
    Measure.map diagEmbedding (volume : Measure I) E
      ≤ Measure.map diagEmbedding (volume : Measure I) univ := measure_mono (subset_univ E)
    _ = (volume : Measure I) univ := by rw [Measure.map_apply measurable_diagEmbedding .univ]; simp
    _ = 1 := measure_univ

/-- On any measurable rectangle $A \times B$ whose first factor has finite counting measure,
$\xi(A \times B) = 0$. -/
theorem xiMeasure_prod_of_finite {A : Set I} {B : Set ℝ} (hA : MeasurableSet A)
    (hμA : counterexampleBaseMeasure A < ∞) :
    xiMeasure (A ×ˢ B) = 0 := by
  have hAfin : A.Finite := (Measure.count_apply_lt_top (α := I)).mp hμA
  have hsub1 : A ×ˢ B ⊆ A ×ˢ univ := prod_mono Subset.rfl (subset_univ B)
  have hpre : diagEmbedding ⁻¹' ((A ×ˢ (univ : Set ℝ)) ∩ diagonalSet) ⊆ A := by
    intro x hx
    exact hx.1.1
  have hzero : volume A = (0 : ℝ≥0∞) := hAfin.measure_zero volume
  refine le_antisymm ?_ zero_le
  calc
    xiMeasure (A ×ˢ B) ≤ xiMeasure (A ×ˢ univ) := measure_mono hsub1
    _ = volume (diagEmbedding ⁻¹' ((A ×ˢ (univ : Set ℝ)) ∩ diagonalSet)) :=
      xiMeasure_apply (hA.prod MeasurableSet.univ)
    _ ≤ volume A := measure_mono hpre
    _ = 0 := hzero

/-- On any measurable rectangle $A \times B$ whose second factor has Lebesgue measure zero,
$\xi(A \times B) = 0$. -/
theorem xiMeasure_prod_of_volume_zero {A : Set I} {B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hνB : volume B = 0) :
    xiMeasure (A ×ˢ B) = 0 := by
  have hsub : Subtype.val '' (diagEmbedding ⁻¹' ((A ×ˢ B) ∩ diagonalSet)) ⊆ B ∩ Icc 0 1 := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hx.1.2, x.2⟩
  refine le_antisymm ?_ zero_le
  calc
    xiMeasure (A ×ˢ B) = volume (diagEmbedding ⁻¹' ((A ×ˢ B) ∩ diagonalSet)) :=
      xiMeasure_apply (hA.prod hB)
    _ = volume (Subtype.val '' (diagEmbedding ⁻¹' ((A ×ˢ B) ∩ diagonalSet))) :=
      unitInterval.volume_apply
    _ ≤ volume (B ∩ Icc 0 1) := measure_mono hsub
    _ ≤ volume B := measure_mono inter_subset_left
    _ = 0 := hνB

/-- $\xi(\Delta) = 1$. -/
@[simp]
theorem xiMeasure_diagonalSet : xiMeasure diagonalSet = 1 := by
  rw [xiMeasure_apply measurableSet_diagonalSet]
  have hpre : diagEmbedding ⁻¹' (diagonalSet ∩ diagonalSet) = univ := by
    ext x
    simp [diagEmbedding]
  rw [hpre, measure_univ]

/-- $\xi(\Delta + 1) = 0$. -/
@[simp]
theorem xiMeasure_verticalShift_diagonalSet_one :
    xiMeasure (verticalShift diagonalSet 1) = 0 := by
  rw [xiMeasure_apply (measurableSet_verticalShift measurableSet_diagonalSet 1)]
  have hdisj : verticalShift diagonalSet 1 ∩ diagonalSet = ∅ := by
    ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_verticalShift_iff, mem_diagonalSet_iff, mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2
    linarith
  rw [hdisj, preimage_empty, measure_empty]

end DiagonalMeasure

/-! ### 2. The Counterexample Product Measure $\eta = \rho + \xi$ and Main Theorem -/

section CounterexampleMeasure

/-- The counterexample measure $\eta := \rho + \xi$ on $[0, 1] \times \mathbb{R}$. -/
@[expose] noncomputable def etaMeasure : Measure (I × ℝ) :=
  rhoMeasure + xiMeasure

/-- Definitional unfolding of `Papers.arxiv_2309_17247.etaMeasure`. -/
lemma etaMeasure_def : etaMeasure = rhoMeasure + xiMeasure :=
  rfl

/-- Evaluation of `Papers.arxiv_2309_17247.etaMeasure`. -/
@[simp, grind =]
lemma etaMeasure_apply (E : Set (I × ℝ)) :
    etaMeasure E = rhoMeasure E + xiMeasure E :=
  add_apply rhoMeasure xiMeasure E

/-- `Papers.arxiv_2309_17247.etaMeasure` is a product measure of `counterexampleBaseMeasure`
and Lebesgue measure `volume`, verified by the three-case rectangle analysis in Section 3. -/
instance isProductMeasure_etaMeasure :
    IsProductMeasure counterexampleBaseMeasure volume etaMeasure where
  prod_eq A B hA hB := by
    rw [etaMeasure_apply]
    have hρ : rhoMeasure (A ×ˢ B) = counterexampleBaseMeasure A * volume B :=
      isProductMeasure_rhoMeasure.prod_eq hA hB
    rcases lt_or_eq_of_le (le_top : counterexampleBaseMeasure A ≤ ∞) with hμ_lt | hμ_top
    · rw [xiMeasure_prod_of_finite hA hμ_lt, add_zero, hρ]
    · rcases eq_or_ne (volume B) 0 with hν0 | hνpos
      · rw [xiMeasure_prod_of_volume_zero hA hB hν0, add_zero, hρ]
      · rw [hρ, hμ_top, ENNReal.top_mul hνpos, top_add]

/-- $\eta(\Delta) = 1$. -/
theorem etaMeasure_diagonalSet : etaMeasure diagonalSet = 1 := by
  rw [etaMeasure_apply, rhoMeasure_diagonalSet, xiMeasure_diagonalSet, zero_add]

/-- $\eta(\Delta + 1) = 0$. -/
theorem etaMeasure_verticalShift_diagonalSet_one :
    etaMeasure (verticalShift diagonalSet 1) = 0 := by
  rw [etaMeasure_apply, rhoMeasure_verticalShift_diagonalSet_one,
    xiMeasure_verticalShift_diagonalSet_one, zero_add]

/-- **Main Theorem** (Section 3, Theorem at lines 172–174): There exists a product measure space
$(X \times \mathbb{R}, \mathcal{A} \otimes \mathcal{B}, \varpi)$ together with a measurable set
$B \in \mathcal{A} \otimes \mathcal{B}$ and a shift $c \in \mathbb{R}$ such that
$\varpi(B) \neq \varpi(B + c)$. -/
theorem exists_not_verticalShift_invariant_productMeasure :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (ϖ : Measure (X × ℝ)),
      IsProductMeasure μ volume ϖ ∧
        ∃ (c : ℝ) (B : Set (X × ℝ)),
          MeasurableSet B ∧ ϖ B ≠ ϖ (verticalShift B c) := by
  refine ⟨I, inferInstance, counterexampleBaseMeasure, etaMeasure,
    isProductMeasure_etaMeasure, 1, diagonalSet, measurableSet_diagonalSet, ?_⟩
  rw [etaMeasure_diagonalSet, etaMeasure_verticalShift_diagonalSet_one]
  exact one_ne_zero

/-- The vertical translation-invariance conjecture from Section 1 is false in general when
$\sigma$-finiteness is dropped. -/
theorem not_translationInvariantProductMeasureConjecture :
    ¬ TranslationInvariantProductMeasureConjecture := by
  intro hconj
  have heq := hconj counterexampleBaseMeasure etaMeasure isProductMeasure_etaMeasure
    diagonalSet measurableSet_diagonalSet 1
  rw [etaMeasure_verticalShift_diagonalSet_one, etaMeasure_diagonalSet] at heq
  exact zero_ne_one heq

/-- Parametric family of product measures $\eta_t := \rho + t \cdot \xi$ for $t \in [0, \infty)$
illustrating the abstract's observation that infinitely many distinct product measures exist when
$\sigma$-finiteness is dropped. -/
@[expose] noncomputable def etaFamilyMeasure (t : ℝ≥0) : Measure (I × ℝ) :=
  rhoMeasure + (t : ℝ≥0∞) • xiMeasure

/-- Definitional unfolding of `Papers.arxiv_2309_17247.etaFamilyMeasure`. -/
lemma etaFamilyMeasure_def (t : ℝ≥0) :
    etaFamilyMeasure t = rhoMeasure + (t : ℝ≥0∞) • xiMeasure :=
  rfl

/-- Every member $\eta_t = \rho + t \cdot \xi$ ($t \in [0, \infty)$) is a product measure of
`counterexampleBaseMeasure` and Lebesgue measure `volume`. -/
instance isProductMeasure_etaFamilyMeasure (t : ℝ≥0) :
    IsProductMeasure counterexampleBaseMeasure volume (etaFamilyMeasure t) where
  prod_eq A B hA hB := by
    rw [etaFamilyMeasure_def, add_apply, smul_apply, smul_eq_mul]
    have hρ : rhoMeasure (A ×ˢ B) = counterexampleBaseMeasure A * volume B :=
      isProductMeasure_rhoMeasure.prod_eq hA hB
    rcases lt_or_eq_of_le (le_top : counterexampleBaseMeasure A ≤ ∞) with hμ_lt | hμ_top
    · rw [xiMeasure_prod_of_finite hA hμ_lt, mul_zero, add_zero, hρ]
    · rcases eq_or_ne (volume B) 0 with hν0 | hνpos
      · rw [xiMeasure_prod_of_volume_zero hA hB hν0, mul_zero, add_zero, hρ]
      · rw [hρ, hμ_top, ENNReal.top_mul hνpos, top_add]

/-- Evaluating $\eta_t$ on the diagonal yields $t$. -/
@[simp]
theorem etaFamilyMeasure_diagonalSet (t : ℝ≥0) :
    etaFamilyMeasure t diagonalSet = t := by
  rw [etaFamilyMeasure_def, add_apply, smul_apply, smul_eq_mul,
    rhoMeasure_diagonalSet, xiMeasure_diagonalSet, zero_add, mul_one]

/-- Distinct parameters $t \in \mathbb{R}_{\ge 0}$ yield distinct product measures $\eta_t$,
exhibiting infinitely many product measures on $[0, 1] \times \mathbb{R}$. -/
theorem injective_etaFamilyMeasure : Function.Injective etaFamilyMeasure := by
  intro t₁ t₂ h
  have hval := congrArg (fun ϖ : Measure (I × ℝ) ↦ ϖ diagonalSet) h
  simp only [etaFamilyMeasure_diagonalSet, ENNReal.coe_inj] at hval
  exact hval

end CounterexampleMeasure

end Papers.arxiv_2309_17247
