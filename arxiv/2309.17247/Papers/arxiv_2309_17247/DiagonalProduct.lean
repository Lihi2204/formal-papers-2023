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

public import PaperLib.MeasureTheory.Measure.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Real.Cardinality

/-!
# Vertical Shifts, Sigma-Finite Uniqueness, and the Diagonal of $[0, 1] \times \mathbb{R}$

This module formalizes Sections 1 and 2 of Nicha Khenkhok, *"The translation invariant product
measure problem in non-sigma finite case"*, `arXiv:2309.17247v1`
(https://arxiv.org/abs/2309.17247v1).

We formalize the vertical shift operation $B + c := \{(x, y + c) : (x, y) \in B\}$, the
translation-invariance conjecture for general product measures, the positive uniqueness and
translation-invariance theorem when the first factor is $\sigma$-finite, and the concrete
non-$\sigma$-finite base space $([0, 1], \mathcal{B}([0, 1]), \mu)$ equipped with counting measure
$\mu$ alongside the Carath\'eodory product measure $\pi$ and the completely locally determined
product measure $\rho$, proving $\pi(\Delta) = \infty$ and $\rho(\Delta) = 0$ on the diagonal
$\Delta = \{(x, x) : x \in [0, 1]\}$.

## Main declarations

* `Papers.arxiv_2309_17247.verticalShift`: the vertical shift $B + c$ of a subset
  $B \subseteq X \times \mathbb{R}$ by $c \in \mathbb{R}$.
* `Papers.arxiv_2309_17247.TranslationInvariantProductMeasureConjecture`: the conjecture asking
  whether every product measure on $X \times \mathbb{R}$ is vertically translation invariant.
* `Papers.arxiv_2309_17247.sigmaFinite_verticalShift_invariant`: uniqueness and vertical-shift
  invariance when the first factor $(X, \mathcal{A}, \mu)$ is $\sigma$-finite.
* `Papers.arxiv_2309_17247.counterexampleBaseMeasure`: counting measure on `[0, 1]`
  (`unitInterval`), proved non-$\sigma$-finite in `not_sigmaFinite_counterexampleBaseMeasure`.
* `Papers.arxiv_2309_17247.piMeasure`, `Papers.arxiv_2309_17247.rhoMeasure`: the Carath\'eodory
  and completely locally determined product measures on `[0, 1] × ℝ`.
* `Papers.arxiv_2309_17247.diagonalSet`, `Papers.arxiv_2309_17247.diagonalSet_eq_iInter_iUnion`,
  `Papers.arxiv_2309_17247.piMeasure_diagonalSet`,
  `Papers.arxiv_2309_17247.rhoMeasure_diagonalSet`: measurability and exact $\pi$- and
  $\rho$-measures of the diagonal $\Delta$ and its unit shift $\Delta + 1$.

## Source correspondence

* Section 1 (`main.tex`, lines 118–133, Conjecture):
  `Papers.arxiv_2309_17247.verticalShift`,
  `Papers.arxiv_2309_17247.TranslationInvariantProductMeasureConjecture`,
  `Papers.arxiv_2309_17247.sigmaFinite_verticalShift_invariant`.
* Section 2 (`main.tex`, lines 134–152):
  `Papers.arxiv_2309_17247.counterexampleBaseMeasure`,
  `Papers.arxiv_2309_17247.not_sigmaFinite_counterexampleBaseMeasure`,
  `Papers.arxiv_2309_17247.piMeasure`,
  `Papers.arxiv_2309_17247.rhoMeasure`,
  `Papers.arxiv_2309_17247.diagonalSet`,
  `Papers.arxiv_2309_17247.diagonalSet_eq_iInter_iUnion`,
  `Papers.arxiv_2309_17247.measurableSet_diagonalSet`,
  `Papers.arxiv_2309_17247.piMeasure_diagonalSet`,
  `Papers.arxiv_2309_17247.rhoMeasure_diagonalSet`,
  `Papers.arxiv_2309_17247.rhoMeasure_verticalShift_diagonalSet_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17247

open MeasureTheory Set unitInterval
open scoped ENNReal unitInterval

/-! ### 1. Vertical Shifts, Conjecture, and the Sigma-Finite Case -/

section VerticalShift

variable {X : Type*}

/-- The vertical shift $B + c := \{(x, y + c) : (x, y) \in B\}$ of a subset
$B \subseteq X \times \mathbb{R}$ by $c \in \mathbb{R}$. -/
@[expose] def verticalShift (B : Set (X × ℝ)) (c : ℝ) : Set (X × ℝ) :=
  (fun p : X × ℝ ↦ (p.1, p.2 + c)) '' B

/-- Definitional unfolding of `Papers.arxiv_2309_17247.verticalShift`. -/
lemma verticalShift_def (B : Set (X × ℝ)) (c : ℝ) :
    verticalShift B c = (fun p : X × ℝ ↦ (p.1, p.2 + c)) '' B :=
  rfl

/-- Membership characterization for `Papers.arxiv_2309_17247.verticalShift`. -/
@[simp, grind =]
theorem mem_verticalShift_iff {B : Set (X × ℝ)} {c : ℝ} {p : X × ℝ} :
    p ∈ verticalShift B c ↔ (p.1, p.2 - c) ∈ B := by
  constructor
  · rintro ⟨⟨x, y⟩, hB, hxy⟩
    rcases Prod.ext_iff.mp hxy with ⟨rfl, hy⟩
    simpa [← hy] using hB
  · intro hB
    exact ⟨(p.1, p.2 - c), hB, Prod.ext rfl (sub_add_cancel p.2 c)⟩

/-- Shifting vertically by $0$ leaves a set unchanged. -/
@[simp]
theorem verticalShift_zero (B : Set (X × ℝ)) : verticalShift B 0 = B := by
  ext p
  simp

/-- Sequential vertical shifts add. -/
theorem verticalShift_add (B : Set (X × ℝ)) (c₁ c₂ : ℝ) :
    verticalShift (verticalShift B c₁) c₂ = verticalShift B (c₁ + c₂) := by
  ext p
  simp [sub_sub, add_comm]

/-- The vertical shift of a measurable subset of $X \times \mathbb{R}$ is measurable. -/
theorem measurableSet_verticalShift [MeasurableSpace X] {B : Set (X × ℝ)}
    (hB : MeasurableSet B) (c : ℝ) :
    MeasurableSet (verticalShift B c) := by
  have hpre : verticalShift B c = (fun p : X × ℝ ↦ (p.1, p.2 - c)) ⁻¹' B := by
    ext p
    simp
  rw [hpre]
  exact hB.preimage (measurable_fst.prodMk (measurable_snd.sub measurable_const))

/-- The conjecture from Section 1 asking whether every product measure on $X \times \mathbb{R}$
with Lebesgue measure on $\mathbb{R}$ is invariant under vertical shifts of measurable sets. -/
@[expose] def TranslationInvariantProductMeasureConjecture : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (ϖ : Measure (X × ℝ)),
    IsProductMeasure μ volume ϖ →
      ∀ (B : Set (X × ℝ)), MeasurableSet B → ∀ c : ℝ, ϖ (verticalShift B c) = ϖ B

/-- Definitional unfolding of
`Papers.arxiv_2309_17247.TranslationInvariantProductMeasureConjecture`. -/
theorem translationInvariantProductMeasureConjecture_def :
    TranslationInvariantProductMeasureConjecture =
      (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (ϖ : Measure (X × ℝ)),
        IsProductMeasure μ volume ϖ →
          ∀ (B : Set (X × ℝ)), MeasurableSet B → ∀ c : ℝ, ϖ (verticalShift B c) = ϖ B) :=
  rfl

/-- Characterization of `Papers.arxiv_2309_17247.TranslationInvariantProductMeasureConjecture`. -/
@[simp, grind =]
theorem translationInvariantProductMeasureConjecture_iff :
    TranslationInvariantProductMeasureConjecture ↔
      ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (ϖ : Measure (X × ℝ)),
        IsProductMeasure μ volume ϖ →
          ∀ (B : Set (X × ℝ)), MeasurableSet B → ∀ c : ℝ, ϖ (verticalShift B c) = ϖ B :=
  Iff.rfl

/-- If $(X, \mathcal{A}, \mu)$ is $\sigma$-finite, then the product measure with Lebesgue measure
on $\mathbb{R}$ is uniquely equal to Carath\'eodory's product measure and is invariant under every
vertical shift. -/
theorem sigmaFinite_verticalShift_invariant [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ϖ : Measure (X × ℝ)) (hϖ : IsProductMeasure μ volume ϖ)
    (B : Set (X × ℝ)) (c : ℝ) :
    ϖ = μ.caratheodoryProduct volume ∧ ϖ (verticalShift B c) = ϖ B := by
  refine ⟨hϖ.eq_prod.trans (Measure.caratheodoryProduct_eq_prod μ volume).symm, ?_⟩
  exact hϖ.vertical_shift_eq c B

end VerticalShift

/-! ### 2. Counting Measure on $[0, 1]$, $\pi$ and $\rho$, and the Diagonal $\Delta$ -/

section DiagonalSection

/-- The counting measure on the unit interval $X = [0, 1]$ equipped with its Borel
$\sigma$-algebra. -/
@[expose] noncomputable def counterexampleBaseMeasure : Measure I :=
  Measure.count

/-- Definitional unfolding of `Papers.arxiv_2309_17247.counterexampleBaseMeasure`. -/
lemma counterexampleBaseMeasure_def :
    counterexampleBaseMeasure = (Measure.count : Measure I) :=
  rfl

/-- The counting measure on `[0, 1]` is semifinite. -/
instance instIsSemifiniteCounterexampleBaseMeasure : IsSemifinite counterexampleBaseMeasure :=
  MeasureTheory.instIsSemifiniteCount

/-- The counting measure on `[0, 1]` is not $\sigma$-finite because `[0, 1]` is uncountable. -/
theorem not_sigmaFinite_counterexampleBaseMeasure :
    ¬ SigmaFinite counterexampleBaseMeasure := by
  intro hsf
  have : SigmaFinite (Measure.count : Measure I) := hsf
  let s : ℕ → Set I := spanningSets Measure.count
  have hfin : ∀ n : ℕ, (s n).Finite := fun n ↦
    (Measure.count_apply_lt_top (α := I)).mp (measure_spanningSets_lt_top Measure.count n)
  have hcnt_s : ∀ n : ℕ, (s n).Countable := fun n ↦ (hfin n).countable
  have huniv_cnt : (univ : Set I).Countable := by
    rw [← iUnion_spanningSets (Measure.count : Measure I)]
    exact countable_iUnion hcnt_s
  have hle : Cardinal.mk I ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_univ, Cardinal.le_aleph0_iff_set_countable]
    exact huniv_cnt
  rw [Cardinal.mk_unitInterval] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- The Carath\'eodory product measure $\pi$ on $[0, 1] \times \mathbb{R}$. -/
@[expose] noncomputable def piMeasure : Measure (I × ℝ) :=
  counterexampleBaseMeasure.caratheodoryProduct volume

/-- Definitional unfolding of `Papers.arxiv_2309_17247.piMeasure`. -/
lemma piMeasure_def :
    piMeasure = counterexampleBaseMeasure.caratheodoryProduct volume :=
  rfl

/-- `Papers.arxiv_2309_17247.piMeasure` is a product measure of
`counterexampleBaseMeasure` and Lebesgue measure `volume`. -/
instance isProductMeasure_piMeasure :
    IsProductMeasure counterexampleBaseMeasure volume piMeasure :=
  isProductMeasure_caratheodoryProduct counterexampleBaseMeasure volume

/-- The completely locally determined product measure $\rho$ on $[0, 1] \times \mathbb{R}$. -/
@[expose] noncomputable def rhoMeasure : Measure (I × ℝ) :=
  counterexampleBaseMeasure.cldProduct volume

/-- Definitional unfolding of `Papers.arxiv_2309_17247.rhoMeasure`. -/
lemma rhoMeasure_def :
    rhoMeasure = counterexampleBaseMeasure.cldProduct volume :=
  rfl

/-- `Papers.arxiv_2309_17247.rhoMeasure` is a product measure of
`counterexampleBaseMeasure` and Lebesgue measure `volume`. -/
instance isProductMeasure_rhoMeasure :
    IsProductMeasure counterexampleBaseMeasure volume rhoMeasure :=
  isProductMeasure_cldProduct counterexampleBaseMeasure volume

/-- The diagonal $\Delta = \{(x, x) : x \in [0, 1]\}$ inside $[0, 1] \times \mathbb{R}$. -/
@[expose] def diagonalSet : Set (I × ℝ) :=
  { p | (p.1 : ℝ) = p.2 }

/-- Definitional unfolding of `Papers.arxiv_2309_17247.diagonalSet`. -/
lemma diagonalSet_def : diagonalSet = { p : I × ℝ | (p.1 : ℝ) = p.2 } := rfl

/-- Membership characterization for `Papers.arxiv_2309_17247.diagonalSet`. -/
@[simp, grind =]
theorem mem_diagonalSet_iff {p : I × ℝ} : p ∈ diagonalSet ↔ (p.1 : ℝ) = p.2 :=
  Iff.rfl

/-- Exact box-grid representation of the diagonal $\Delta$ matching Section 2 of the paper. -/
theorem diagonalSet_eq_iInter_iUnion :
    diagonalSet =
      ⋂ n : ℕ, ⋃ k : ℕ,
        (Subtype.val ⁻¹' Icc ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1))) ×ˢ
          Icc ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1)) := by
  ext ⟨x, y⟩
  simp only [mem_diagonalSet_iff, mem_iInter, mem_iUnion, mem_prod, mem_preimage, mem_Icc]
  constructor
  · intro hxy n
    subst hxy
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx0 : 0 ≤ ((n : ℝ) + 1) * (x : ℝ) := mul_nonneg hn.le x.2.1
    refine ⟨Nat.floor (((n : ℝ) + 1) * (x : ℝ)), ?_, ?_⟩
    · constructor
      · rw [div_le_iff₀ hn, mul_comm (x : ℝ)]
        exact Nat.floor_le hx0
      · rw [le_div_iff₀ hn, mul_comm (x : ℝ)]
        exact (Nat.lt_floor_add_one _).le
    · constructor
      · rw [div_le_iff₀ hn, mul_comm (x : ℝ)]
        exact Nat.floor_le hx0
      · rw [le_div_iff₀ hn, mul_comm (x : ℝ)]
        exact (Nat.lt_floor_add_one _).le
  · intro h
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    rcases h n with ⟨k, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiff : |(x : ℝ) - y| ≤ 1 / ((n : ℝ) + 1) := by
      rw [abs_sub_le_iff]
      have hsub1 : (x : ℝ) - y ≤ ((k : ℝ) + 1) / (n + 1) - (k : ℝ) / (n + 1) :=
        sub_le_sub hx2 hy1
      have hsub2 : y - (x : ℝ) ≤ ((k : ℝ) + 1) / (n + 1) - (k : ℝ) / (n + 1) :=
        sub_le_sub hy2 hx1
      have hring : ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) =
          1 / ((n : ℝ) + 1) := by ring
      exact ⟨hsub1.trans_eq hring, hsub2.trans_eq hring⟩
    exact hdiff.trans hn.le

/-- The diagonal $\Delta$ belongs to the product $\sigma$-algebra $\mathcal{A} \otimes \mathcal{B}$
on $[0, 1] \times \mathbb{R}$. -/
theorem measurableSet_diagonalSet : MeasurableSet diagonalSet := by
  rw [diagonalSet_eq_iInter_iUnion]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  exact (measurableSet_Icc.preimage measurable_subtype_coe).prod measurableSet_Icc

/-- The Carath\'eodory product measure $\pi$ assigns infinite measure to the diagonal $\Delta$. -/
theorem piMeasure_diagonalSet : piMeasure diagonalSet = ∞ := by
  rw [piMeasure_def, Measure.caratheodoryProduct_apply_iInf _ _ measurableSet_diagonalSet]
  refine top_unique (le_iInf fun A ↦ le_iInf fun B ↦ le_iInf fun hA ↦ le_iInf fun hB ↦
    le_iInf fun hcov ↦ ?_)
  by_contra! hlt
  have hterm : ∀ n : ℕ, counterexampleBaseMeasure (A n) * volume (B n) < ∞ := fun n ↦
    (le_tsum (fun k ↦ counterexampleBaseMeasure (A k) * volume (B k)) n).trans_lt hlt
  have hnull : ∀ n : ℕ, volume ((Subtype.val '' A n) ∩ B n) = 0 := by
    intro n
    rcases ENNReal.mul_lt_top_iff.mp (hterm n) with ⟨hA_lt, _⟩ | hA0 | hB0
    · have hAfin : (A n).Finite :=
        (Measure.count_apply_lt_top (α := I)).mp hA_lt
      exact ((hAfin.image Subtype.val).subset inter_subset_left).measure_zero volume
    · have hAempty : A n = ∅ := Measure.count_eq_zero_iff.mp hA0
      simp [hAempty]
    · exact measure_mono_null inter_subset_right hB0
  have hI_sub : Icc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, (Subtype.val '' A n) ∩ B n := by
    intro r hr
    let x : I := ⟨r, hr⟩
    have hxdiag : (x, r) ∈ diagonalSet := rfl
    rcases mem_iUnion.mp (hcov hxdiag) with ⟨n, hxA, hrB⟩
    exact mem_iUnion.mpr ⟨n, ⟨x, hxA, rfl⟩, hrB⟩
  have hvol0 : volume (Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null hI_sub (measure_iUnion_null hnull)
  simp [Real.volume_Icc] at hvol0

/-- The completely locally determined product measure $\rho$ assigns measure zero to the
diagonal $\Delta$. -/
theorem rhoMeasure_diagonalSet : rhoMeasure diagonalSet = 0 := by
  rw [rhoMeasure_def, Measure.cldProduct_apply _ _ measurableSet_diagonalSet]
  refine le_antisymm ?_ zero_le
  refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
    iSup_le fun hμA ↦ iSup_le fun hνB ↦ ?_
  have hAfin : A.Finite := (Measure.count_apply_lt_top (α := I)).mp hμA
  have hsub : diagonalSet ∩ (A ×ˢ B) ⊆ ⋃ a ∈ A, ({a} : Set I) ×ˢ {(a : ℝ)} := by
    rintro ⟨x, y⟩ ⟨hxy, hxA, _⟩
    have hy : y = (x : ℝ) := (mem_diagonalSet_iff.mp hxy).symm
    refine mem_biUnion hxA ?_
    simp [hy]
  refine (measure_mono hsub).trans_eq (nonpos_iff_eq_zero.mp ?_)
  calc
    counterexampleBaseMeasure.caratheodoryProduct volume (⋃ a ∈ A, ({a} : Set I) ×ˢ {(a : ℝ)})
      = counterexampleBaseMeasure.caratheodoryProduct volume
          (⋃ a ∈ hAfin.toFinset, ({a} : Set I) ×ˢ {(a : ℝ)}) := by
        congr 1
        ext p
        simp [Set.Finite.mem_toFinset]
    _ ≤ ∑ a ∈ hAfin.toFinset,
          counterexampleBaseMeasure.caratheodoryProduct volume (({a} : Set I) ×ˢ {(a : ℝ)}) :=
      measure_biUnion_finset_le _ _
    _ ≤ 0 := le_of_eq <| Finset.sum_eq_zero fun a _ ↦ by
      rw [(isProductMeasure_caratheodoryProduct counterexampleBaseMeasure volume).prod_eq
        (measurableSet_singleton a) (measurableSet_singleton (a : ℝ))]
      simp

/-- The completely locally determined product measure $\rho$ also assigns measure zero to the
unit vertical shift $\Delta + 1$. -/
theorem rhoMeasure_verticalShift_diagonalSet_one :
    rhoMeasure (verticalShift diagonalSet 1) = 0 := by
  rw [rhoMeasure_def, Measure.cldProduct_apply _ _
    (measurableSet_verticalShift measurableSet_diagonalSet 1)]
  refine le_antisymm ?_ zero_le
  refine iSup_le fun A ↦ iSup_le fun B ↦ iSup_le fun hA ↦ iSup_le fun hB ↦
    iSup_le fun hμA ↦ iSup_le fun hνB ↦ ?_
  have hAfin : A.Finite := (Measure.count_apply_lt_top (α := I)).mp hμA
  have hsub : verticalShift diagonalSet 1 ∩ (A ×ˢ B) ⊆
      ⋃ a ∈ A, ({a} : Set I) ×ˢ {(a : ℝ) + 1} := by
    rintro ⟨x, y⟩ ⟨hxy, hxA, _⟩
    rw [mem_verticalShift_iff, mem_diagonalSet_iff] at hxy
    have hy : y = (x : ℝ) + 1 := by
      change (x : ℝ) = y - 1 at hxy
      linarith
    refine mem_biUnion hxA ?_
    simp [hy]
  refine (measure_mono hsub).trans_eq (nonpos_iff_eq_zero.mp ?_)
  calc
    counterexampleBaseMeasure.caratheodoryProduct volume
        (⋃ a ∈ A, ({a} : Set I) ×ˢ {(a : ℝ) + 1})
      = counterexampleBaseMeasure.caratheodoryProduct volume
          (⋃ a ∈ hAfin.toFinset, ({a} : Set I) ×ˢ {(a : ℝ) + 1}) := by
        congr 1
        ext p
        simp [Set.Finite.mem_toFinset]
    _ ≤ ∑ a ∈ hAfin.toFinset,
          counterexampleBaseMeasure.caratheodoryProduct volume
            (({a} : Set I) ×ˢ {(a : ℝ) + 1}) :=
      measure_biUnion_finset_le _ _
    _ ≤ 0 := le_of_eq <| Finset.sum_eq_zero fun a _ ↦ by
      rw [(isProductMeasure_caratheodoryProduct counterexampleBaseMeasure volume).prod_eq
        (measurableSet_singleton a) (measurableSet_singleton ((a : ℝ) + 1))]
      simp

end DiagonalSection

end Papers.arxiv_2309_17247
