module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. M. Khakimov, M. T. Makhammadaliev, and F. H. Haydarov, "New class of Gibbs measures for two
state Hard-Core model on a Cayley tree", arXiv:2306.03429 (v1), https://arxiv.org/abs/2306.03429.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2306_03429.AlternatingSystem
public import Papers.arxiv_2306_03429.BoundaryClassification
public import Papers.arxiv_2306_03429.CayleyTree
public import Papers.arxiv_2306_03429.HardCoreModel
public import Papers.arxiv_2306_03429.KnownMeasures
public import Papers.arxiv_2306_03429.SplittingGibbsMeasure

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parameter Injectivity and Classification of Periodic Hard-Core Gibbs Measures

This module proves parameter injectivity for non-translation-invariant alternating Hard-Core
Splitting Gibbs Measures, characterizes all index-$2$ subgroups of $G_k$ via $H_A$, establishes the
equivalence of $H_{N_k}$-weak periodicity and $G_k^{(2)}$-periodicity, proves the exact
characterization of $G_k^{(2)}$-periodic Splitting Gibbs Measures via the $m = r = 0$ alternating
family, and establishes the full classification of finite-index subgroup-periodic Hard-Core
Splitting Gibbs Measures on $G_k$ (`k ≥ 2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03429.altField_param_injective`,
  `Papers.arxiv_2306_03429.altMeasure_param_injective`,
  `Papers.arxiv_2306_03429.altMeasure_notMem_altMeasureSet_of_ne`: injectivity of `(m, r, h, l)`
  for non-translation-invariant alternating boundary fields and Splitting Gibbs Measures.
* `Papers.arxiv_2306_03429.subgrpA_univ_eq_evenSubgroup`,
  `Papers.arxiv_2306_03429.index_subgrpA_eq_two`,
  `Papers.arxiv_2306_03429.index_eq_two_iff_exists_subgrpA`,
  `Papers.arxiv_2306_03429.isWeaklyPeriodicField_evenSubgroup_iff`,
  `Papers.arxiv_2306_03429.isWeaklyPeriodicMeasure_subgrpA_univ_iff`: characterization of
  index-$2$ subgroups of $G_k$ as $H_A$ (`A.Nonempty`) and equivalence of $H_{N_k}$-weak
  periodicity with $G_k^{(2)}$-periodicity.
* `Papers.arxiv_2306_03429.isNormalPeriodicMeasure_evenSubgroup_iff`,
  `Papers.arxiv_2306_03429.mem_altMeasureSet_zero_zero_of_isNormalPeriodicMeasure`,
  `Papers.arxiv_2306_03429.isNormalPeriodicMeasure_classification`,
  `Papers.arxiv_2306_03429.not_isNormalPeriodicMeasure_altMeasure_of_ne_zero_zero`: complete
  classification of finite-index periodic Splitting Gibbs Measures (`k ≥ 2`) as either
  translation-invariant or $G_k^{(2)}$-periodic (`m = r = 0`), and non-periodicity of all
  non-translation-invariant alternating Splitting Gibbs Measures for `(m, r) ≠ (0, 0)`.

## Source correspondence

Formalizes `HC-2-AGM.tex` Remark 2 (lines 259–261) and Section 4 (lines 854–910) of
`arXiv:2306.03429v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_03429

/-! ### Parameter Injectivity for Non-Translation-Invariant Alternating Measures -/

/-- For `m₁ < k`, `r₁ ≤ k`, `m₂ ≤ k`, `r₂ ≤ k`, and `h₁ ≠ l₁`, equality of the alternating boundary
fields `altField k m₁ r₁ true h₁ l₁` and `altField k m₂ r₂ true h₂ l₂` forces equality of all four
parameters `(m₁, r₁, h₁, l₁) = (m₂, r₂, h₂, l₂)`. -/
theorem altField_param_injective {k m₁ r₁ m₂ r₂ : ℕ} (hm₁ : m₁ < k) (hr₁ : r₁ ≤ k)
    (hm₂ : m₂ ≤ k) (hr₂ : r₂ ≤ k) {h₁ l₁ h₂ l₂ : ℝ} (hne : h₁ ≠ l₁)
    (heq : altField k m₁ r₁ true h₁ l₁ = altField k m₂ r₂ true h₂ l₂) :
    m₁ = m₂ ∧ r₁ = r₂ ∧ h₁ = h₂ ∧ l₁ = l₂ := by
  have hh : h₁ = h₂ := by simpa [altField_def] using congrFun heq []
  subst hh
  let x₁ : HalfTree k := [⟨m₁, hm₁⟩]
  have hx₁_lhs : altField k m₁ r₁ true h₁ l₁ x₁ = l₁ := by simp [x₁, altField_def]
  rcases eq_or_lt_of_le hm₂ with rfl | hm₂_lt
  · have hx₁_eq := congrFun heq x₁
    rw [hx₁_lhs, altField_self_true] at hx₁_eq
    exact absurd hx₁_eq.symm hne
  · have hm_le : m₂ ≤ m₁ := by
      by_contra hlt
      push Not at hlt
      have hx₁_eq := congrFun heq x₁
      rw [hx₁_lhs] at hx₁_eq
      simp only [x₁, altField_def, altColor_cons, altColor_nil, ↓reduceIte, decide_eq_true_eq,
        hlt] at hx₁_eq
      exact hne hx₁_eq.symm
    have hl : l₁ = l₂ := by
      have hx₁_eq := congrFun heq x₁
      rw [hx₁_lhs] at hx₁_eq
      have hnot : ¬ m₁ < m₂ := by omega
      simpa [x₁, altField_def, hnot] using hx₁_eq
    subst hl
    have hm_ge : m₁ ≤ m₂ := by
      by_contra hlt
      push Not at hlt
      let x₂ : HalfTree k := [⟨m₂, hm₂_lt⟩]
      have hx₂_eq := congrFun heq x₂
      simp only [x₂, altField_def, altColor_cons, altColor_nil, ↓reduceIte, decide_eq_true_eq,
        hlt, lt_irrefl] at hx₂_eq
      exact hne hx₂_eq
    have hm_eq : m₁ = m₂ := le_antisymm hm_ge hm_le
    subst hm_eq
    have hr_eq : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with hr_lt | rfl | hr_gt
      · have hr₁_lt_k : r₁ < k := lt_of_lt_of_le hr_lt hr₂
        have hy_eq := congrFun heq (⟨r₁, hr₁_lt_k⟩ :: x₁)
        have hnot : ¬ r₂ ≤ r₁ := by omega
        simp only [x₁, altField_def, altColor_cons, altColor_nil, ↓reduceIte, lt_irrefl,
          decide_false, Bool.false_eq_true, decide_eq_true_eq, le_rfl, hnot] at hy_eq
        exact absurd hy_eq hne
      · rfl
      · have hr₂_lt_k : r₂ < k := lt_of_lt_of_le hr_gt hr₁
        have hy_eq := congrFun heq (⟨r₂, hr₂_lt_k⟩ :: x₁)
        have hnot : ¬ r₁ ≤ r₂ := by omega
        simp only [x₁, altField_def, altColor_cons, altColor_nil, ↓reduceIte, lt_irrefl,
          decide_false, Bool.false_eq_true, decide_eq_true_eq, le_rfl, hnot] at hy_eq
        exact absurd hy_eq.symm hne
    exact ⟨rfl, hr_eq, rfl, rfl⟩

/-- For `m₁ < k`, `r₁ ≤ k`, `m₂ ≤ k`, `r₂ ≤ k`, `lam > 0`, and `h₁ ≠ l₁`, equality of the
alternating Splitting Gibbs Measures `altMeasure k m₁ r₁ ...` and `altMeasure k m₂ r₂ ...` forces
`(m₁, r₁, h₁, l₁) = (m₂, r₂, h₂, l₂)`. -/
theorem altMeasure_param_injective {k m₁ r₁ m₂ r₂ : ℕ} (hm₁ : m₁ < k) (hr₁ : r₁ ≤ k)
    (hm₂ : m₂ ≤ k) (hr₂ : r₂ ≤ k) {lam : ℝ} (hlam : 0 < lam)
    {h₁ l₁ h₂ l₂ : ℝ} (hne : h₁ ≠ l₁)
    (hsol₁ : AltSol k m₁ r₁ lam h₁ l₁) (hsol₂ : AltSol k m₂ r₂ lam h₂ l₂)
    (heq : altMeasure k m₁ r₁ hlam hm₁.le hr₁ h₁ l₁ hsol₁ =
      altMeasure k m₂ r₂ hlam hm₂ hr₂ h₂ l₂ hsol₂) :
    m₁ = m₂ ∧ r₁ = r₂ ∧ h₁ = h₂ ∧ l₁ = l₂ := by
  rw [altMeasure_def, altMeasure_def] at heq
  exact altField_param_injective hm₁ hr₁ hm₂ hr₂ hne
    (splittingGibbsMeasure_injective hlam _ _ heq)

/-- A non-translation-invariant alternating Splitting Gibbs Measure (`m₁ < k`, `h₁ ≠ l₁`) with
branching parameters `(m₁, r₁)` does not belong to `AltMeasureSet k m₂ r₂ hm₂ hr₂ hlam` for any
distinct pair `(m₂, r₂) ≠ (m₁, r₁)`. -/
theorem altMeasure_notMem_altMeasureSet_of_ne {k m₁ r₁ m₂ r₂ : ℕ} (hm₁ : m₁ < k)
    (hr₁ : r₁ ≤ k) (hm₂ : m₂ ≤ k) (hr₂ : r₂ ≤ k) {lam : ℝ} (hlam : 0 < lam)
    {h₁ l₁ : ℝ} (hne : h₁ ≠ l₁) (hsol₁ : AltSol k m₁ r₁ lam h₁ l₁)
    (hpair_ne : (m₁, r₁) ≠ (m₂, r₂)) :
    altMeasure k m₁ r₁ hlam hm₁.le hr₁ h₁ l₁ hsol₁ ∉ AltMeasureSet k m₂ r₂ hm₂ hr₂ hlam := by
  rintro ⟨h₂, l₂, hsol₂, heq⟩
  rcases altMeasure_param_injective hm₁ hr₁ hm₂ hr₂ hlam hne hsol₁ hsol₂ heq with
    ⟨rfl, rfl, _, _⟩
  exact hpair_ne rfl

/-! ### Index-$2$ Subgroups $H_A$ and Equivalence at $A = \mathrm{univ}$ -/

private lemma sum_genCount_univ {k : ℕ} (x : CayleyGroup k) :
    ∑ a : Fin (k + 1), genCount a x = wordLen x := by
  simp_rw [genCount_def, wordLen_def]
  induction x.1 with
  | nil => simp
  | cons b t ih =>
    have hcnt : ∀ a : Fin (k + 1), (b :: t).count a = t.count a + if a = b then 1 else 0 :=
      fun a ↦ by
        rw [List.count_cons]; by_cases hab : a = b <;> [simp [hab]; simp [hab, Ne.symm hab]]
    simp_rw [hcnt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ b) h), ih, List.length_cons]

/-- For the full generator set `A = Finset.univ`, `subgrpA k Finset.univ` coincides with the
even-word-length subgroup `evenSubgroup k`. -/
@[simp, grind =]
theorem subgrpA_univ_eq_evenSubgroup (k : ℕ) :
    subgrpA k Finset.univ = evenSubgroup k := by
  ext x
  rw [mem_subgrpA_iff, mem_evenSubgroup_iff, sum_genCount_univ]

private lemma subgrpA_empty_eq_top (k : ℕ) :
    subgrpA k (∅ : Finset (Fin (k + 1))) = ⊤ := by
  ext x
  simp

private lemma mul_mem_subgrpA_iff {k : ℕ} (A : Finset (Fin (k + 1))) (x y : CayleyGroup k) :
    x * y ∈ subgrpA k A ↔ (x ∈ subgrpA k A ↔ y ∈ subgrpA k A) := by
  simp only [subgrpA_def, MonoidHom.mem_ker, map_mul]
  generalize hu_eq : Multiplicative.toAdd (parityHomA k A x) = u
  generalize hv_eq : Multiplicative.toAdd (parityHomA k A y) = v
  have hu : parityHomA k A x = Multiplicative.ofAdd u := by rw [← hu_eq]; rfl
  have hv : parityHomA k A y = Multiplicative.ofAdd v := by rw [← hv_eq]; rfl
  rw [hu, hv, ← ofAdd_add]
  change Multiplicative.ofAdd (u + v) = Multiplicative.ofAdd 0 ↔
    (Multiplicative.ofAdd u = Multiplicative.ofAdd 0 ↔
      Multiplicative.ofAdd v = Multiplicative.ofAdd 0)
  rw [Multiplicative.ofAdd.injective.eq_iff, Multiplicative.ofAdd.injective.eq_iff,
    Multiplicative.ofAdd.injective.eq_iff]
  have hzmod : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 0 ↔ b = 0) := by
    intro a b
    fin_cases a <;> fin_cases b
    · change (0 : ZMod 2) + 0 = 0 ↔ ((0 : ZMod 2) = 0 ↔ (0 : ZMod 2) = 0); decide
    · change (0 : ZMod 2) + 1 = 0 ↔ ((0 : ZMod 2) = 0 ↔ (1 : ZMod 2) = 0); decide
    · change (1 : ZMod 2) + 0 = 0 ↔ ((1 : ZMod 2) = 0 ↔ (0 : ZMod 2) = 0); decide
    · change (1 : ZMod 2) + 1 = 0 ↔ ((1 : ZMod 2) = 0 ↔ (1 : ZMod 2) = 0); decide
  exact hzmod u v

/-- For every nonempty subset `A` of generators, `subgrpA k A` has index `2` in `CayleyGroup k`. -/
theorem index_subgrpA_eq_two {k : ℕ} {A : Finset (Fin (k + 1))} (hA : A.Nonempty) :
    (subgrpA k A).index = 2 := by
  rcases hA with ⟨i, hi⟩
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨gen i, ?_, fun b ↦ ?_⟩
  · have h := mul_gen_mem_subgrpA_iff A 1 i
    simpa [hi] using h
  · rw [mul_gen_mem_subgrpA_iff A b i, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    exact (Classical.em (b ∈ subgrpA k A)).symm

/-- Every subgroup of index `2` in `CayleyGroup k` is of the form `subgrpA k A` for a nonempty
generator subset `A : Finset (Fin (k + 1))`. -/
theorem index_eq_two_iff_exists_subgrpA {k : ℕ} (N : Subgroup (CayleyGroup k)) :
    N.index = 2 ↔ ∃ A : Finset (Fin (k + 1)), A.Nonempty ∧ N = subgrpA k A := by
  refine ⟨fun hN ↦ ?_, ?_⟩
  · classical
    let A : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) ↦ gen i ∉ N
    have hmulN : ∀ x y : CayleyGroup k, x * y ∈ N ↔ (x ∈ N ↔ y ∈ N) :=
      fun x y ↦ Subgroup.mul_mem_iff_of_index_two hN
    have hgen : ∀ i : Fin (k + 1), gen i ∈ N ↔ gen i ∈ subgrpA k A := fun i ↦ by
      have hgA : gen i ∈ subgrpA k A ↔ i ∉ A := by
        simpa using mul_gen_mem_subgrpA_iff A 1 i
      rw [hgA]
      simp [A]
    have hlist : ∀ l : List (Fin (k + 1)),
        (l.map gen).prod ∈ N ↔ (l.map gen).prod ∈ subgrpA k A := by
      intro l
      induction l with
      | nil => simp
      | cons i t ih =>
        rw [List.map_cons, List.prod_cons, hmulN, mul_mem_subgrpA_iff, hgen i, ih]
    have hN_eq : N = subgrpA k A := by
      ext x
      conv_lhs => rw [x.eq_prod_map_gen]
      conv_rhs => rw [x.eq_prod_map_gen]
      exact hlist x.1
    have hAne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hA_emp
      rw [hN_eq, hA_emp, subgrpA_empty_eq_top, Subgroup.index_top] at hN
      omega
    exact ⟨A, hAne, hN_eq⟩
  · rintro ⟨A, hA, rfl⟩
    exact index_subgrpA_eq_two hA

/-- Every `N`-periodic field for a normal subgroup `N` is also `N`-weakly periodic. -/
theorem IsNormalPeriodicField.isWeaklyPeriodicField {k : ℕ} {N : Subgroup (CayleyGroup k)}
    [N.Normal] {z : CayleyGroup k → ℝ} (hz : IsNormalPeriodicField N z) :
    IsWeaklyPeriodicField N z := by
  rw [isNormalPeriodicField_iff] at hz
  rw [isWeaklyPeriodicField_iff]
  refine ⟨fun q _ ↦ Quotient.liftOn' q z fun a b hab ↦ ?_, fun x _ ↦ rfl⟩
  have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
  have hmem' : b * a⁻¹ ∈ N := by
    simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem (a⁻¹ * b) hmem a
  have hmul : b * a⁻¹ * a = b := by simp [mul_assoc]
  exact (hz (b * a⁻¹) hmem' a).symm.trans (congrArg z hmul)

/-- Every `N`-periodic Splitting Gibbs Measure for a normal subgroup `N` is also `N`-weakly
periodic. -/
theorem IsNormalPeriodicMeasure.isWeaklyPeriodicMeasure {k : ℕ} {N : Subgroup (CayleyGroup k)}
    [N.Normal] {lam : ℝ} {hlam : 0 < lam} {μ : Measure (HalfTree k → Bool)}
    (hμ : IsNormalPeriodicMeasure N hlam μ) :
    IsWeaklyPeriodicMeasure N hlam μ := by
  rw [isNormalPeriodicMeasure_iff] at hμ
  rw [isWeaklyPeriodicMeasure_iff]
  rcases hμ with ⟨z, hz, hper, rfl⟩
  exact ⟨z, hz, hper.isWeaklyPeriodicField, rfl⟩

/-- A field `z : CayleyGroup k → ℝ` is `evenSubgroup k`-weakly periodic if and only if on all
non-identity vertices `x ≠ 1` it coincides with `evenPeriodicField k h l` for some `h, l : ℝ`. -/
theorem isWeaklyPeriodicField_evenSubgroup_iff {k : ℕ} (z : CayleyGroup k → ℝ) :
    IsWeaklyPeriodicField (evenSubgroup k) z ↔
      ∃ h l : ℝ, ∀ x : CayleyGroup k, x ≠ 1 → z x = evenPeriodicField k h l x := by
  rw [isWeaklyPeriodicField_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hidx : (evenSubgroup k).index = 2 := by
      rw [← subgrpA_univ_eq_evenSubgroup]
      exact index_subgrpA_eq_two ⟨0, Finset.mem_univ 0⟩
    have hg0_not : gen (0 : Fin (k + 1)) ∉ evenSubgroup k := by
      rw [mem_evenSubgroup_iff, wordLen_gen]
      decide
    have hmk_of_not : ∀ y : CayleyGroup k, y ∉ evenSubgroup k →
        (QuotientGroup.mk y : CayleyGroup k ⧸ evenSubgroup k) = QuotientGroup.mk (gen 0) := by
      intro y hy
      rw [QuotientGroup.eq]
      have hy_inv : y⁻¹ ∉ evenSubgroup k := fun hmem ↦ hy (inv_inv y ▸ Subgroup.inv_mem _ hmem)
      exact (Subgroup.mul_mem_iff_of_index_two hidx).mpr (iff_of_false hy_inv hg0_not)
    let q₁ : CayleyGroup k ⧸ evenSubgroup k := QuotientGroup.mk (gen 0)
    refine ⟨f 1 q₁, f q₁ 1, fun x hx ↦ ?_⟩
    have hplen := wordLen_parent_add_one hx
    rw [hf x hx, evenPeriodicField_def]
    by_cases hxE : x ∈ evenSubgroup k
    · have hp_not : parent x ∉ evenSubgroup k := by
        rw [mem_evenSubgroup_iff] at hxE ⊢
        omega
      have hqx : (QuotientGroup.mk x : CayleyGroup k ⧸ evenSubgroup k) = 1 :=
        (QuotientGroup.eq_one_iff x).mpr hxE
      simp [hxE, hqx, hmk_of_not (parent x) hp_not, q₁]
    · have hp_mem : parent x ∈ evenSubgroup k := by
        rw [mem_evenSubgroup_iff] at hxE ⊢
        omega
      have hqp : (QuotientGroup.mk (parent x) : CayleyGroup k ⧸ evenSubgroup k) = 1 :=
        (QuotientGroup.eq_one_iff (parent x)).mpr hp_mem
      simp [hxE, hmk_of_not x hxE, hqp, q₁]
  · rintro ⟨h, l, hz⟩
    classical
    refine ⟨fun q _ ↦ if q = 1 then h else l, fun x hx ↦ ?_⟩
    simp only [hz x hx, evenPeriodicField_def, QuotientGroup.eq_one_iff]

/-- At `A = Finset.univ`, `subgrpA k Finset.univ`-weakly periodic Splitting Gibbs Measures coincide
with `evenSubgroup k`-periodic Splitting Gibbs Measures. -/
theorem isWeaklyPeriodicMeasure_subgrpA_univ_iff {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (μ : Measure (HalfTree k → Bool)) :
    IsWeaklyPeriodicMeasure (subgrpA k Finset.univ) hlam μ ↔
      IsNormalPeriodicMeasure (evenSubgroup k) hlam μ := by
  rw [subgrpA_univ_eq_evenSubgroup]
  refine ⟨?_, fun hμ ↦ hμ.isWeaklyPeriodicMeasure⟩
  rw [isWeaklyPeriodicMeasure_iff, isNormalPeriodicMeasure_iff]
  rintro ⟨z, hz, hw, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx_nil : ∀ x : HalfTree 0, x = [] := fun x ↦ by
      cases x with
      | nil => rfl
      | cons i _ => exact Fin.elim0 i
    have hcomp : evenPeriodicField 0 (z 1) 0 ∘ halfTreeToCayley 0 = z ∘ halfTreeToCayley 0 := by
      funext x
      rw [hx_nil x]
      simp
    refine ⟨evenPeriodicField 0 (z 1) 0, hcomp.symm ▸ hz,
      isNormalPeriodicField_evenPeriodicField 0 (z 1) 0, ?_⟩
    exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
      rw [splittingGibbsMeasure_cylinder]
      simp_rw [hcomp]
  · obtain ⟨h, l, hzx⟩ := (isWeaklyPeriodicField_evenSubgroup_iff z).mp hw
    have hne1 : ∀ x : HalfTree k, x ≠ [] → halfTreeToCayley k x ≠ 1 := fun x hx h1 ↦ hx <| by
      have hlen : (halfTreeToCayley k x).1.length = 0 := by simp [h1]
      rwa [← wordLen_def, wordLen_halfTreeToCayley, List.length_eq_zero_iff] at hlen
    rcases (isBoundaryField_iff k lam _).mp hz with ⟨_, heq⟩
    have hz1 : z 1 = (1 + lam * l)⁻¹ ^ k := by
      have hroot := heq []
      simp only [Function.comp_apply, halfTreeToCayley_nil] at hroot
      have hchild : ∀ y ∈ halfSucc ([] : HalfTree k), z (halfTreeToCayley k y) = l := fun y hy ↦ by
        rcases mem_halfSucc.mp hy with ⟨j, rfl⟩
        rw [hzx _ (hne1 [j] (List.cons_ne_nil j [])), evenPeriodicField_halfTreeToCayley]
        simp [altField_def]
      rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
        card_halfSucc] at hroot
      exact hroot
    let i₀ : Fin k := ⟨0, hk⟩
    let x₂ : HalfTree k := [i₀, i₀]
    have hh_eq : h = (1 + lam * l)⁻¹ ^ k := by
      have hx₂ := heq x₂
      simp only [Function.comp_apply] at hx₂
      have hx₂_val : z (halfTreeToCayley k x₂) = h := by
        rw [hzx _ (hne1 x₂ (List.cons_ne_nil _ _)), evenPeriodicField_halfTreeToCayley]
        simp [x₂, altField_def]
      have hchild : ∀ y ∈ halfSucc x₂, z (halfTreeToCayley k y) = l := fun y hy ↦ by
        rcases mem_halfSucc.mp hy with ⟨j, rfl⟩
        rw [hzx _ (hne1 (j :: x₂) (List.cons_ne_nil _ _)), evenPeriodicField_halfTreeToCayley]
        simp [x₂, altField_def]
      rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
        card_halfSucc] at hx₂
      exact hx₂_val.symm.trans hx₂
    have hcomp : z ∘ halfTreeToCayley k = evenPeriodicField k h l ∘ halfTreeToCayley k := by
      funext x
      by_cases hx : x = []
      · subst hx
        simp [hz1, hh_eq]
      · exact hzx _ (hne1 x hx)
    refine ⟨evenPeriodicField k h l, hcomp ▸ hz,
      isNormalPeriodicField_evenPeriodicField k h l, ?_⟩
    exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
      rw [splittingGibbsMeasure_cylinder]
      simp_rw [hcomp]

/-! ### Exact Characterization of $G_k^{(2)}$-Periodic Splitting Gibbs Measures -/

/-- A Splitting Gibbs Measure `μ` at activity `lam > 0` is `evenSubgroup k`-periodic if and only if
`μ` belongs to the `m = r = 0` alternating family `AltMeasureSet k 0 0 ... hlam`. -/
theorem isNormalPeriodicMeasure_evenSubgroup_iff {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (HalfTree k → Bool)) :
    IsNormalPeriodicMeasure (evenSubgroup k) hlam μ ↔
      μ ∈ AltMeasureSet k 0 0 (Nat.zero_le k) (Nat.zero_le k) hlam := by
  refine ⟨?_, ?_⟩
  · rw [isNormalPeriodicMeasure_iff]
    rintro ⟨z, hz, hper, rfl⟩
    rw [isNormalPeriodicField_iff] at hper
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hx_nil : ∀ x : HalfTree 0, x = [] := fun x ↦ by
        cases x with
        | nil => rfl
        | cons i _ => exact Fin.elim0 i
      have hti : IsTranslationInvariantMeasure hlam
          (splittingGibbsMeasure 0 lam (z ∘ halfTreeToCayley 0) hlam hz) :=
        ⟨z ∘ halfTreeToCayley 0, hz,
          (isTranslationInvariantField_iff _).mpr ⟨z 1, fun x ↦ by simp [hx_nil x]⟩, rfl⟩
      rw [(isTranslationInvariantMeasure_iff_eq_tiGibbsMeasure hlam _).mp hti]
      exact tiGibbsMeasure_mem_altMeasureSet (Nat.zero_le 0) (Nat.zero_le 0) hlam
    · have hidx : (evenSubgroup k).index = 2 := by
        rw [← subgrpA_univ_eq_evenSubgroup]
        exact index_subgrpA_eq_two ⟨0, Finset.mem_univ 0⟩
      have hg0_not : gen (0 : Fin (k + 1)) ∉ evenSubgroup k := by
        rw [mem_evenSubgroup_iff, wordLen_gen]
        decide
      let h := z 1
      let l := z (gen 0)
      have hz_eq : ∀ x : CayleyGroup k, z x = evenPeriodicField k h l x := fun x ↦ by
        rw [evenPeriodicField_def]
        by_cases hxE : x ∈ evenSubgroup k
        · simpa [hxE, h] using hper x hxE 1
        · have hmem : x * (gen 0)⁻¹ ∈ evenSubgroup k := by
            rw [gen_inv]
            exact (Subgroup.mul_mem_iff_of_index_two hidx).mpr (iff_of_false hxE hg0_not)
          have hmul : x * (gen 0)⁻¹ * gen 0 = x := by simp [mul_assoc]
          rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hxE)]
          exact (congrArg z hmul.symm).trans (hper (x * (gen 0)⁻¹) hmem (gen 0))
      have hcomp : z ∘ halfTreeToCayley k = altField k 0 0 true h l :=
        funext fun x ↦ (hz_eq (halfTreeToCayley k x)).trans
          (evenPeriodicField_halfTreeToCayley k h l x)
      have hz_alt : IsBoundaryField k lam (altField k 0 0 true h l) := hcomp ▸ hz
      rcases (isBoundaryField_iff k lam _).mp hz_alt with ⟨hpos, heq⟩
      have hh_pos : 0 < h := by simpa [altField_def] using hpos []
      let x₁ : HalfTree k := [⟨0, hk⟩]
      have hl_pos : 0 < l := by simpa [x₁, altField_def] using hpos x₁
      have hh_eq : h = (1 + lam * h)⁻¹ ^ 0 * (1 + lam * l)⁻¹ ^ (k - 0) := by
        have h0 := heq []
        have hchild : ∀ y ∈ halfSucc ([] : HalfTree k), altField k 0 0 true h l y = l :=
          fun y hy ↦ by
            rcases mem_halfSucc.mp hy with ⟨j, rfl⟩
            simp [altField_def]
        rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
          card_halfSucc] at h0
        simpa [altField_def] using h0
      have hl_eq : l = (1 + lam * l)⁻¹ ^ 0 * (1 + lam * h)⁻¹ ^ (k - 0) := by
        have h1 := heq x₁
        have hchild : ∀ y ∈ halfSucc x₁, altField k 0 0 true h l y = h := fun y hy ↦ by
          rcases mem_halfSucc.mp hy with ⟨j, rfl⟩
          simp [x₁, altField_def]
        rw [Finset.prod_congr rfl fun y hy ↦ by rw [hchild y hy], Finset.prod_const,
          card_halfSucc] at h1
        simpa [x₁, altField_def] using h1
      have hsol : AltSol k 0 0 lam h l := (altSol_iff k 0 0 lam h l).mpr ⟨hh_pos, hl_pos, hh_eq,
        hl_eq⟩
      refine ⟨h, l, hsol, ?_⟩
      rw [altMeasure_def]
      exact splittingGibbsMeasure_unique hlam _ fun n σ_n ↦ by
        rw [splittingGibbsMeasure_cylinder]
        simp_rw [hcomp]
  · rintro ⟨h, l, hsol, rfl⟩
    exact isNormalPeriodicMeasure_altMeasure_zero_zero hlam h l hsol

/-! ### Classification of Finite-Index Periodic Splitting Gibbs Measures -/

private lemma exists_pow_succ_mem_of_finiteIndex {k : ℕ} (M : Subgroup (CayleyGroup k))
    [M.FiniteIndex] (w : CayleyGroup k) :
    ∃ m : ℕ, w ^ (m + 1) ∈ M := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (QuotientGroup.mk (w ^ n) : CayleyGroup k ⧸ M))
  have hlt : ∀ {a b : ℕ}, a < b →
      (QuotientGroup.mk (w ^ a) : CayleyGroup k ⧸ M) = QuotientGroup.mk (w ^ b) →
      ∃ m : ℕ, w ^ (m + 1) ∈ M := by
    intro a b hab hq
    refine ⟨b - a - 1, ?_⟩
    have hb : b = a + (b - a - 1 + 1) := by omega
    rw [hb, pow_add, QuotientGroup.eq] at hq
    simpa [mul_assoc] using hq
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij heq
  · exact absurd rfl hne
  · exact hlt hji heq.symm

private lemma mul_val_eq_append {k : ℕ} {v u : CayleyGroup k}
    (hno : ∀ b : Fin (k + 1), v.1.getLast? = some b → u.1.head? ≠ some b) :
    (v * u).1 = v.1 ++ u.1 := by
  have hgo : ∀ (l : List (Fin (k + 1))) (hl : l.IsChain (· ≠ ·)),
      (∀ b : Fin (k + 1), l.getLast? = some b → u.1.head? ≠ some b) →
      (actWord l u).1 = l ++ u.1 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons c t ih =>
      intro hl hno_l
      cases t with
      | nil =>
        have hu : u.1.head? ≠ some c := hno_l c rfl
        change actGenList c u.1 = [c] ++ u.1
        cases hval : u.1 with
        | nil => rfl
        | cons a s =>
          have hca : c ≠ a := fun h ↦ hu (by simp [hval, h])
          change (if c = a then s else c :: a :: s) = c :: a :: s
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hca
      | cons d t' =>
        have hcd : c ≠ d := (List.isChain_cons_cons.mp hl).1
        have ht_chain : (d :: t').IsChain (· ≠ ·) := hl.tail
        have hno' : ∀ b : Fin (k + 1), (d :: t').getLast? = some b → u.1.head? ≠ some b :=
          fun b hb ↦ hno_l b (by simpa using hb)
        have hrec : (actWord (d :: t') u).1 = (d :: t') ++ u.1 := ih ht_chain hno'
        change actGenList c (actWord (d :: t') u).1 = (c :: d :: t') ++ u.1
        rw [hrec]
        change (if c = d then t' ++ u.1 else c :: d :: (t' ++ u.1)) = c :: d :: (t' ++ u.1)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hcd
  exact hgo v.1 v.2 hno

private lemma head?_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma getLast?_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α} (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    have hne : t ++ l₂ ≠ [] := fun heq ↦ h (List.append_eq_nil_iff.mp heq).2
    rw [List.cons_append, List.getLast?_cons_of_ne_nil hne, ih]

private lemma pow_gen_mul_gen_head_last {k : ℕ} {c d : Fin (k + 1)} (hcd : c ≠ d) (m : ℕ) :
    ((gen c * gen d) ^ (m + 1)).1.head? = some c ∧
      ((gen c * gen d) ^ (m + 1)).1.getLast? = some d ∧
      ((gen c * gen d) ^ (m + 1)).1 ≠ [] := by
  have hbase : (gen c * gen d).1 = [c, d] :=
    mul_val_eq_append fun b hb ↦ by
      have hcb : c = b := by simpa using hb
      subst hcb
      simp [hcd.symm]
  induction m with
  | zero =>
    rw [pow_one, hbase]
    exact ⟨rfl, rfl, List.cons_ne_nil _ _⟩
  | succ m ih =>
    rcases ih with ⟨hhead, hlast, hne⟩
    have hstep : (((gen c * gen d) ^ (m + 1)) * (gen c * gen d)).1 =
        ((gen c * gen d) ^ (m + 1)).1 ++ [c, d] := by
      rw [← hbase]
      refine mul_val_eq_append fun b hb ↦ ?_
      have hbd : b = d := Option.some.inj (hb.symm.trans hlast)
      subst hbd
      rw [hbase]
      simp [hcd]
    rw [pow_succ, hstep]
    refine ⟨(head?_append_of_ne_nil hne).trans hhead, ?_,
      fun h ↦ hne (List.append_eq_nil_iff.mp h).1⟩
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil c [d])]
    rfl

private lemma halfTreeToCayley_cons_val {k : ℕ} (i : Fin k) (x : HalfTree k) :
    (halfTreeToCayley k (i :: x)).1 =
      (halfTreeToCayley k x).1 ++
        [((halfTreeToCayley k x).1.getLast?.getD 0).succAbove i] := by
  let y := halfTreeToCayley k x
  let last : Fin (k + 1) := y.1.getLast?.getD 0
  change (y * gen (last.succAbove i)).1 = y.1 ++ [last.succAbove i]
  refine mul_val_eq_append fun b hb ↦ ?_
  have hlast : last = b := by simp [last, hb]
  rw [gen_val, hlast]
  simp

private lemma exists_halfTreeToCayley_of_head_ne_zero {k : ℕ} {u : CayleyGroup k}
    (hne : u.1 ≠ []) (hhead : u.1.head? ≠ some 0) :
    ∃ x : HalfTree k, x ≠ [] ∧ halfTreeToCayley k x = u := by
  rcases u with ⟨l, hl⟩
  dsimp only at hne hhead
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init b ih =>
    by_cases hinit : init = []
    · subst hinit
      have hb0 : b ≠ 0 := fun h ↦ hhead (by simp [h])
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hb0
      refine ⟨[i], List.cons_ne_nil i [], CayleyGroup.ext ?_⟩
      rw [halfTreeToCayley_cons_val, halfTreeToCayley_nil, CayleyGroup.one_val]
      simpa using hi
    · have hinit_chain : init.IsChain (· ≠ ·) := hl.prefix ⟨[b], rfl⟩
      have hinit_head : init.head? ≠ some 0 := by
        rwa [← head?_append_of_ne_nil hinit (l₂ := [b])]
      obtain ⟨x₀, hx₀_ne, hx₀_eq⟩ := ih hinit_chain hinit hinit_head
      let c : Fin (k + 1) := init.getLast hinit
      have hc_some : init.getLast? = some c := List.getLast?_eq_some_getLast hinit
      have hbc : b ≠ c := by
        have hsplit : init ++ [b] = init.dropLast ++ [c, b] := by
          conv_lhs => rw [← List.dropLast_append_getLast hinit]
          simp [c]
        have hpair : [c, b].IsChain (· ≠ ·) := by
          rw [hsplit] at hl
          exact hl.suffix ⟨init.dropLast, rfl⟩
        exact (List.isChain_cons_cons.mp hpair).1.symm
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hbc
      refine ⟨i :: x₀, List.cons_ne_nil i x₀, CayleyGroup.ext ?_⟩
      have hx₀_val : (halfTreeToCayley k x₀).1 = init := congrArg Subtype.val hx₀_eq
      rw [halfTreeToCayley_cons_val, hx₀_val, hc_some, Option.getD_some, hi]

private lemma parent_eq_mul_gen_of_getLast {k : ℕ} {u : CayleyGroup k} {b₀ : Fin (k + 1)}
    (hlast : u.1.getLast? = some b₀) :
    parent u = u * gen b₀ := by
  have hne : u.1 ≠ [] := fun h ↦ by simp [h] at hlast
  have hget : u.1.getLast hne = b₀ :=
    Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
  have hu_split : u.1 = (parent u).1 ++ [b₀] := by
    rw [parent_def, ← hget]
    exact (List.dropLast_append_getLast hne).symm
  have hpar_no : ∀ b : Fin (k + 1), (parent u).1.getLast? = some b → (gen b₀).1.head? ≠ some b := by
    intro b hb
    have hp_ne : (parent u).1 ≠ [] := fun h ↦ by simp [h] at hb
    have hp_get : (parent u).1.getLast hp_ne = b :=
      Option.some.inj ((List.getLast?_eq_some_getLast hp_ne).symm.trans hb)
    have hsplit2 : u.1 = (parent u).1.dropLast ++ [b, b₀] := by
      rw [hu_split]
      conv_lhs => arg 1; rw [← List.dropLast_append_getLast hp_ne]
      simp [hp_get]
    have hpair : [b, b₀].IsChain (· ≠ ·) := by
      have hu2 := u.2
      rw [hsplit2] at hu2
      exact hu2.suffix ⟨(parent u).1.dropLast, rfl⟩
    have hbb₀ : b ≠ b₀ := (List.isChain_cons_cons.mp hpair).1
    simp [hbb₀.symm]
  have hmul : parent u * gen b₀ = u :=
    CayleyGroup.ext ((mul_val_eq_append hpar_no).trans hu_split.symm)
  calc
    parent u = parent u * (gen b₀ * gen b₀) := by simp
    _ = (parent u * gen b₀) * gen b₀ := (mul_assoc _ _ _).symm
    _ = u * gen b₀ := by rw [hmul]

private lemma directSucc_eq_image_erase {k : ℕ} {x : CayleyGroup k}
    {a₀ : Fin (k + 1)} (hx : x ≠ 1) (hpar : parent x = x * gen a₀) :
    directSucc x = (Finset.univ.erase a₀).image (fun b : Fin (k + 1) ↦ x * gen b) := by
  have hinj : Function.Injective (fun b : Fin (k + 1) ↦ x * gen b) :=
    fun _ _ h ↦ gen_injective k (mul_left_cancel h)
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · have hnotpar : y ≠ parent x := fun heq ↦ parent_notMem_directSucc hx (heq ▸ hy)
    rcases cayleyTreeGraph_adj.mp (mem_directSucc.mp hy).1 with ⟨b, rfl⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr
      ⟨fun hba ↦ hnotpar (hba ▸ hpar.symm), Finset.mem_univ b⟩, rfl⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_fin, Nat.add_sub_cancel, card_directSucc_of_ne_one hx]

private lemma exists_two_ne_fin {k : ℕ} (hk : 2 ≤ k) (b₀ : Fin (k + 1)) :
    ∃ c d : Fin (k + 1), c ≠ b₀ ∧ d ≠ b₀ ∧ c ≠ d := by
  let p₀ : Fin (k + 1) := ⟨0, by omega⟩
  let p₁ : Fin (k + 1) := ⟨1, by omega⟩
  let p₂ : Fin (k + 1) := ⟨2, by omega⟩
  have hp01 : p₀ ≠ p₁ := by simp [Fin.ext_iff, p₀, p₁]
  have hp02 : p₀ ≠ p₂ := by simp [Fin.ext_iff, p₀, p₂]
  have hp12 : p₁ ≠ p₂ := by simp [Fin.ext_iff, p₁, p₂]
  by_cases hb0 : b₀ = p₀
  · subst hb0
    exact ⟨p₁, p₂, hp01.symm, hp02.symm, hp12⟩
  · by_cases hb1 : b₀ = p₁
    · subst hb1
      exact ⟨p₀, p₂, hp01, hp12.symm, hp02⟩
    · exact ⟨p₀, p₁, Ne.symm hb0, Ne.symm hb1, hp01⟩

/-- For `k ≥ 2` and `lam > 0`, every `N`-periodic Splitting Gibbs Measure with respect to a
finite-index subgroup `N ≤ CayleyGroup k` belongs to the `m = r = 0` alternating family
`AltMeasureSet k 0 0 ... hlam`. -/
theorem mem_altMeasureSet_zero_zero_of_isNormalPeriodicMeasure {k : ℕ} (hk : 2 ≤ k)
    (N : Subgroup (CayleyGroup k)) [N.FiniteIndex] {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (HalfTree k → Bool)} (hper : IsNormalPeriodicMeasure N hlam μ) :
    μ ∈ AltMeasureSet k 0 0 (Nat.zero_le k) (Nat.zero_le k) hlam := by
  rw [isNormalPeriodicMeasure_iff] at hper
  rcases hper with ⟨z, hz, hper_z, rfl⟩
  rw [isNormalPeriodicField_iff] at hper_z
  let M : Subgroup (CayleyGroup k) := N.normalCore
  have hMN : M ≤ N := N.normalCore_le
  have hleft : ∀ m ∈ M, ∀ g : CayleyGroup k, z (m * g) = z g :=
    fun m hm g ↦ hper_z m (hMN hm) g
  have hright : ∀ m ∈ M, ∀ g : CayleyGroup k, z (g * m) = z g := by
    intro m hm g
    have hconj : g * m * g⁻¹ ∈ M := (inferInstance : M.Normal).conj_mem m hm g
    have hmul : g * m * g⁻¹ * g = g * m := by simp [mul_assoc]
    rw [← hmul]
    exact hleft (g * m * g⁻¹) hconj g
  rcases (isBoundaryField_iff k lam _).mp hz with ⟨hz_pos_ht, hz_eq_ht⟩
  have hfull : ∀ (g : CayleyGroup k) (b₀ : Fin (k + 1)),
      0 < z g ∧ z g = ∏ b ∈ Finset.univ.erase b₀, (1 + lam * z (g * gen b))⁻¹ := by
    intro g b₀
    obtain ⟨c, d, hcb, hdb, hcd⟩ := exists_two_ne_fin hk b₀
    obtain ⟨m₁, hr₁_mem⟩ := exists_pow_succ_mem_of_finiteIndex M (gen c * gen b₀)
    obtain ⟨m₂, hr₂_mem⟩ := exists_pow_succ_mem_of_finiteIndex M (gen d * gen b₀)
    obtain ⟨hr₁_head, hr₁_last, hr₁_ne⟩ := pow_gen_mul_gen_head_last hcb m₁
    obtain ⟨hr₂_head, hr₂_last, hr₂_ne⟩ := pow_gen_mul_gen_head_last hdb m₂
    have hpad_right : ∃ r ∈ M, (g * r).1.getLast? = some b₀ ∧ (g * r).1 ≠ [] := by
      by_cases hgl : g.1.getLast? = some b₀
      · refine ⟨1, M.one_mem, ?_⟩
        rw [mul_one]
        exact ⟨hgl, fun h ↦ by simp [h] at hgl⟩
      · by_cases hgc : g.1.getLast? = some c
        · refine ⟨(gen d * gen b₀) ^ (m₂ + 1), hr₂_mem, ?_⟩
          have hval : (g * (gen d * gen b₀) ^ (m₂ + 1)).1 =
              g.1 ++ ((gen d * gen b₀) ^ (m₂ + 1)).1 := by
            refine mul_val_eq_append fun b hb ↦ ?_
            have hbc : b = c := Option.some.inj (hb.symm.trans hgc)
            subst hbc
            rw [hr₂_head]
            exact fun h ↦ hcd (Option.some.inj h).symm
          rw [hval]
          exact ⟨(getLast?_append_of_ne_nil g.1 hr₂_ne).trans hr₂_last,
            fun h ↦ hr₂_ne (List.append_eq_nil_iff.mp h).2⟩
        · refine ⟨(gen c * gen b₀) ^ (m₁ + 1), hr₁_mem, ?_⟩
          have hval : (g * (gen c * gen b₀) ^ (m₁ + 1)).1 =
              g.1 ++ ((gen c * gen b₀) ^ (m₁ + 1)).1 := by
            refine mul_val_eq_append fun b hb ↦ ?_
            rw [hr₁_head]
            exact fun h ↦ hgc (hb.trans h.symm)
          rw [hval]
          exact ⟨(getLast?_append_of_ne_nil g.1 hr₁_ne).trans hr₁_last,
            fun h ↦ hr₁_ne (List.append_eq_nil_iff.mp h).2⟩
    obtain ⟨r, hr_mem, hwr_last, hwr_ne⟩ := hpad_right
    let w := g * r
    let e₁ : Fin (k + 1) := ⟨1, by omega⟩
    let e₂ : Fin (k + 1) := ⟨2, by omega⟩
    have he12 : e₁ ≠ e₂ := by simp [Fin.ext_iff, e₁, e₂]
    have he10 : e₁ ≠ 0 := by simp [Fin.ext_iff, e₁]
    have he20 : e₂ ≠ 0 := by simp [Fin.ext_iff, e₂]
    obtain ⟨n₁, hl₁_mem⟩ := exists_pow_succ_mem_of_finiteIndex M (gen e₂ * gen e₁)
    obtain ⟨n₂, hl₂_mem⟩ := exists_pow_succ_mem_of_finiteIndex M (gen e₁ * gen e₂)
    obtain ⟨hl₁_head, hl₁_last, hl₁_ne⟩ := pow_gen_mul_gen_head_last he12.symm n₁
    obtain ⟨hl₂_head, hl₂_last, hl₂_ne⟩ := pow_gen_mul_gen_head_last he12 n₂
    have hpad_left : ∃ l ∈ M, (l * w).1 ≠ [] ∧ (l * w).1.head? ≠ some 0 ∧
        (l * w).1.getLast? = some b₀ := by
      by_cases hwh : w.1.head? = some e₁
      · refine ⟨(gen e₁ * gen e₂) ^ (n₂ + 1), hl₂_mem, ?_⟩
        have hval : (((gen e₁ * gen e₂) ^ (n₂ + 1)) * w).1 =
            ((gen e₁ * gen e₂) ^ (n₂ + 1)).1 ++ w.1 := by
          refine mul_val_eq_append fun b hb ↦ ?_
          have hbe : b = e₂ := Option.some.inj (hb.symm.trans hl₂_last)
          subst hbe
          rw [hwh]
          exact fun h ↦ he12 (Option.some.inj h)
        rw [hval]
        refine ⟨fun h ↦ hl₂_ne (List.append_eq_nil_iff.mp h).1, ?_,
          (getLast?_append_of_ne_nil _ hwr_ne).trans hwr_last⟩
        rw [head?_append_of_ne_nil hl₂_ne, hl₂_head]
        exact fun h ↦ he10 (Option.some.inj h)
      · refine ⟨(gen e₂ * gen e₁) ^ (n₁ + 1), hl₁_mem, ?_⟩
        have hval : (((gen e₂ * gen e₁) ^ (n₁ + 1)) * w).1 =
            ((gen e₂ * gen e₁) ^ (n₁ + 1)).1 ++ w.1 := by
          refine mul_val_eq_append fun b hb ↦ ?_
          have hbe : b = e₁ := Option.some.inj (hb.symm.trans hl₁_last)
          subst hbe
          exact hwh
        rw [hval]
        refine ⟨fun h ↦ hl₁_ne (List.append_eq_nil_iff.mp h).1, ?_,
          (getLast?_append_of_ne_nil _ hwr_ne).trans hwr_last⟩
        rw [head?_append_of_ne_nil hl₁_ne, hl₁_head]
        exact fun h ↦ he20 (Option.some.inj h)
    obtain ⟨l, hl_mem, hu_ne, hu_head, hu_last⟩ := hpad_left
    let u := l * w
    obtain ⟨x, hx_ne, hux⟩ := exists_halfTreeToCayley_of_head_ne_zero hu_ne hu_head
    have hu1 : u ≠ 1 := fun h1 ↦ hu_ne (congrArg Subtype.val h1)
    have hpar_u : parent u = u * gen b₀ := parent_eq_mul_gen_of_getLast hu_last
    have hzu_eq : z u = z g := (hleft l hl_mem w).trans (hright r hr_mem g)
    have hzg_pos : 0 < z g := by
      have hpos_u : 0 < z u := by simpa [Function.comp_apply, hux] using hz_pos_ht x
      rwa [hzu_eq] at hpos_u
    have heq_u := hz_eq_ht x
    simp only [Function.comp_apply] at heq_u
    have hprod_x : (∏ y ∈ halfSucc x, (1 + lam * z (halfTreeToCayley k y))⁻¹) =
        ∏ b ∈ Finset.univ.erase b₀, (1 + lam * z (u * gen b))⁻¹ := by
      have h1 : (∏ y ∈ halfSucc x, (1 + lam * z (halfTreeToCayley k y))⁻¹) =
          ∏ y ∈ (halfSucc x).image (halfTreeToCayley k), (1 + lam * z y)⁻¹ :=
        (Finset.prod_image (f := fun y ↦ (1 + lam * z y)⁻¹)
          (fun _ _ _ _ hab ↦ (halfTreeToCayley k).injective hab)).symm
      rw [h1, image_halfSucc_halfTreeToCayley k hx_ne, hux,
        directSucc_eq_image_erase hu1 hpar_u,
        Finset.prod_image (fun _ _ _ _ hab ↦ gen_injective k (mul_left_cancel hab))]
    rw [hux, hzu_eq, hprod_x] at heq_u
    have hchild_eq : ∀ b : Fin (k + 1), z (u * gen b) = z (g * gen b) := fun b ↦ by
      have hr'_mem : (gen b)⁻¹ * r * gen b ∈ M := by
        simpa using (inferInstance : M.Normal).conj_mem r hr_mem (gen b)⁻¹
      have hmul : l * ((g * gen b) * ((gen b)⁻¹ * r * gen b)) = u * gen b := by
        simp only [u, w, mul_assoc, mul_inv_cancel_left]
      rw [← hmul, hleft l hl_mem _, hright _ hr'_mem (g * gen b)]
    refine ⟨hzg_pos, ?_⟩
    rw [heq_u]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [hchild_eq b]
  have hstep : ∀ (g : CayleyGroup k) (b₁ b₂ : Fin (k + 1)),
      z (g * gen b₁) = z (g * gen b₂) := by
    intro g b₁ b₂
    have hprod_eq : ∀ b₀ : Fin (k + 1),
        z g * (1 + lam * z (g * gen b₀))⁻¹ =
          ∏ b : Fin (k + 1), (1 + lam * z (g * gen b))⁻¹ := fun b₀ ↦ by
      rw [(hfull g b₀).2, mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun b ↦ (1 + lam * z (g * gen b))⁻¹)
        (Finset.mem_univ b₀)
    have hmul_eq : z g * (1 + lam * z (g * gen b₁))⁻¹ =
        z g * (1 + lam * z (g * gen b₂))⁻¹ :=
      (hprod_eq b₁).trans (hprod_eq b₂).symm
    have hinv_eq : (1 + lam * z (g * gen b₁))⁻¹ = (1 + lam * z (g * gen b₂))⁻¹ :=
      mul_left_cancel₀ (hfull g b₁).1.ne' hmul_eq
    have hlin_eq : 1 + lam * z (g * gen b₁) = 1 + lam * z (g * gen b₂) :=
      inv_inj.mp hinv_eq
    have hlam_eq : lam * z (g * gen b₁) = lam * z (g * gen b₂) := by linarith
    exact mul_left_cancel₀ hlam.ne' hlam_eq
  have hpair : ∀ (y : CayleyGroup k) (b₁ b₂ : Fin (k + 1)),
      z (y * gen b₁ * gen b₂) = z y := fun y b₁ b₂ ↦ by
    rw [hstep (y * gen b₁) b₂ b₁, mul_assoc, gen_mul_self, mul_one]
  let rec zRevProd : ∀ l : List (Fin (k + 1)),
      z (l.reverse.map gen).prod = if l.length % 2 = 0 then z 1 else z (gen 0)
    | [] => by simp
    | [b] => by simpa using hstep 1 b 0
    | b₂ :: b₁ :: t => by
      have hprod : ((b₂ :: b₁ :: t).reverse.map gen).prod =
          (t.reverse.map gen).prod * gen b₁ * gen b₂ := by
        simp [List.reverse_cons, mul_assoc]
      rw [hprod, hpair]
      have hmod : (b₂ :: b₁ :: t).length % 2 = t.length % 2 := by
        simp only [List.length_cons]
        omega
      rw [hmod]
      exact zRevProd t
  have hz_even : z = evenPeriodicField k (z 1) (z (gen 0)) := by
    funext w
    have hw := zRevProd w.1.reverse
    rw [List.reverse_reverse, ← w.eq_prod_map_gen, List.length_reverse, ← wordLen_def] at hw
    rw [hw, evenPeriodicField_def]
    by_cases hwE : w ∈ evenSubgroup k
    · simp [hwE, mem_evenSubgroup_iff.mp hwE]
    · simp [hwE, mt mem_evenSubgroup_iff.mpr hwE]
  have hper_even : IsNormalPeriodicMeasure (evenSubgroup k) hlam
      (splittingGibbsMeasure k lam (z ∘ halfTreeToCayley k) hlam hz) :=
    (isNormalPeriodicMeasure_iff _ hlam _).mpr
      ⟨z, hz, hz_even ▸ isNormalPeriodicField_evenPeriodicField k (z 1) (z (gen 0)), rfl⟩
  exact (isNormalPeriodicMeasure_evenSubgroup_iff hlam _).mp hper_even

/-- Classification of finite-index periodic Hard-Core Splitting Gibbs Measures (`k ≥ 2`, `lam > 0`):
every `N`-periodic Splitting Gibbs Measure with `[N.FiniteIndex]` is either translation-invariant or
non-translation-invariant `evenSubgroup k`-periodic. -/
theorem isNormalPeriodicMeasure_classification {k : ℕ} (hk : 2 ≤ k)
    (N : Subgroup (CayleyGroup k)) [N.FiniteIndex] {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (HalfTree k → Bool)} (hper : IsNormalPeriodicMeasure N hlam μ) :
    IsTranslationInvariantMeasure hlam μ ∨
      (IsNormalPeriodicMeasure (evenSubgroup k) hlam μ ∧
        ¬ IsTranslationInvariantMeasure hlam μ) := by
  by_cases hti : IsTranslationInvariantMeasure hlam μ
  · exact Or.inl hti
  · exact Or.inr ⟨(isNormalPeriodicMeasure_evenSubgroup_iff hlam μ).mpr
      (mem_altMeasureSet_zero_zero_of_isNormalPeriodicMeasure hk N hlam hper), hti⟩

/-- For `k ≥ 2`, `(m, r) ≠ (0, 0)`, `m < k`, `r ≤ k`, `lam > 0`, and `h ≠ l`, the
non-translation-invariant alternating Splitting Gibbs Measure `altMeasure k m r ... h l hsol` is not
`N`-periodic for any finite-index subgroup `N ≤ CayleyGroup k`. -/
theorem not_isNormalPeriodicMeasure_altMeasure_of_ne_zero_zero {k m r : ℕ} (hk : 2 ≤ k)
    (hm : m < k) (hr : r ≤ k) (hmr_ne : (m, r) ≠ (0, 0)) {lam : ℝ} (hlam : 0 < lam)
    {h l : ℝ} (hne : h ≠ l) (hsol : AltSol k m r lam h l)
    (N : Subgroup (CayleyGroup k)) [N.FiniteIndex] :
    ¬ IsNormalPeriodicMeasure N hlam (altMeasure k m r hlam hm.le hr h l hsol) :=
  fun hper ↦ altMeasure_notMem_altMeasureSet_of_ne hm hr (Nat.zero_le k) (Nat.zero_le k)
    hlam hne hsol hmr_ne
    (mem_altMeasureSet_zero_zero_of_isNormalPeriodicMeasure hk N hlam hper)

end Papers.arxiv_2306_03429
