module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Wesley Pegden, "The Bright
   Side of Simple Heuristics for the TSP", arXiv:2310.03222, https://arxiv.org/abs/2310.03222v1,
   DOI: https://doi.org/10.37236/12651. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.Independence.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Azuma

/-!
# Warnke's Typical Bounded Differences Inequality

This module formalizes Warnke's exponential concentration inequality for observables of independent
random variables satisfying a typical Lipschitz condition on a high-probability event `Γ`, as used
in `arXiv:2310.03222v1`. The proof uses coordinate-splicing expectations on `Measure.pi μ`,
predictable stopping weights guarding bad-exposure events, and single-coordinate Hoeffding MGF
induction along `TauCeti.integral_integral_update_pi`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences`,
  `Papers.arxiv_2310_03222.hasTypicalBoundedDifferences_def`,
  `Papers.arxiv_2310_03222.hasTypicalBoundedDifferences_iff`,
  `Papers.arxiv_2310_03222.hasTypicalBoundedDifferences_univ_iff`,
  `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences.nonneg_of_mem`,
  `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences.hasBoundedDifferences_of_le`,
  `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences.abs_sub_le_add_indicator_compl`,
  `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences.memLp`,
  `Papers.arxiv_2310_03222.HasTypicalBoundedDifferences.integrable`
* `Papers.arxiv_2310_03222.warnke_typical_bounded_differences_pi`,
  `Papers.arxiv_2310_03222.warnke_typical_bounded_differences_pi_lower`,
  `Papers.arxiv_2310_03222.warnke_typical_bounded_differences`,
  `Papers.arxiv_2310_03222.warnke_typical_bounded_differences_lower`
* `Papers.arxiv_2310_03222.exists_nontrivial_warnke_witness`,
  `Papers.arxiv_2310_03222.exists_counterexample_without_le`

## Source correspondence

* `main.tex` (`arXiv:2310.03222v1`):
  - `main.tex:196-198` (`\label{Wcon}` typical Lipschitz condition): `HasTypicalBoundedDifferences`,
    `hasTypicalBoundedDifferences_def`, `hasTypicalBoundedDifferences_iff`,
    `HasTypicalBoundedDifferences.abs_sub_le_add_indicator_compl`.
  - `\label{Wcon}` (`main.tex:194-205`): `warnke_typical_bounded_differences_pi`,
    `warnke_typical_bounded_differences_pi_lower`, `warnke_typical_bounded_differences`,
    `warnke_typical_bounded_differences_lower`.

## Formalization Notes

* `main.tex:194-205` (`arXiv:2310.03222v1`):
  omits Warnke's hypothesis `∀ k, c k ≤ d k` from Lutz Warnke, "On the method of typical bounded
  differences", *Combinatorics, Probability and Computing* 25(2) (2016), Theorem 2, p. 272
  (`0 < c_k ≤ d_k`), which is required when `P(X ∉ Γ) = 0` (`exists_counterexample_without_le`).
  All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03222

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### 1. Typical Bounded-Differences Predicate and Integrability Consequences -/

section TypicalLipschitz

/-- A real-valued observable `f` on a dependent product `∀ j, Λ j` has **typical bounded
differences** with typical constants `c : ι → ℝ` on `Γ` and worst-case constants `d : ι → ℝ`
outside `Γ` if varying coordinate `k` while holding all `j ≠ k` fixed changes `f` by at most `c k`
when `x ∈ Γ` and by at most `d k` when `x ∉ Γ`. -/
def HasTypicalBoundedDifferences {ι : Type*} {Λ : ι → Type*}
    (f : (∀ j, Λ j) → ℝ) (Γ : Set (∀ j, Λ j)) (c d : ι → ℝ) : Prop :=
  ∀ (k : ι) (x y : ∀ j, Λ j), (∀ j, j ≠ k → x j = y j) →
    (x ∈ Γ → |f x - f y| ≤ c k) ∧ (x ∉ Γ → |f x - f y| ≤ d k)

/-- Definitional unfolding of `HasTypicalBoundedDifferences`. -/
theorem hasTypicalBoundedDifferences_def {ι : Type*} {Λ : ι → Type*}
    (f : (∀ j, Λ j) → ℝ) (Γ : Set (∀ j, Λ j)) (c d : ι → ℝ) :
    HasTypicalBoundedDifferences f Γ c d =
      ∀ (k : ι) (x y : ∀ j, Λ j), (∀ j, j ≠ k → x j = y j) →
        (x ∈ Γ → |f x - f y| ≤ c k) ∧ (x ∉ Γ → |f x - f y| ≤ d k) := by
  rfl

/-- Equivalence characterization of `HasTypicalBoundedDifferences`. -/
@[simp, grind =]
theorem hasTypicalBoundedDifferences_iff {ι : Type*} {Λ : ι → Type*}
    {f : (∀ j, Λ j) → ℝ} {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ} :
    HasTypicalBoundedDifferences f Γ c d ↔
      ∀ (k : ι) (x y : ∀ j, Λ j), (∀ j, j ≠ k → x j = y j) →
        (x ∈ Γ → |f x - f y| ≤ c k) ∧ (x ∉ Γ → |f x - f y| ≤ d k) := by
  rfl

/-- When `Γ = Set.univ`, `HasTypicalBoundedDifferences f Set.univ c d` is equivalent to global
bounded differences `ProbabilityTheory.HasBoundedDifferences f c`. -/
theorem hasTypicalBoundedDifferences_univ_iff {ι : Type*} {Λ : ι → Type*}
    {f : (∀ j, Λ j) → ℝ} {c d : ι → ℝ} :
    HasTypicalBoundedDifferences f Set.univ c d ↔
      ProbabilityTheory.HasBoundedDifferences f c := by
  simp [HasTypicalBoundedDifferences, ProbabilityTheory.hasBoundedDifferences_iff]

/-- Every typical constant `c k` is nonnegative whenever `Γ` contains a configuration `x₀`. -/
theorem HasTypicalBoundedDifferences.nonneg_of_mem {ι : Type*} {Λ : ι → Type*}
    {f : (∀ j, Λ j) → ℝ} {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ}
    (hlip : HasTypicalBoundedDifferences f Γ c d) {x₀ : ∀ j, Λ j} (hx₀ : x₀ ∈ Γ) (k : ι) :
    0 ≤ c k := by
  simpa using (hlip k x₀ x₀ fun _ _ ↦ rfl).1 hx₀

/-- Under `∀ k, c k ≤ d k`, typical bounded differences with parameters `(c, d)` imply global
bounded differences with worst-case constants `d`. -/
theorem HasTypicalBoundedDifferences.hasBoundedDifferences_of_le {ι : Type*} {Λ : ι → Type*}
    {f : (∀ j, Λ j) → ℝ} {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ}
    (hlip : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ k, c k ≤ d k) :
    ProbabilityTheory.HasBoundedDifferences f d := by
  rw [ProbabilityTheory.hasBoundedDifferences_iff]
  intro k x y hxy
  by_cases hx : x ∈ Γ
  · exact ((hlip k x y hxy).1 hx).trans (hcd k)
  · exact (hlip k x y hxy).2 hx

/-- Symmetric indicator form of the typical Lipschitz bound: whenever `x` and `y` agree outside
coordinate `k`, `|f x - f y| ≤ c k + (d k - c k) * Set.indicator Γᶜ 1 y`. -/
theorem HasTypicalBoundedDifferences.abs_sub_le_add_indicator_compl {ι : Type*} {Λ : ι → Type*}
    {f : (∀ j, Λ j) → ℝ} {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ}
    (hlip : HasTypicalBoundedDifferences f Γ c d) (k : ι) (x y : ∀ j, Λ j)
    (hxy : ∀ j, j ≠ k → x j = y j) :
    |f x - f y| ≤ c k + (d k - c k) * Set.indicator Γᶜ 1 y := by
  rw [abs_sub_comm]
  have hyx := hlip k y x fun j hj ↦ (hxy j hj).symm
  by_cases hy : y ∈ Γ
  · simpa [Set.indicator, hy] using hyx.1 hy
  · simpa [Set.indicator, hy] using hyx.2 hy

/-- Measurable observables satisfying `HasTypicalBoundedDifferences f Γ c d` with `∀ k, c k ≤ d k`
belong to `Lᵖ(Measure.pi μ)` for every `p : ℝ≥0∞` on a finite product of probability spaces. -/
theorem HasTypicalBoundedDifferences.memLp {ι : Type*} [Fintype ι] {Λ : ι → Type*}
    [∀ j, MeasurableSpace (Λ j)] (μ : ∀ j, Measure (Λ j)) [∀ j, IsProbabilityMeasure (μ j)]
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ}
    (hlip : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ k, c k ≤ d k) (p : ℝ≥0∞) :
    MemLp f p (Measure.pi μ) :=
  (hlip.hasBoundedDifferences_of_le hcd).memLp μ hf p

/-- Measurable observables satisfying `HasTypicalBoundedDifferences f Γ c d` with `∀ k, c k ≤ d k`
are integrable under `Measure.pi μ` on a finite product of probability spaces. -/
theorem HasTypicalBoundedDifferences.integrable {ι : Type*} [Fintype ι] {Λ : ι → Type*}
    [∀ j, MeasurableSpace (Λ j)] (μ : ∀ j, Measure (Λ j)) [∀ j, IsProbabilityMeasure (μ j)]
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {Γ : Set (∀ j, Λ j)} {c d : ι → ℝ}
    (hlip : HasTypicalBoundedDifferences f Γ c d) (hcd : ∀ k, c k ≤ d k) :
    Integrable f (Measure.pi μ) :=
  (hlip.hasBoundedDifferences_of_le hcd).integrable μ hf

end TypicalLipschitz

/-! ### 2. Stopped Coordinate-Splicing Concentration on Product Probability Spaces -/

section ProductSpace

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {g : α → ℝ} (hg : Measurable g) (K : ℝ) (hbdd : ∀ a, |g a| ≤ K) :
    Integrable g ν :=
  (integrable_const K).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun a ↦ by simpa only [Real.norm_eq_abs] using hbdd a)

section SpliceHelpers

variable {N : ℕ} {Λ : Fin N → Type*}

private def splice (m : ℕ) (x y : ∀ j, Λ j) : ∀ j, Λ j := fun j ↦ if j.1 < m then x j else y j

private lemma splice_zero (x y : ∀ j, Λ j) : splice 0 x y = y := by funext j; simp [splice]

private lemma splice_self (x y : ∀ j, Λ j) : splice N x y = x := by funext j; simp [splice, j.2]

private lemma splice_succ_eq_of_ne (k : Fin N) (x y : ∀ j, Λ j) {j : Fin N} (hjk : j ≠ k) :
    splice (k.1 + 1) x y j = splice k.1 x y j := by
  have hj_ne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
  simp only [splice]; split_ifs <;> first | rfl | omega

private lemma splice_update_left_of_le {m : ℕ} {k : Fin N} (hmk : m ≤ k.1) (x y : ∀ j, Λ j)
    (a : Λ k) : splice m (Function.update x k a) y = splice m x y := by
  funext j; simp only [splice]
  split_ifs with hj
  · exact Function.update_of_ne (fun h ↦ by subst h; omega) a x
  · rfl

private lemma splice_succ_update_left (k : Fin N) (x y : ∀ j, Λ j) (a : Λ k) :
    splice (k.1 + 1) (Function.update x k a) y = splice k.1 x (Function.update y k a) := by
  funext j; simp only [splice]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hj_ne : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
    split_ifs
    · exact Function.update_of_ne hjk a x
    · omega
    · omega
    · exact (Function.update_of_ne hjk a y).symm

variable [∀ j, MeasurableSpace (Λ j)]

private lemma measurable_splice_uncurry (m : ℕ) :
    Measurable (fun p : (∀ j, Λ j) × (∀ j, Λ j) ↦ splice m p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  simp only [splice]; split_ifs
  · exact (measurable_pi_apply j).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

private lemma measurable_splice_right (m : ℕ) (x : ∀ j, Λ j) : Measurable (splice m x) :=
  (measurable_splice_uncurry m).comp (measurable_const.prodMk measurable_id)

private noncomputable def spliceAvg (μ : ∀ j, Measure (Λ j)) (g : (∀ j, Λ j) → ℝ) (m : ℕ)
    (x : ∀ j, Λ j) : ℝ :=
  ∫ y, g (splice m x y) ∂Measure.pi μ

private lemma spliceAvg_update_of_le (μ : ∀ j, Measure (Λ j)) (g : (∀ j, Λ j) → ℝ) {m : ℕ}
    {k : Fin N} (hmk : m ≤ k.1) (x : ∀ j, Λ j) (a : Λ k) :
    spliceAvg μ g m (Function.update x k a) = spliceAvg μ g m x := by
  simp only [spliceAvg, splice_update_left_of_le hmk]

private noncomputable def warnkeWeight (μ : ∀ j, Measure (Λ j)) (Γ : Set (∀ j, Λ j))
    (γ : Fin N → ℝ) (k : Fin N) (x : ∀ j, Λ j) : ℝ := by
  classical
  exact if ∀ j : Fin N, j.1 ≤ k.1 → spliceAvg μ (Γᶜ.indicator 1) j.1 x ≤ γ j then 1 else 0

private noncomputable def warnkeStoppedSum (μ : ∀ j, Measure (Λ j)) (Γ : Set (∀ j, Λ j))
    (f : (∀ j, Λ j) → ℝ) (γ : Fin N → ℝ) (m : ℕ) (x : ∀ j, Λ j) : ℝ :=
  ∑ j : Fin N with j.1 < m,
    warnkeWeight μ Γ γ j x * (spliceAvg μ f (j.1 + 1) x - spliceAvg μ f j.1 x)

section WithProbMeasures

variable (μ : ∀ j, Measure (Λ j)) [∀ j, IsProbabilityMeasure (μ j)]

private lemma measurePreserving_splice (m : ℕ) :
    MeasurePreserving (fun p : (∀ j, Λ j) × (∀ j, Λ j) ↦ splice m p.1 p.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_splice_uncurry m, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_splice_uncurry m) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ j, Λ j) × (∀ j, Λ j) ↦ splice m p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j ↦ if j.1 < m then s j else Set.univ) ×ˢ
        (Set.univ.pi fun j ↦ if j.1 < m then Set.univ else s j) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, splice]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨hx, hy⟩ j ↦ ?_⟩
    · by_cases hj : j.1 < m
      · simpa [hj] using h j
      · simp [hj]
    · by_cases hj : j.1 < m
      · simp [hj]
      · simpa [hj] using h j
    · by_cases hj : j.1 < m
      · simpa [hj] using hx j
      · simpa [hj] using hy j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma measurable_spliceAvg {g : (∀ j, Λ j) → ℝ} (hg : Measurable g) (m : ℕ) :
    Measurable (spliceAvg μ g m) := by
  have hm : StronglyMeasurable (Function.uncurry fun x y ↦ g (splice m x y)) :=
    (hg.comp (measurable_splice_uncurry m)).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma abs_spliceAvg_le {g : (∀ j, Λ j) → ℝ} (K : ℝ) (hg_bdd : ∀ z, |g z| ≤ K) (m : ℕ)
    (x : ∀ j, Λ j) : |spliceAvg μ g m x| ≤ K := by
  simpa only [spliceAvg, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all (Measure.pi μ) fun _ ↦ (Real.norm_eq_abs _).trans_le (hg_bdd _))

private lemma integral_spliceAvg_eq {g : (∀ j, Λ j) → ℝ} (hg_int : Integrable g (Measure.pi μ))
    (m : ℕ) : ∫ x, spliceAvg μ g m x ∂Measure.pi μ = ∫ x, g x ∂Measure.pi μ := by
  have hmp := measurePreserving_splice μ m
  have hprod := hmp.integrable_comp_of_integrable hg_int
  exact (integral_prod _ hprod).symm.trans (hmp.hasLaw.integral_comp hg_int.aestronglyMeasurable)

private lemma integral_update_spliceAvg_succ {g : (∀ j, Λ j) → ℝ} (hg : Measurable g) (K : ℝ)
    (hg_bdd : ∀ z, |g z| ≤ K) (k : Fin N) (x : ∀ j, Λ j) :
    ∫ a, spliceAvg μ g (k.1 + 1) (Function.update x k a) ∂μ k = spliceAvg μ g k.1 x := by
  set h : (∀ j, Λ j) → ℝ := fun y ↦ g (splice k.1 x y)
  have hh_meas : Measurable h :=
    hg.comp ((measurable_splice_uncurry k.1).comp (measurable_const.prodMk measurable_id))
  have hh_int := integrable_of_abs_le (Measure.pi μ) hh_meas K fun _ ↦ hg_bdd _
  have hprod := (TauCeti.measurePreserving_update_prod_pi μ k).integrable_comp_of_integrable hh_int
  calc
    ∫ a, spliceAvg μ g (k.1 + 1) (Function.update x k a) ∂μ k
      = ∫ a, ∫ y, h (Function.update y k a) ∂Measure.pi μ ∂μ k := by
          simp only [spliceAvg, splice_succ_update_left, h]
    _ = ∫ q, h (Function.update q.1 k q.2) ∂((Measure.pi μ).prod (μ k)) :=
          (integral_prod_symm _ hprod).symm
    _ = ∫ y, ∫ a, h (Function.update y k a) ∂μ k ∂Measure.pi μ := integral_prod _ hprod
    _ = spliceAvg μ g k.1 x := TauCeti.integral_integral_update_pi μ k hh_int

private lemma markov_bad_exposure_le {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ) (m : ℕ)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    (Measure.pi μ).real {x | γ₀ < spliceAvg μ (Γᶜ.indicator 1) m x} ≤
      (Measure.pi μ).real Γᶜ * γ₀⁻¹ := by
  set ind : (∀ j, Λ j) → ℝ := Γᶜ.indicator 1
  set q : (∀ j, Λ j) → ℝ := spliceAvg μ ind m
  have hind_meas : Measurable ind := measurable_const.indicator hΓ.compl
  have hind_nonneg : ∀ z, 0 ≤ ind z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hind_abs : ∀ z, |ind z| ≤ 1 := fun z ↦ by by_cases hz : z ∈ Γᶜ <;> simp [ind, hz]
  have hind_int := integrable_of_abs_le (Measure.pi μ) hind_meas 1 hind_abs
  have hq_meas : Measurable q := measurable_spliceAvg μ hind_meas m
  have hq_nonneg : ∀ x, 0 ≤ q x := fun x ↦ integral_nonneg fun y ↦ hind_nonneg (splice m x y)
  have hq_int := integrable_of_abs_le (Measure.pi μ) hq_meas 1 (abs_spliceAvg_le μ 1 hind_abs m)
  refine (le_mul_inv_iff₀ hγ₀).mpr ?_
  calc
    (Measure.pi μ).real {x | γ₀ < q x} * γ₀
      = ∫ _ in {x | γ₀ < q x}, γ₀ ∂Measure.pi μ := by simp [smul_eq_mul]
    _ ≤ ∫ x in {x | γ₀ < q x}, q x ∂Measure.pi μ :=
        setIntegral_mono_on integrableOn_const hq_int.integrableOn
          (measurableSet_lt measurable_const hq_meas) fun _ hx ↦ le_of_lt hx
    _ ≤ ∫ x, q x ∂Measure.pi μ := setIntegral_le_integral hq_int (ae_of_all _ hq_nonneg)
    _ = ∫ z, ind z ∂Measure.pi μ := integral_spliceAvg_eq μ hind_int m
    _ = (Measure.pi μ).real Γᶜ := integral_indicator_one hΓ.compl

private lemma abs_warnkeWeight_mul_diff_le {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ)
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {c d γ : Fin N → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hcd : ∀ k, c k ≤ d k)
    (hlip : HasTypicalBoundedDifferences f Γ c d) (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin N) (x : ∀ j, Λ j) (a : Λ k) :
    |warnkeWeight μ Γ γ k x *
        (spliceAvg μ f (k.1 + 1) (Function.update x k a) -
          spliceAvg μ f k.1 (Function.update x k a))| ≤
      c k + γ k * (d k - c k) := by
  classical
  let z₀ : ∀ j, Λ j := fun j ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ j))
  set Bf : ℝ := (∑ j, d j) + |f z₀|
  have hBf : ∀ z, |f z| ≤ Bf := (hlip.hasBoundedDifferences_of_le hcd).abs_le_sum_add_abs z₀
  set x' := Function.update x k a
  simp only [warnkeWeight]
  split_ifs with hcond
  · rw [one_mul]
    have hf1 : Integrable (fun y ↦ f (splice (k.1 + 1) x' y)) (Measure.pi μ) :=
      integrable_of_abs_le (Measure.pi μ) (hf.comp (measurable_splice_right (k.1 + 1) x'))
        Bf fun _ ↦ hBf _
    have hf0 : Integrable (fun y ↦ f (splice k.1 x' y)) (Measure.pi μ) :=
      integrable_of_abs_le (Measure.pi μ) (hf.comp (measurable_splice_right k.1 x'))
        Bf fun _ ↦ hBf _
    have hind0 : Integrable (fun y ↦ (Γᶜ.indicator (1 : (∀ j, Λ j) → ℝ)) (splice k.1 x' y))
        (Measure.pi μ) :=
      integrable_of_abs_le (Measure.pi μ)
        ((measurable_const.indicator hΓ.compl).comp (measurable_splice_right k.1 x')) 1 fun y ↦ by
        by_cases hy : splice k.1 x' y ∈ Γᶜ <;> simp [hy]
    have hD_le : |spliceAvg μ f (k.1 + 1) x' - spliceAvg μ f k.1 x'| ≤
        c k + (d k - c k) * spliceAvg μ (Γᶜ.indicator 1) k.1 x' := by
      rw [show spliceAvg μ f (k.1 + 1) x' - spliceAvg μ f k.1 x' =
        ∫ y, (f (splice (k.1 + 1) x' y) - f (splice k.1 x' y)) ∂Measure.pi μ from
          (integral_sub hf1 hf0).symm]
      calc
        |∫ y, (f (splice (k.1 + 1) x' y) - f (splice k.1 x' y)) ∂Measure.pi μ|
          ≤ ∫ y, |f (splice (k.1 + 1) x' y) - f (splice k.1 x' y)| ∂Measure.pi μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y ↦ f (splice (k.1 + 1) x' y) - f (splice k.1 x' y))
        _ ≤ ∫ y, (c k + (d k - c k) *
              (Γᶜ.indicator (1 : (∀ j, Λ j) → ℝ)) (splice k.1 x' y)) ∂Measure.pi μ :=
            integral_mono (hf1.sub hf0).norm
              ((integrable_const (c k)).add (hind0.const_mul (d k - c k))) fun y ↦ by
              simpa only [Real.norm_eq_abs] using
                hlip.abs_sub_le_add_indicator_compl k _ _ fun j hjk ↦
                  splice_succ_eq_of_ne k x' y hjk
        _ = c k + (d k - c k) * spliceAvg μ (Γᶜ.indicator 1) k.1 x' := by
            rw [integral_add (integrable_const (c k)) (hind0.const_mul (d k - c k)),
              integral_const_mul]
            simp [spliceAvg]
    have hqk : spliceAvg μ (Γᶜ.indicator 1) k.1 x' ≤ γ k := by
      rw [spliceAvg_update_of_le μ _ le_rfl]; exact hcond k le_rfl
    exact hD_le.trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hqk (sub_nonneg.mpr (hcd k))) (c k)).trans_eq
        (by ring))
  · simp [add_nonneg (hc_nonneg k) (mul_nonneg (hγ k).1.le (sub_nonneg.mpr (hcd k)))]

private lemma warnke_stopped_mgf_le {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ)
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {c d γ : Fin N → ℝ}
    (hc_nonneg : ∀ k, 0 ≤ c k) (hcd : ∀ k, c k ≤ d k)
    (hlip : HasTypicalBoundedDifferences f Γ c d) (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) :
    HasSubgaussianMGF (warnkeStoppedSum μ Γ f γ N)
      (∑ k : Fin N, (c k + γ k * (d k - c k)).toNNReal ^ 2) (Measure.pi μ) := by
  classical
  set b : Fin N → ℝ := fun k ↦ c k + γ k * (d k - c k)
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦
    add_nonneg (hc_nonneg k) (mul_nonneg (hγ k).1.le (sub_nonneg.mpr (hcd k)))
  let z₀ : ∀ j, Λ j := fun j ↦ Classical.choice (nonempty_of_isProbabilityMeasure (μ j))
  set Bf : ℝ := (∑ j, d j) + |f z₀|
  have hBf : ∀ z, |f z| ≤ Bf := (hlip.hasBoundedDifferences_of_le hcd).abs_le_sum_add_abs z₀
  set D : Fin N → (∀ j, Λ j) → ℝ := fun k x ↦ spliceAvg μ f (k.1 + 1) x - spliceAvg μ f k.1 x
  have hq_meas : ∀ r, Measurable (spliceAvg μ (Γᶜ.indicator 1) r) :=
    measurable_spliceAvg μ (measurable_const.indicator hΓ.compl)
  have hM_meas : ∀ r, Measurable (spliceAvg μ f r) := measurable_spliceAvg μ hf
  have hD_meas : ∀ k, Measurable (D k) := fun k ↦ (hM_meas (k.1 + 1)).sub (hM_meas k.1)
  have hW_meas : ∀ k, Measurable (warnkeWeight μ Γ γ k) := fun k ↦ by
    have hset : {x : ∀ j, Λ j | ∀ j : Fin N, j.1 ≤ k.1 →
        spliceAvg μ (Γᶜ.indicator 1) j.1 x ≤ γ j} =
        ⋂ (j : Fin N) (_ : j.1 ≤ k.1), {x | spliceAvg μ (Γᶜ.indicator 1) j.1 x ≤ γ j} := by
      ext x; simp
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [hset]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hq_meas j.1) measurable_const
  have hS_meas : ∀ r, Measurable (warnkeStoppedSum μ Γ f γ r) := fun r ↦
    Finset.measurable_sum _ fun j _ ↦ (hW_meas j).mul (hD_meas j)
  have hWD_le : ∀ k x (a : Λ k),
      |warnkeWeight μ Γ γ k x * D k (Function.update x k a)| ≤ b k :=
    abs_warnkeWeight_mul_diff_le μ hΓ hf hc_nonneg hcd hlip hγ
  have hS_exp_int : ∀ r t,
      Integrable (fun x ↦ Real.exp (t * warnkeStoppedSum μ Γ f γ r x)) (Measure.pi μ) := by
    intro r t
    refine integrable_exp_mul_of_mem_Icc (a := -∑ j, b j) (b := ∑ j, b j)
      (hS_meas r).aemeasurable (ae_of_all _ fun x ↦ abs_le.mp ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ by simpa using hWD_le j x (x j)).trans
        (Finset.sum_le_univ_sum_of_nonneg hb_nonneg))
  have hW_upd : ∀ {j k : Fin N} (hjk : j.1 ≤ k.1) (x : ∀ l, Λ l) (a : Λ k),
      warnkeWeight μ Γ γ j (Function.update x k a) = warnkeWeight μ Γ γ j x := by
    intro j k hjk x a; dsimp only [warnkeWeight]; congr 1
    exact propext ⟨fun h i hi ↦ by rw [← spliceAvg_update_of_le μ _ (hi.trans hjk)]; exact h i hi,
      fun h i hi ↦ by rw [spliceAvg_update_of_le μ _ (hi.trans hjk)]; exact h i hi⟩
  have hfilt_step : ∀ k : Fin N, ({j : Fin N | j.1 < k.1 + 1} : Finset (Fin N)) =
      insert k ({j : Fin N | j.1 < k.1} : Finset (Fin N)) := by
    intro k; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim Or.inr (fun e ↦ Or.inl (Fin.ext e)),
      fun h ↦ h.elim (fun e ↦ by subst e; omega) (fun hlt ↦ by omega)⟩
  have hS_step_upd : ∀ (k : Fin N) x (a : Λ k),
      warnkeStoppedSum μ Γ f γ (k.1 + 1) (Function.update x k a) =
        warnkeStoppedSum μ Γ f γ k.1 x +
          warnkeWeight μ Γ γ k x * D k (Function.update x k a) := by
    intro k x a
    have hk_not : k ∉ ({j : Fin N | j.1 < k.1} : Finset (Fin N)) := by simp
    have htail : warnkeStoppedSum μ Γ f γ k.1 (Function.update x k a) =
        warnkeStoppedSum μ Γ f γ k.1 x :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j.1 < k.1 := (Finset.mem_filter.mp hj).2
        rw [hW_upd hjk.le, spliceAvg_update_of_le μ f (Nat.succ_le_of_lt hjk),
          spliceAvg_update_of_le μ f hjk.le]
    dsimp only [warnkeStoppedSum]
    rw [hfilt_step k, Finset.sum_insert hk_not, hW_upd le_rfl]
    change warnkeWeight μ Γ γ k x * D k (Function.update x k a) +
      warnkeStoppedSum μ Γ f γ k.1 (Function.update x k a) = _
    rw [htail, add_comm]; rfl
  have hmgf_ind : ∀ m, m ≤ N → ∀ t : ℝ,
      ∫ x, Real.exp (t * warnkeStoppedSum μ Γ f γ m x) ∂Measure.pi μ ≤
        Real.exp ((∑ j : Fin N with j.1 < m, b j ^ 2) * t ^ 2 / 2) := by
    intro m hm t
    induction m with
    | zero => simp [warnkeStoppedSum]
    | succ m ih =>
        let k : Fin N := ⟨m, hm⟩
        have hk_not : k ∉ ({j : Fin N | j.1 < k.1} : Finset (Fin N)) := by simp
        have hstep_pt : ∀ x,
            ∫ a, Real.exp (t * warnkeStoppedSum μ Γ f γ (m + 1) (Function.update x k a)) ∂μ k ≤
              Real.exp (b k ^ 2 * t ^ 2 / 2) *
                Real.exp (t * warnkeStoppedSum μ Γ f γ m x) := by
          intro x
          set g : Λ k → ℝ := fun a ↦ warnkeWeight μ Γ γ k x * D k (Function.update x k a)
          have hg_meas : Measurable g :=
            measurable_const.mul ((hD_meas k).comp (measurable_update x))
          have hM1_int : Integrable (fun a ↦ spliceAvg μ f (k.1 + 1) (Function.update x k a))
              (μ k) :=
            integrable_of_abs_le (μ k)
              ((hM_meas (k.1 + 1)).comp (measurable_update x)) Bf
              fun a ↦ abs_spliceAvg_le μ Bf hBf (k.1 + 1) (Function.update x k a)
          have hg_zero : ∫ a, g a ∂μ k = 0 := by
            have hD0 : ∫ a, D k (Function.update x k a) ∂μ k = 0 := by
              have hrew : (fun a ↦ D k (Function.update x k a)) =
                  fun a ↦ spliceAvg μ f (k.1 + 1) (Function.update x k a) -
                    spliceAvg μ f k.1 x :=
                funext fun _ ↦ by simp only [D, spliceAvg_update_of_le μ f le_rfl]
              rw [hrew, integral_sub hM1_int (integrable_const _),
                integral_update_spliceAvg_succ μ hf Bf hBf k x]; simp
            simp only [g, integral_const_mul, hD0, mul_zero]
          have hg_osc : ∀ a a' : Λ k, |g a - g a'| ≤ 2 * b k := fun a a' ↦
            (abs_sub _ _).trans ((add_le_add (hWD_le k x a) (hWD_le k x a')).trans_eq (by ring))
          have hhoeff := (μ k).integral_exp_mul_sub_integral_le_of_abs_sub_le
            hg_meas.aemeasurable hg_osc t
          rw [hg_zero] at hhoeff
          have hhoeff' : ∫ a, Real.exp (t * g a) ∂μ k ≤ Real.exp (b k ^ 2 * t ^ 2 / 2) :=
            (le_of_eq (by simp)).trans (hhoeff.trans_eq (by congr 1; ring))
          have hsplit :
              (fun a ↦ Real.exp (t * warnkeStoppedSum μ Γ f γ (m + 1) (Function.update x k a))) =
                fun a ↦ Real.exp (t * g a) * Real.exp (t * warnkeStoppedSum μ Γ f γ m x) := by
            funext a
            change Real.exp (t * warnkeStoppedSum μ Γ f γ (k.1 + 1) (Function.update x k a)) = _
            rw [hS_step_upd k x a, mul_add, add_comm, Real.exp_add]
          rw [hsplit, integral_mul_const]
          exact mul_le_mul_of_nonneg_right hhoeff' (Real.exp_nonneg _)
        have hL_int : Integrable
            (fun x ↦ ∫ a, Real.exp (t * warnkeStoppedSum μ Γ f γ (m + 1)
              (Function.update x k a)) ∂μ k) (Measure.pi μ) :=
          ((TauCeti.measurePreserving_update_prod_pi μ k).integrable_comp_of_integrable
            (hS_exp_int (m + 1) t)).integral_prod_left
        calc
          ∫ x, Real.exp (t * warnkeStoppedSum μ Γ f γ (m + 1) x) ∂Measure.pi μ
            = ∫ x, ∫ a, Real.exp (t * warnkeStoppedSum μ Γ f γ (m + 1)
                (Function.update x k a)) ∂μ k ∂Measure.pi μ :=
                (TauCeti.integral_integral_update_pi μ k (hS_exp_int (m + 1) t)).symm
          _ ≤ ∫ x, Real.exp (b k ^ 2 * t ^ 2 / 2) *
                Real.exp (t * warnkeStoppedSum μ Γ f γ m x) ∂Measure.pi μ :=
                integral_mono hL_int ((hS_exp_int m t).const_mul _) hstep_pt
          _ = Real.exp (b k ^ 2 * t ^ 2 / 2) *
                ∫ x, Real.exp (t * warnkeStoppedSum μ Γ f γ m x) ∂Measure.pi μ :=
                integral_const_mul _ _
          _ ≤ Real.exp (b k ^ 2 * t ^ 2 / 2) *
                Real.exp ((∑ j : Fin N with j.1 < m, b j ^ 2) * t ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (Real.exp_nonneg _)
          _ = Real.exp ((∑ j : Fin N with j.1 < m + 1, b j ^ 2) * t ^ 2 / 2) := by
                change _ = Real.exp ((∑ j : Fin N with j.1 < k.1 + 1, b j ^ 2) * t ^ 2 / 2)
                rw [← Real.exp_add, hfilt_step k, Finset.sum_insert hk_not]; congr 1; ring
  refine ⟨hS_exp_int N, fun t ↦ ?_⟩
  rw [mgf]
  refine (hmgf_ind N le_rfl t).trans_eq ?_
  have hsum_eq : (∑ j : Fin N with j.1 < N, b j ^ 2) =
      ((∑ k : Fin N, (b k).toNNReal ^ 2 : ℝ≥0) : ℝ) := by
    have hfiltN : ({j : Fin N | j.1 < N} : Finset (Fin N)) = Finset.univ := by ext j; simp
    rw [hfiltN, NNReal.coe_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [NNReal.coe_pow, Real.coe_toNNReal (b k) (hb_nonneg k)]
  rw [hsum_eq]

end WithProbMeasures

end SpliceHelpers

/-- **Warnke's typical bounded differences inequality on heterogeneous product probability spaces.**
Let `(Λ j, μ j)` be probability spaces indexed by `Fin N`, `Γ` a measurable typical event, and
`f : (∀ j, Λ j) → ℝ` a measurable observable satisfying `HasTypicalBoundedDifferences f Γ c d` with
`∀ k, c k ≤ d k`. Then for all `γ : Fin N → ℝ` with `γ k ∈ Set.Ioo 0 1` and all `0 ≤ t`,
`(Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
  2 * exp (-t ^ 2 / (2 * ∑ k, (c k + γ k * (d k - c k)) ^ 2)) +
    (Measure.pi μ).real Γᶜ * ∑ k, (γ k)⁻¹`. -/
theorem warnke_typical_bounded_differences_pi {N : ℕ} {Λ : Fin N → Type*}
    [∀ j, MeasurableSpace (Λ j)] (μ : ∀ j, Measure (Λ j))
    [∀ j, IsProbabilityMeasure (μ j)] {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ)
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {c d γ : Fin N → ℝ}
    (hcd : ∀ k, c k ≤ d k) (hlip : HasTypicalBoundedDifferences f Γ c d)
    (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : Fin N, (γ k)⁻¹ := by
  have hle_one : (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rcases Set.eq_empty_or_nonempty Γ with rfl | ⟨x₀, hx₀⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact hle_one.trans (by simp)
    · let k₀ : Fin N := ⟨0, hN⟩
      have h1 : (1 : ℝ) ≤ (γ k₀)⁻¹ := one_le_inv₀ (hγ k₀).1 |>.mpr (hγ k₀).2.le
      have hsum : (1 : ℝ) ≤ ∑ k : Fin N, (γ k)⁻¹ :=
        h1.trans (Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hγ k).1.le) (Finset.mem_univ k₀))
      have hcompl : (Measure.pi μ).real (∅ : Set (∀ j : Fin N, Λ j))ᶜ = 1 := by simp
      have hexp : 0 ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, (c k + γ k * (d k - c k)) ^ 2)) :=
        by positivity
      rw [hcompl, one_mul]; linarith
  · have hc_nonneg : ∀ k, 0 ≤ c k := hlip.nonneg_of_mem hx₀
    set b : Fin N → ℝ := fun k ↦ c k + γ k * (d k - c k)
    have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦
      add_nonneg (hc_nonneg k) (mul_nonneg (hγ k).1.le (sub_nonneg.mpr (hcd k)))
    set SN : (∀ j : Fin N, Λ j) → ℝ := warnkeStoppedSum μ Γ f γ N
    set E : Fin N → Set (∀ j : Fin N, Λ j) :=
      fun k ↦ {x | γ k < spliceAvg μ (Γᶜ.indicator 1) k.1 x}
    have hsub := warnke_stopped_mgf_le μ hΓ hf hc_nonneg hcd hlip hγ
    have hσ : ((∑ k : Fin N, (b k).toNNReal ^ 2 : ℝ≥0) : ℝ) = ∑ k : Fin N, b k ^ 2 := by
      rw [NNReal.coe_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [NNReal.coe_pow, Real.coe_toNNReal (b k) (hb_nonneg k)]
    have htail_pos := hsub.measure_ge_le ht
    have htail_neg := hsub.neg.measure_ge_le ht
    rw [hσ] at htail_pos htail_neg
    have hSN_eq : ∀ x, x ∉ (⋃ k : Fin N, E k) → SN x = f x - ∫ y, f y ∂Measure.pi μ := by
      intro x hx
      have hW1 : ∀ k : Fin N, warnkeWeight μ Γ γ k x = 1 := by
        classical
        intro k; dsimp only [warnkeWeight]
        split_ifs with hall
        · rfl
        · exact False.elim (hall fun j _ ↦ not_lt.mp fun hm ↦ hx (Set.mem_iUnion.mpr ⟨j, hm⟩))
      have hfiltN : ({j : Fin N | j.1 < N} : Finset (Fin N)) = Finset.univ := by ext j; simp
      calc
        SN x = ∑ k : Fin N, (spliceAvg μ f (k.1 + 1) x - spliceAvg μ f k.1 x) := by
          simp only [SN, warnkeStoppedSum, hfiltN]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hW1 k, one_mul]
        _ = ∑ m ∈ Finset.range N, (spliceAvg μ f (m + 1) x - spliceAvg μ f m x) :=
            Fin.sum_univ_eq_sum_range (fun m ↦ spliceAvg μ f (m + 1) x - spliceAvg μ f m x) N
        _ = spliceAvg μ f N x - spliceAvg μ f 0 x :=
            Finset.sum_range_sub (fun m ↦ spliceAvg μ f m x) N
        _ = f x - ∫ y, f y ∂Measure.pi μ := by simp [spliceAvg, splice_self, splice_zero]
    have hincl : {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ⊆
        {x | t ≤ |SN x|} ∪ ⋃ k : Fin N, E k := fun x hx ↦ by
      by_cases hxE : x ∈ ⋃ k : Fin N, E k
      · exact Or.inr hxE
      · left; rw [Set.mem_ofPred_eq] at hx ⊢; rwa [hSN_eq x hxE]
    have hbad : (Measure.pi μ).real (⋃ k : Fin N, E k) ≤
        (Measure.pi μ).real Γᶜ * ∑ k : Fin N, (γ k)⁻¹ :=
      (measureReal_iUnion_fintype_le E).trans
        ((Finset.sum_le_sum fun k _ ↦ markov_bad_exposure_le μ hΓ k.1 (hγ k).1).trans_eq
          (Finset.mul_sum _ _ _).symm)
    calc
      (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|}
        ≤ (Measure.pi μ).real ({x | t ≤ |SN x|} ∪ ⋃ k : Fin N, E k) := measureReal_mono hincl
      _ ≤ (Measure.pi μ).real {x | t ≤ |SN x|} +
            (Measure.pi μ).real (⋃ k : Fin N, E k) := measureReal_union_le _ _
      _ ≤ ((Measure.pi μ).real {x | t ≤ SN x} + (Measure.pi μ).real {x | t ≤ -SN x}) +
            (Measure.pi μ).real (⋃ k : Fin N, E k) :=
          add_le_add (TauCeti.measureReal_le_abs_le_add (f := SN)) le_rfl
      _ ≤ (Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, b k ^ 2)) +
            Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, b k ^ 2))) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin N, (γ k)⁻¹ :=
          add_le_add (add_le_add htail_pos htail_neg) hbad
      _ = 2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, b k ^ 2)) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin N, (γ k)⁻¹ := by ring

/-- **One-sided lower-tail Warnke inequality on heterogeneous product probability spaces.**
Under the hypotheses of `warnke_typical_bounded_differences_pi`, the lower deviation event
`{x | f x ≤ (∫ y, f y ∂Measure.pi μ) - t}` satisfies the same tail bound. -/
theorem warnke_typical_bounded_differences_pi_lower {N : ℕ} {Λ : Fin N → Type*}
    [∀ j, MeasurableSpace (Λ j)] (μ : ∀ j, Measure (Λ j))
    [∀ j, IsProbabilityMeasure (μ j)] {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ)
    {f : (∀ j, Λ j) → ℝ} (hf : Measurable f) {c d γ : Fin N → ℝ}
    (hcd : ∀ k, c k ≤ d k) (hlip : HasTypicalBoundedDifferences f Γ c d)
    (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x ≤ (∫ y, f y ∂Measure.pi μ) - t} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : Fin N, (γ k)⁻¹ := by
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (warnke_typical_bounded_differences_pi μ hΓ hf hcd hlip hγ ht)
  rw [Set.mem_ofPred_eq] at hx ⊢
  exact (by linarith : t ≤ -(f x - ∫ y, f y ∂Measure.pi μ)).trans (neg_le_abs _)

end ProductSpace

/-! ### 3. Warnke's Inequality for Independent Random Variables -/

section IndependentFamily

/-- **Warnke's typical bounded differences inequality for independent random variables.**
Let `X : ∀ j : Fin N, Ω → Λ j` be an independent family of measurable random variables on a
probability space `(Ω, P)`, `Γ ⊆ ∀ j, Λ j` a measurable typical event, and
`f : (∀ j, Λ j) → ℝ` a measurable observable satisfying `HasTypicalBoundedDifferences f Γ c d` with
`∀ k, c k ≤ d k`. Then for all `γ : Fin N → ℝ` with `γ k ∈ Set.Ioo 0 1` and all `0 ≤ t`,
`P.real {ω | t ≤ |f (fun j ↦ X j ω) - ∫ ω', f (fun j ↦ X j ω') ∂P|} ≤
  2 * exp (-t ^ 2 / (2 * ∑ k, (c k + γ k * (d k - c k)) ^ 2)) +
    P.real {ω | (fun j ↦ X j ω) ∉ Γ} * ∑ k, (γ k)⁻¹`. -/
theorem warnke_typical_bounded_differences {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Λ : Fin N → Type*}
    [∀ j, MeasurableSpace (Λ j)] {X : ∀ j, Ω → Λ j}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ) {f : (∀ j, Λ j) → ℝ} (hf : Measurable f)
    {c d γ : Fin N → ℝ} (hcd : ∀ k, c k ≤ d k)
    (hlip : HasTypicalBoundedDifferences f Γ c d)
    (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |f (fun j ↦ X j ω) - ∫ ω', f (fun j ↦ X j ω') ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, (c k + γ k * (d k - c k)) ^ 2)) +
        P.real {ω | (fun j ↦ X j ω) ∉ Γ} * ∑ k : Fin N, (γ k)⁻¹ := by
  set Φ : Ω → ∀ j, Λ j := fun ω j ↦ X j ω
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr hX_meas
  set μ : ∀ j, Measure (Λ j) := fun j ↦ Measure.map (X j) P
  have : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ (Measure.isProbabilityMeasure_map_iff (hX_meas j).aemeasurable).mpr inferInstance
  have hmap : Measure.map Φ P = Measure.pi μ :=
    hX_indep.map_fun_eq_pi_map fun j ↦ (hX_meas j).aemeasurable
  set I : ℝ := ∫ y, f y ∂Measure.pi μ with hI_def
  have hInt : ∫ ω', f (Φ ω') ∂P = I := by
    rw [hI_def, ← hmap, integral_map hΦ_meas.aemeasurable hf.aestronglyMeasurable]
  have hA_meas : MeasurableSet {x : ∀ j, Λ j | t ≤ |f x - I|} :=
    measurableSet_le measurable_const (hf.sub_const I).norm
  have hdev : P.real {ω | t ≤ |f (Φ ω) - ∫ ω', f (Φ ω') ∂P|} =
      (Measure.pi μ).real {x | t ≤ |f x - I|} := by
    rw [hInt, ← hmap, map_measureReal_apply hΦ_meas hA_meas]; rfl
  have hbad : P.real {ω | Φ ω ∉ Γ} = (Measure.pi μ).real Γᶜ := by
    rw [← hmap, map_measureReal_apply hΦ_meas hΓ.compl]; rfl
  rw [hdev, hbad]
  exact warnke_typical_bounded_differences_pi μ hΓ hf hcd hlip hγ ht

/-- **One-sided lower-tail Warnke inequality for independent random variables.**
Under the hypotheses of `warnke_typical_bounded_differences`,
`P.real {ω | f (fun j ↦ X j ω) ≤ (∫ ω', f (fun j ↦ X j ω') ∂P) - t}` satisfies the same upper
bound. -/
theorem warnke_typical_bounded_differences_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {Λ : Fin N → Type*}
    [∀ j, MeasurableSpace (Λ j)] {X : ∀ j, Ω → Λ j}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    {Γ : Set (∀ j, Λ j)} (hΓ : MeasurableSet Γ) {f : (∀ j, Λ j) → ℝ} (hf : Measurable f)
    {c d γ : Fin N → ℝ} (hcd : ∀ k, c k ≤ d k)
    (hlip : HasTypicalBoundedDifferences f Γ c d)
    (hγ : ∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | f (fun j ↦ X j ω) ≤ (∫ ω', f (fun j ↦ X j ω') ∂P) - t} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin N, (c k + γ k * (d k - c k)) ^ 2)) +
        P.real {ω | (fun j ↦ X j ω) ∉ Γ} * ∑ k : Fin N, (γ k)⁻¹ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (warnke_typical_bounded_differences hX_meas hX_indep hΓ hf hcd hlip hγ ht)
  rw [Set.mem_ofPred_eq] at hω ⊢
  exact (by linarith : t ≤ -(f (fun j ↦ X j ω) - ∫ ω', f (fun j ↦ X j ω') ∂P)).trans
    (neg_le_abs _)

end IndependentFamily

/-! ### 4. Domain-Authentic Witnesses and Necessity of `c ≤ d` -/

section Witnesses

private noncomputable def fairCoinPi (n : ℕ) : ∀ _ : Fin n, Measure Bool :=
  fun _ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance instIsProbFairCoinPi (n : ℕ) (j : Fin n) :
    IsProbabilityMeasure (fairCoinPi n j) := by
  dsimp [fairCoinPi]; infer_instance

private def witnessObs (x : Fin 2 → Bool) : ℝ :=
  if x 0 && x 1 then 3 else if x 0 || x 1 then 1 else 0

private lemma hasTypicalBoundedDifferences_witnessObs :
    HasTypicalBoundedDifferences witnessObs {fun _ : Fin 2 ↦ false}
      (fun _ ↦ 1) (fun _ ↦ 2) := by
  intro k x y hxy
  have hmem : (x ∈ ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool))) ↔
      (x 0 = false ∧ x 1 = false) := by
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
      fun ⟨a, b⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  rw [hmem]
  fin_cases k
  · have h1 : x 1 = y 1 := hxy 1 (by decide)
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy0 : y 0 <;>
      simp [witnessObs, hx0, hx1, hy0, ← h1] <;> norm_num
  · have h0 : x 0 = y 0 := hxy 0 (by decide)
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hy1 : y 1 <;>
      simp [witnessObs, hx0, hx1, hy1, ← h0] <;> norm_num

/-- **Nontrivial witness for Warnke's typical bounded differences inequality.**
There exist probability measures `μ` on `Fin 2 → Bool`, a proper nonempty typical event
`Γ ≠ Set.univ`, a non-constant observable `f`, and parameters `c k < d k` and `γ k ∈ (0, 1)` such
that `f` satisfies `HasTypicalBoundedDifferences f Γ c d`, fails global bounded differences at
scale `c`, and satisfies the Warnke concentration bound for all `0 ≤ t`. -/
theorem exists_nontrivial_warnke_witness :
    ∃ (μ : ∀ _ : Fin 2, Measure Bool) (_ : ∀ j, IsProbabilityMeasure (μ j))
      (Γ : Set (Fin 2 → Bool)) (f : (Fin 2 → Bool) → ℝ) (c d γ : Fin 2 → ℝ),
      MeasurableSet Γ ∧ Γ.Nonempty ∧ Γ ≠ Set.univ ∧
      Measurable f ∧ (∃ x y, f x ≠ f y) ∧
      (∀ k, c k < d k) ∧
      HasTypicalBoundedDifferences f Γ c d ∧
      ¬ ProbabilityTheory.HasBoundedDifferences f c ∧
      (∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ t : ℝ, 0 ≤ t →
        (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} ≤
          2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin 2, (c k + γ k * (d k - c k)) ^ 2)) +
            (Measure.pi μ).real Γᶜ * ∑ k : Fin 2, (γ k)⁻¹ := by
  have hΓ_ne_univ : ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) ≠ Set.univ := by
    intro h
    have hmem : (fun _ : Fin 2 ↦ true) ∈ ({fun _ : Fin 2 ↦ false} : Set (Fin 2 → Bool)) := by
      rw [h]; trivial
    exact Bool.false_ne_true (congrFun (Set.mem_singleton_iff.mp hmem) 0).symm
  have hnot_bd : ¬ ProbabilityTheory.HasBoundedDifferences witnessObs (fun _ ↦ 1) := by
    rw [ProbabilityTheory.hasBoundedDifferences_iff]
    intro hbd
    have h := hbd 1 (fun _ ↦ true) (fun i ↦ decide (i = 0)) fun j hj ↦ by
      fin_cases j
      · rfl
      · exact absurd rfl hj
    norm_num [witnessObs] at h
  refine ⟨fairCoinPi 2, inferInstance, {fun _ ↦ false}, witnessObs, fun _ ↦ 1, fun _ ↦ 2,
    fun _ ↦ 1 / 2, MeasurableSet.of_discrete, ⟨fun _ ↦ false, rfl⟩, hΓ_ne_univ,
    Measurable.of_discrete, ⟨fun _ ↦ false, fun _ ↦ true, by norm_num [witnessObs]⟩,
    fun _ ↦ by norm_num, hasTypicalBoundedDifferences_witnessObs, hnot_bd,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, fun t ht ↦
      warnke_typical_bounded_differences_pi (fairCoinPi 2) MeasurableSet.of_discrete
        Measurable.of_discrete (fun _ ↦ by norm_num) hasTypicalBoundedDifferences_witnessObs
        (fun _ ↦ ⟨by norm_num, by norm_num⟩) ht⟩

/-- **Necessity of the dominance hypothesis `∀ k, c k ≤ d k` in Warnke's inequality.**
Without `∀ k, c k ≤ d k`, taking `N = 1`, a fair Bernoulli coordinate on `Bool`, `Γ = Set.univ`,
`f x = if x 0 then 4 else 0`, `c 0 = 4`, `d 0 = 0`, `γ 0 = 7 / 8`, and `t = 2` satisfies all other
hypotheses of `warnke_typical_bounded_differences_pi` while violating its conclusion. -/
theorem exists_counterexample_without_le :
    ∃ (μ : ∀ _ : Fin 1, Measure Bool) (_ : ∀ j, IsProbabilityMeasure (μ j))
      (Γ : Set (Fin 1 → Bool)) (f : (Fin 1 → Bool) → ℝ) (c d γ : Fin 1 → ℝ) (t : ℝ),
      MeasurableSet Γ ∧ Measurable f ∧ (∀ k, 0 < c k) ∧ (∀ k, 0 ≤ d k) ∧
      HasTypicalBoundedDifferences f Γ c d ∧
      (∀ k, γ k ∈ Set.Ioo (0 : ℝ) 1) ∧ 0 ≤ t ∧
      2 * Real.exp (-t ^ 2 / (2 * ∑ k : Fin 1, (c k + γ k * (d k - c k)) ^ 2)) +
        (Measure.pi μ).real Γᶜ * ∑ k : Fin 1, (γ k)⁻¹ <
          (Measure.pi μ).real {x | t ≤ |f x - ∫ y, f y ∂Measure.pi μ|} := by
  let g : Bool → ℝ := fun b ↦ if b then 4 else 0
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ g (x 0)
  have hlip : HasTypicalBoundedDifferences f Set.univ (fun _ ↦ 4) (fun _ ↦ 0) := by
    rw [hasTypicalBoundedDifferences_univ_iff, ProbabilityTheory.hasBoundedDifferences_iff]
    intro _ x y _; cases hx : x 0 <;> cases hy : y 0 <;> simp [f, g, hx, hy]
  have hmean : ∫ y, f y ∂Measure.pi (fairCoinPi 1) = 2 := by
    have hmap := (measurePreserving_eval (fairCoinPi 1) 0).map_eq
    calc
      ∫ y, g (y 0) ∂Measure.pi (fairCoinPi 1)
        = ∫ b, g b ∂Measure.map (fun y : Fin 1 → Bool ↦ y 0) (Measure.pi (fairCoinPi 1)) :=
            (integral_map (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite g).aestronglyMeasurable).symm
      _ = ∫ b, g b ∂fairCoinPi 1 0 := by rw [hmap]
      _ = 2 := by simp only [fairCoinPi, integral_bernoulliMeasure, smul_eq_mul, g]; norm_num
  have hset :
      {x : Fin 1 → Bool | (2 : ℝ) ≤ |f x - ∫ y, f y ∂Measure.pi (fairCoinPi 1)|} = Set.univ := by
    ext x; rw [Set.mem_ofPred_eq, hmean]; cases hx : x 0 <;> norm_num [f, g, hx]
  have hexp_lt : 2 * Real.exp (-8 : ℝ) < 1 := by
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    rw [Real.exp_neg]
    have hinv : (Real.exp 8)⁻¹ ≤ (1 / 9 : ℝ) := one_div (9 : ℝ) ▸ inv_anti₀ (by norm_num) h9
    linarith
  refine ⟨fairCoinPi 1, inferInstance, Set.univ, f, fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 7 / 8, 2,
    MeasurableSet.univ, Measurable.of_discrete, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hlip,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  have h1 : (Measure.pi (fairCoinPi 1)).real (Set.univ : Set (Fin 1 → Bool)) = 1 := probReal_univ
  have h0 : (Measure.pi (fairCoinPi 1)).real (Set.univ : Set (Fin 1 → Bool))ᶜ = 0 := by simp
  have hcalc : -(2 : ℝ) ^ 2 / (2 * ∑ _ : Fin 1, ((4 : ℝ) + 7 / 8 * (0 - 4)) ^ 2) = -8 := by
    simp; norm_num
  rw [hset, h1, h0, hcalc, zero_mul, add_zero]
  exact hexp_lt

end Witnesses

end Papers.arxiv_2310_03222
