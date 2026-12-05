module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Function Space $F(\mathbb{R},\mathbb{R})$", arXiv:2308.06297 (v1),
   https://arxiv.org/abs/2308.06297, DOI: https://doi.org/10.3390/math11173715. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2308_06297.Defs

import PaperLib.Analysis.SpecialFunctions.ThomaeFunction
import PaperLib.Analysis.SpecialFunctions.WeierstrassFunction
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.RatLemmas
import Papers.arxiv_2308_06297.CantorDirichlet
import Papers.arxiv_2308_06297.Partition
import Papers.arxiv_2308_06297.Preliminaries
import Papers.arxiv_2308_06297.SpecialFunctions
import Papers.arxiv_2308_06297.UncountableBlockCardinalities
import TauCeti.Analysis.SpecialFunctions.CantorFunction

/-!
# Cardinalities of the 28 Partition Blocks of $F(\mathbb{R}, \mathbb{R})$

This module formalizes Section 3.1 (Lemma 3.7 and Theorem 3.8) of `arXiv:2308.06297v1` under
standard Lean axioms:

1. **Lemma 3.7**: Splitting the 28 partition blocks into the 10
   uncountably discontinuous blocks $F_1(\mathbb{R}, \mathbb{R}) = \bigcup_{i=1}^{10} [f_i]$ and
   the 18 countably discontinuous blocks $F_2(\mathbb{R}, \mathbb{R}) = \bigcup_{i=11}^{28} [f_i]$,
   we have $\# F_1(\mathbb{R}, \mathbb{R}) = 2^{\mathfrak{c}}$ and
   $\# F_2(\mathbb{R}, \mathbb{R}) = \mathfrak{c}$.
2. **Theorem 3.8**: Each of the first 10 blocks ($1 \le i \le 10$) has
   cardinality $2^{\mathfrak{c}}$, while each of the remaining 18 blocks ($11 \le i \le 28$) has
   cardinality $\mathfrak{c}$.

## Main declarations

* `Papers.arxiv_2308_06297.largeBlocksUnion`, `Papers.arxiv_2308_06297.smallBlocksUnion`:
  the block unions $F_1(\mathbb{R}, \mathbb{R})$ (`i.val < 10`) and
  $F_2(\mathbb{R}, \mathbb{R})$ (`10 ≤ i.val`).
* `Papers.arxiv_2308_06297.card_smallBlocksUnion`,
  `Papers.arxiv_2308_06297.card_largeBlocksUnion`: Lemma 3.7(ii) and Lemma 3.7(i).
* `Papers.arxiv_2308_06297.card_funcBlock`: Theorem 3.8 giving `#(funcBlock i)` for all
  `i : Fin 28`.

## Source correspondence

* `main.tex` (`arXiv:2308.06297v1`):
  - `\label{card.blockunion}` (lines 299–310): `largeBlocksUnion`, `smallBlocksUnion`,
    `card_smallBlocksUnion`, `card_largeBlocksUnion`.
  - `\label{thm.blockcard}` (lines 314–329): `card_funcBlock`.

## Formalization Notes

None in Lemma 3.7 or Theorem 3.8; the constructive families in Theorem 3.8 use the repaired
periodic-complement Cantor–Dirichlet functions `cantorTentDirichletFun` and
`cantorCosDirichletFun` (see `README.md#formalization-notes`).
-/

public section

open Cardinal Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2308_06297

/-! ### Block unions $F_1(\mathbb{R}, \mathbb{R})$ and $F_2(\mathbb{R}, \mathbb{R})$ (Lemma 3.7) -/

/-- The union $F_1(\mathbb{R}, \mathbb{R}) = \bigcup_{i=1}^{10} [f_i]$ of the 10 blocks with
uncountable discontinuity set (`i.val < 10`). -/
def largeBlocksUnion : Set (ℝ → ℝ) :=
  ⋃ i ∈ {i : Fin 28 | i.val < 10}, funcBlock i

/-- The union $F_2(\mathbb{R}, \mathbb{R}) = \bigcup_{i=11}^{28} [f_i]$ of the 18 blocks with
countable discontinuity set (`10 ≤ i.val`). -/
def smallBlocksUnion : Set (ℝ → ℝ) :=
  ⋃ i ∈ {i : Fin 28 | 10 ≤ i.val}, funcBlock i

private lemma countable_continuitySet_compl_of_ge_ten {i : Fin 28} (hi : 10 ≤ i.val)
    {f : ℝ → ℝ} (hf : f ∈ funcBlock i) : (continuitySet f)ᶜ.Countable := by
  rw [mem_funcBlock_iff] at hf
  have hspec : (blockContSpec i).2 = .denumerable ∨
      (blockContSpec i).2 = .nonemptyFinite ∨ (blockContSpec i).2 = .empty := by
    fin_cases i <;> simp at hi <;> decide
  rcases hspec with h | h | h
  · exact ((cardClass_eq_denumerable_iff _).mp (hf.2.1.trans h)).1
  · exact ((cardClass_eq_nonemptyFinite_iff _).mp (hf.2.1.trans h)).2.countable
  · rw [(cardClass_eq_empty_iff _).mp (hf.2.1.trans h)]
    exact Set.countable_empty

private lemma card_countable_subsets_real_le : #{S : Set ℝ // S.Countable} ≤ 𝔠 := by
  let decode : Option (ℕ → ℝ) → Set ℝ
    | none => ∅
    | some g => Set.range g
  have hsurj : ∀ S : {S : Set ℝ // S.Countable}, ∃ o : Option (ℕ → ℝ), decode o = S.1 := by
    rintro ⟨S, hS⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨none, rfl⟩
    · obtain ⟨g, rfl⟩ := hS.exists_eq_range hne
      exact ⟨some g, rfl⟩
  choose encode hencode using hsurj
  have hinj : Function.Injective encode := by
    intro S₁ S₂ h
    exact Subtype.ext ((hencode S₁).symm.trans ((congrArg decode h).trans (hencode S₂)))
  calc #{S : Set ℝ // S.Countable}
    _ ≤ #(Option (ℕ → ℝ)) := Cardinal.mk_le_of_injective hinj
    _ = #(ℕ → ℝ) + 1 := Cardinal.mk_option
    _ = 𝔠 ^ ℵ₀ + 1 := by simp [Cardinal.mk_real]
    _ = 𝔠 + 1 := by rw [Cardinal.continuum_power_aleph0]
    _ = 𝔠 := Cardinal.add_one_of_aleph0_le Cardinal.aleph0_le_continuum

private lemma card_continuousOn_compl_le {S : Set ℝ} (hS : S.Countable) :
    #{f : ℝ → ℝ // ContinuousOn f Sᶜ} ≤ 𝔠 := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Sᶜ : Set ℝ)
  have hS_le : #S ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hS
  have hD_le : #D ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt
  let restrictPair : {f : ℝ → ℝ // ContinuousOn f Sᶜ} → (S → ℝ) × (D → ℝ) := fun f ↦
    (fun x : S ↦ f.1 x.1, fun d : D ↦ f.1 d.1.1)
  have hinj : Function.Injective restrictPair := by
    intro f₁ f₂ h
    ext x
    by_cases hx : x ∈ S
    · exact congr_fun (congrArg Prod.fst h) ⟨x, hx⟩
    · have hg1 : Continuous (Sᶜ.domRestrict f₁.1) :=
        continuousOn_iff_continuous_domRestrict.mp f₁.2
      have hg2 : Continuous (Sᶜ.domRestrict f₂.1) :=
        continuousOn_iff_continuous_domRestrict.mp f₂.2
      have heqD : EqOn (Sᶜ.domRestrict f₁.1) (Sᶜ.domRestrict f₂.1) D := fun d hd ↦
        congr_fun (congrArg Prod.snd h) ⟨d, hd⟩
      exact congr_fun (Continuous.ext_on hD_dense hg1 hg2 heqD) ⟨x, hx⟩
  have hS_arrow : #(S → ℝ) ≤ 𝔠 := by
    calc #(S → ℝ)
      _ = 𝔠 ^ #S := by simp [Cardinal.mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero hS_le
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  have hD_arrow : #(D → ℝ) ≤ 𝔠 := by
    calc #(D → ℝ)
      _ = 𝔠 ^ #D := by simp [Cardinal.mk_real]
      _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero hD_le
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  calc #{f : ℝ → ℝ // ContinuousOn f Sᶜ}
    _ ≤ #((S → ℝ) × (D → ℝ)) := Cardinal.mk_le_of_injective hinj
    _ = #(S → ℝ) * #(D → ℝ) := by simp [Cardinal.mk_prod]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' hS_arrow hD_arrow
    _ = 𝔠 := Cardinal.mul_eq_left Cardinal.aleph0_le_continuum le_rfl Cardinal.continuum_ne_zero

/-- Lemma 3.7(ii): the union $F_2(\mathbb{R}, \mathbb{R}) =
\bigcup_{i=11}^{28} [f_i]$ has cardinality $\mathfrak{c}$. -/
theorem card_smallBlocksUnion : #smallBlocksUnion = 𝔠 := by
  refine le_antisymm ?_ ?_
  · let embed : smallBlocksUnion →
        Σ S : {S : Set ℝ // S.Countable}, {f : ℝ → ℝ // ContinuousOn f S.1ᶜ} := fun f ↦
      have hf_ex : ∃ i : Fin 28, 10 ≤ i.val ∧ f.1 ∈ funcBlock i := by
        have hf2 := f.2
        simp only [smallBlocksUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hf2
        exact hf2
      let i := Classical.choose hf_ex
      have hi : 10 ≤ i.val ∧ f.1 ∈ funcBlock i := Classical.choose_spec hf_ex
      ⟨⟨(continuitySet f.1)ᶜ, countable_continuitySet_compl_of_ge_ten hi.1 hi.2⟩,
       ⟨f.1, by
         rw [compl_compl]
         exact fun x hx ↦ (mem_continuitySet_iff.mp hx).continuousWithinAt⟩⟩
    have hinj : Function.Injective embed := by
      intro f₁ f₂ h
      exact Subtype.ext (congrArg (fun p ↦ p.2.1) h)
    calc #smallBlocksUnion
      _ ≤ #(Σ S : {S : Set ℝ // S.Countable}, {f : ℝ → ℝ // ContinuousOn f S.1ᶜ}) :=
          Cardinal.mk_le_of_injective hinj
      _ = Cardinal.sum fun S : {S : Set ℝ // S.Countable} ↦
          #{f : ℝ → ℝ // ContinuousOn f S.1ᶜ} := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum fun _ : {S : Set ℝ // S.Countable} ↦ 𝔠 :=
          Cardinal.sum_le_sum _ _ fun S ↦ card_continuousOn_compl_le S.2
      _ = Cardinal.lift.{0} #{S : Set ℝ // S.Countable} * Cardinal.lift.{0} 𝔠 :=
          Cardinal.sum_const _ _
      _ = #{S : Set ℝ // S.Countable} * 𝔠 := by simp
      _ ≤ 𝔠 * 𝔠 := mul_le_mul' card_countable_subsets_real_le le_rfl
      _ = 𝔠 := Cardinal.mul_eq_left Cardinal.aleph0_le_continuum le_rfl Cardinal.continuum_ne_zero
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := fun c : ℝ ↦
      (⟨fun _ ↦ c, by
        simp only [smallBlocksUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨⟨27, by omega⟩, by decide,
          differentiable_mem_funcBlock_27 (differentiable_const c)⟩⟩ : smallBlocksUnion)) ?_
    intro a b h
    exact congr_fun (congrArg Subtype.val h) 0

/-- Lemma 3.7(i): the union $F_1(\mathbb{R}, \mathbb{R}) =
\bigcup_{i=1}^{10} [f_i]$ has cardinality $2^{\mathfrak{c}}$. -/
theorem card_largeBlocksUnion : #largeBlocksUnion = (2 : Cardinal) ^ 𝔠 := by
  refine le_antisymm ?_ ?_
  · rw [← card_realFuncSpace]
    exact Cardinal.mk_set_le largeBlocksUnion
  · have huniv : (Set.univ : Set (ℝ → ℝ)) ⊆ largeBlocksUnion ∪ smallBlocksUnion := by
      intro f _
      obtain ⟨i, hi, _⟩ := existsUnique_funcBlock f
      by_cases h10 : i.val < 10
      · left
        simp only [largeBlocksUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨i, h10, hi⟩
      · right
        simp only [smallBlocksUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        exact ⟨i, by omega, hi⟩
    have hsum : (2 : Cardinal) ^ 𝔠 ≤ #largeBlocksUnion + 𝔠 := by
      calc (2 : Cardinal) ^ 𝔠
        _ = #(Set.univ : Set (ℝ → ℝ)) := by rw [← card_realFuncSpace, Cardinal.mk_univ]
        _ ≤ #(largeBlocksUnion ∪ smallBlocksUnion : Set (ℝ → ℝ)) :=
            Cardinal.mk_le_mk_of_subset huniv
        _ ≤ #largeBlocksUnion + #smallBlocksUnion := Cardinal.mk_union_le _ _
        _ = #largeBlocksUnion + 𝔠 := by rw [card_smallBlocksUnion]
    by_contra hlt
    push Not at hlt
    have hinf : ℵ₀ ≤ (2 : Cardinal) ^ 𝔠 :=
      Cardinal.aleph0_le_continuum.trans (Cardinal.cantor 𝔠).le
    have hlt' := Cardinal.add_lt_of_lt hinf hlt (Cardinal.cantor 𝔠)
    exact not_lt_of_ge hsum hlt'

/-! ### Cardinalities of Individual Blocks (Theorem 3.8) -/

private lemma cardClass_uncountable_of_superset {A B : Set ℝ} (hsub : A ⊆ B)
    (hA : cardClass A = .uncountable) : cardClass B = .uncountable := by
  rw [cardClass_eq_uncountable_iff] at hA ⊢; exact fun hB ↦ hA (hB.mono hsub)

private lemma cardClass_compl_of_countable {A : Set ℝ} (hA : A.Countable) :
    cardClass Aᶜ = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hAc
  have huniv : (A ∪ Aᶜ).Countable := hA.union hAc
  rw [Set.union_compl_self] at huniv; exact Set.not_countable_univ huniv

private lemma cardClass_uncountable_of_Ioo {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hsub : Set.Ioo a b ⊆ S) : cardClass S = .uncountable := by
  rw [cardClass_eq_uncountable_iff]; intro hcnt
  have hle : #S ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
  have hlt : 𝔠 ≤ #S := Cardinal.mk_Ioo_real hab ▸ Cardinal.mk_le_mk_of_subset hsub
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (hlt.trans hle)

private lemma cardClass_empty : cardClass (∅ : Set ℝ) = .empty :=
  (cardClass_eq_empty_iff _).mpr rfl

private lemma cardClass_univ : cardClass (Set.univ : Set ℝ) = .uncountable :=
  (cardClass_eq_uncountable_iff _).mpr Set.not_countable_univ

private lemma cardClass_singleton (a : ℝ) : cardClass ({a} : Set ℝ) = .nonemptyFinite :=
  (cardClass_eq_nonemptyFinite_iff _).mpr ⟨Set.singleton_nonempty a, Set.finite_singleton a⟩

private lemma cardClass_singleton_compl (a : ℝ) : cardClass ({a} : Set ℝ)ᶜ = .uncountable :=
  cardClass_compl_of_countable (Set.finite_singleton a).countable

private lemma cardClass_range_int : cardClass (Set.range (Int.cast : ℤ → ℝ)) = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨Set.countable_range _, Set.infinite_range_of_injective Int.cast_injective⟩

private lemma cardClass_range_int_compl :
    cardClass (Set.range (Int.cast : ℤ → ℝ))ᶜ = .uncountable :=
  cardClass_compl_of_countable (Set.countable_range _)

private lemma cardClass_range_rat : cardClass (Set.range ((↑) : ℚ → ℝ)) = .denumerable :=
  (cardClass_eq_denumerable_iff _).mpr
    ⟨Set.countable_range _, Set.infinite_range_of_injective Rat.cast_injective⟩

private lemma cardClass_range_rat_compl :
    cardClass (Set.range ((↑) : ℚ → ℝ))ᶜ = .uncountable :=
  cardClass_compl_of_countable (Set.countable_range _)

private lemma continuitySet_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    continuitySet (fun x ↦ c * f x) = continuitySet f := by
  ext x; simp only [mem_continuitySet_iff]
  refine ⟨fun hcf ↦ ?_, fun hf ↦ hf.const_smul c⟩
  have h1 : ContinuousAt (fun t ↦ c⁻¹ • (c * f t)) x := hcf.const_smul c⁻¹
  have heq : (fun t ↦ c⁻¹ • (c * f t)) = f := by
    ext t; simp [smul_eq_mul, inv_mul_cancel_left₀ hc]
  rwa [heq] at h1

private lemma differentiabilitySet_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    differentiabilitySet (fun x ↦ c * f x) = differentiabilitySet f := by
  ext x; simp only [mem_differentiabilitySet_iff]
  refine ⟨fun hdf ↦ ?_, fun hf ↦ hf.const_smul c⟩
  have h1 : DifferentiableAt ℝ (fun t ↦ c⁻¹ • (c * f t)) x := hdf.const_smul c⁻¹
  have heq : (fun t ↦ c⁻¹ • (c * f t)) = f := by
    ext t; simp [smul_eq_mul, inv_mul_cancel_left₀ hc]
  rwa [heq] at h1

private lemma const_mul_mem_funcBlock {i : Fin 28} {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ}
    (hf : f ∈ funcBlock i) : (fun x ↦ c * f x) ∈ funcBlock i := by
  rw [mem_funcBlock_iff] at hf ⊢
  rw [continuitySet_const_mul hc, differentiabilitySet_const_mul hc]; exact hf

private lemma card_pos_real : #{c : ℝ // 0 < c} = 𝔠 := by
  refine le_antisymm (Cardinal.mk_real ▸ Cardinal.mk_subtype_le _) ?_
  rw [← Cardinal.mk_Ioo_real zero_lt_one]
  refine Cardinal.mk_le_of_injective
    (f := fun x : Set.Ioo (0 : ℝ) 1 ↦ (⟨x.1, x.2.1⟩ : {c : ℝ // 0 < c})) ?_
  intro x y h; exact Subtype.ext (Subtype.mk.inj h)

private lemma card_funcBlock_ge_continuum_of_exists_ne_zero {i : Fin 28} {f₀ : ℝ → ℝ}
    (hf₀ : f₀ ∈ funcBlock i) (hne : ∃ x₀ : ℝ, f₀ x₀ ≠ 0) : 𝔠 ≤ #(funcBlock i) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [← card_pos_real]
  refine Cardinal.mk_le_of_injective (f := fun c : {c : ℝ // 0 < c} ↦
    (⟨fun x ↦ c.1 * f₀ x, const_mul_mem_funcBlock c.2.ne' hf₀⟩ : funcBlock i)) ?_
  intro c₁ c₂ h
  exact Subtype.ext (mul_right_cancel₀ hx₀ (congr_fun (congrArg Subtype.val h) x₀))

private lemma continuitySet_add_continuous {g f : ℝ → ℝ} (hg : Continuous g) :
    continuitySet (fun x ↦ g x + f x) = continuitySet f := by
  ext x; simp only [mem_continuitySet_iff]
  refine ⟨fun hsum ↦ ?_, fun hf ↦ hg.continuousAt.add hf⟩
  exact (hsum.sub hg.continuousAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (add_sub_cancel_left (g y) (f y)).symm)

private lemma hasDerivAt_zero_mul_of_bdd {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasDerivAt f 0 x) (hf0 : f x = 0)
    (hbdd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x, |g y| ≤ M) :
    DifferentiableAt ℝ (fun y ↦ f y * g y) x := by
  obtain ⟨M, hM, hgb⟩ := hbdd
  have hsl := hasDerivAt_iff_tendsto_slope.mp hf
  suffices HasDerivAt (fun y ↦ f y * g y) 0 x from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl (ε / M) (div_pos hε hM)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hgb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hyne hy ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, slope_def_field, hf0, zero_mul, sub_zero, abs_div, abs_mul]
  have h1 : |f y| / |y - x| < ε / M := by
    simpa [Real.dist_eq, slope_def_field, hf0, abs_div] using
      hb₁ hyne (lt_of_lt_of_le hy (min_le_left _ _))
  calc |f y| * |g y| / |y - x| = (|f y| / |y - x|) * |g y| := by ring
    _ ≤ (|f y| / |y - x|) * M :=
        mul_le_mul_of_nonneg_left (hb₂ (lt_of_lt_of_le hy (min_le_right _ _))) (by positivity)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right h1 hM
    _ = ε := div_mul_cancel₀ ε hM.ne'

private lemma abs_weierstrassFun_le (x : ℝ) : |weierstrassFun x| ≤ 3 / 2 := by
  have h := Real.abs_weierstrassCosineSeries_le (a := 1 / 3) (b := 21) (by norm_num) (by norm_num) x
  norm_num at h; simpa [weierstrassFun_apply] using h

private lemma weierstrassFun_zero_eq : weierstrassFun 0 = 3 / 2 := by
  have h := Real.weierstrassCosineSeries_zero (a := 1 / 3) 21 (by norm_num)
  norm_num at h; simpa [weierstrassFun_apply] using h

private lemma sin_pi_mul_eq_zero_iff (x : ℝ) :
    Real.sin (Real.pi * x) = 0 ↔ x ∈ Set.range (Int.cast : ℤ → ℝ) := by
  rw [Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ Real.pi_pos.ne' (by linarith)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ mul_comm _ _⟩⟩

private lemma deriv_sin_pi_mul_int_ne_zero (k : ℤ) :
    deriv (fun y ↦ Real.sin (Real.pi * y)) (k : ℝ) ≠ 0 := by
  have hd : HasDerivAt (fun y ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)) (k : ℝ) :=
    (Real.hasDerivAt_sin (Real.pi * (k : ℝ))).comp (k : ℝ)
      ((hasDerivAt_id (k : ℝ)).const_mul Real.pi)
  rw [hd.deriv, mul_one, mul_comm Real.pi _, Real.cos_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero k (by norm_num)) Real.pi_pos.ne'

private lemma not_differentiableAt_abs_sin_pi (k : ℤ) :
    ¬ DifferentiableAt ℝ (fun x ↦ |Real.sin (Real.pi * x)|) (k : ℝ) := by
  intro hd_abs
  have hsl := hasDerivAt_iff_tendsto_slope.mp hd_abs.hasDerivAt
  have hsin_d : HasDerivAt (fun y ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)) (k : ℝ) :=
    (Real.hasDerivAt_sin (Real.pi * (k : ℝ))).comp (k : ℝ)
      ((hasDerivAt_id (k : ℝ)).const_mul Real.pi)
  have hsin0 : Real.sin (Real.pi * (k : ℝ)) = 0 := (sin_pi_mul_eq_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
  have hslope_abs : ∀ y : ℝ, y ≠ (k : ℝ) → slope (fun t ↦ |Real.sin (Real.pi * t)|) (k : ℝ) y =
      |slope (fun t ↦ Real.sin (Real.pi * t)) (k : ℝ) y| * if (k : ℝ) < y then 1 else -1 := by
    intro y hy
    rw [slope_def_field, slope_def_field, hsin0, abs_zero, sub_zero, sub_zero, abs_div]
    split_ifs with hky
    · rw [abs_of_pos (sub_pos.mpr hky), mul_one]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hky) hy)), div_neg]; ring
  have hR : Tendsto (slope (fun t ↦ |Real.sin (Real.pi * t)|) (k : ℝ))
      (𝓝[>] (k : ℝ)) (𝓝 |Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)|) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hsin_d).mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).norm.congr'
      (eventually_nhdsWithin_of_forall fun y (hy : (k : ℝ) < y) ↦ ?_)
    rw [hslope_abs y hy.ne', ite_eq_left_iff.mpr (fun h ↦ absurd hy h), mul_one, Real.norm_eq_abs]
  have hL : Tendsto (slope (fun t ↦ |Real.sin (Real.pi * t)|) (k : ℝ))
      (𝓝[<] (k : ℝ)) (𝓝 (-|Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)|)) := by
    refine (((hasDerivAt_iff_tendsto_slope.mp hsin_d).mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).norm.neg).congr'
      (eventually_nhdsWithin_of_forall fun y (hy : y < (k : ℝ)) ↦ ?_)
    rw [hslope_abs y hy.ne, ite_eq_right_iff.mpr (fun h ↦ absurd hy (not_lt.mpr h.le)),
      mul_neg_one, Real.norm_eq_abs]
  have heq_lim := (tendsto_nhds_unique (hsl.mono_left
    (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)) hL).symm.trans
    (tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)) hR)
  have hpos_abs : 0 < |Real.cos (Real.pi * (k : ℝ)) * (Real.pi * 1)| := by
    rw [mul_one, mul_comm Real.pi _, Real.cos_int_mul_pi]
    exact abs_pos.mpr (mul_ne_zero (zpow_ne_zero k (by norm_num)) Real.pi_pos.ne')
  linarith

private lemma pointJump_spec (a : ℝ) (ha : a ≠ 0) :
    continuitySet (fun x ↦ a * Set.indicator ({a} : Set ℝ) 1 x) = ({a} : Set ℝ)ᶜ ∧
    differentiabilitySet (fun x ↦ a * Set.indicator ({a} : Set ℝ) 1 x) = ({a} : Set ℝ)ᶜ := by
  have hnot_cont : ¬ ContinuousAt (fun x ↦ a * Set.indicator ({a} : Set ℝ) 1 x) a := by
    intro hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (|a| / 2) (half_pos (abs_pos.mpr ha))
    have hlt := hball (show dist (a + δ / 2) a < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hne : a + δ / 2 ≠ a := by linarith
    rw [Real.dist_eq, Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton a),
      Pi.one_apply, mul_zero, mul_one, zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr ha]
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_continuitySet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hxa : x = a
    · subst x; simp only [not_true_eq_false, iff_false]; exact hnot_cont
    · simp only [hxa, not_false_eq_true, iff_true]
      have hev : (fun y ↦ a * Set.indicator ({a} : Set ℝ) 1 y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxa] with y hy
        simp [Set.indicator_of_notMem hy]
      exact continuousAt_const.congr_of_eventuallyEq hev
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hxa : x = a
    · subst x; simp only [not_true_eq_false, iff_false]; exact fun hd ↦ hnot_cont hd.continuousAt
    · simp only [hxa, not_false_eq_true, iff_true]
      have hev : (fun y ↦ a * Set.indicator ({a} : Set ℝ) 1 y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxa] with y hy
        simp [Set.indicator_of_notMem hy]
      exact hev.differentiableAt_iff.mpr (differentiableAt_const 0)

private noncomputable def weierstrassJump (a : ℝ) (x : ℝ) : ℝ :=
  weierstrassFun x + a * Set.indicator ({a} : Set ℝ) 1 x

private lemma weierstrassJump_spec (a : ℝ) (ha : a ≠ 0) :
    continuitySet (weierstrassJump a) = ({a} : Set ℝ)ᶜ ∧
    differentiabilitySet (weierstrassJump a) = ∅ ∧
    ∀ x, |weierstrassJump a x| ≤ 3 / 2 + |a| := by
  obtain ⟨hc_j, hd_j⟩ := pointJump_spec a ha
  have hw_cont : Continuous weierstrassFun :=
    continuous_iff_continuousAt.mpr fun x ↦
      mem_continuitySet_iff.mp (continuitySet_weierstrassFun ▸ Set.mem_univ x)
  have hc : continuitySet (weierstrassJump a) = ({a} : Set ℝ)ᶜ :=
    (continuitySet_add_continuous hw_cont).trans hc_j
  have hd : differentiabilitySet (weierstrassJump a) = ∅ := by
    ext x; simp only [mem_differentiabilitySet_iff, Set.mem_empty_iff_false, iff_false]; intro hdx
    by_cases hxa : x = a
    · have hcx : x ∈ continuitySet (weierstrassJump a) := mem_continuitySet_iff.mpr hdx.continuousAt
      rw [hc] at hcx; exact hcx hxa
    · have hev : weierstrassJump a =ᶠ[𝓝 x] weierstrassFun := by
        filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxa] with y hy
        simp [weierstrassJump, Set.indicator_of_notMem hy]
      have hdw : x ∈ differentiabilitySet weierstrassFun :=
        mem_differentiabilitySet_iff.mpr (hev.differentiableAt_iff.mp hdx)
      rw [differentiabilitySet_weierstrassFun] at hdw; exact hdw
  refine ⟨hc, hd, fun x ↦ ?_⟩
  have hpi : |a * Set.indicator ({a} : Set ℝ) 1 x| ≤ |a| := by by_cases hx : x = a <;> simp [hx]
  exact (abs_add_le _ _).trans (add_le_add (abs_weierstrassFun_le x) hpi)

private lemma sqMul_spec {h g : ℝ → ℝ} {Z : Set ℝ}
    (hh : Differentiable ℝ h) (hZ : ∀ x, h x = 0 ↔ x ∈ Z)
    (hbdd : ∀ x₀, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |g y| ≤ M) :
    continuitySet (fun x ↦ h x ^ 2 * g x) = Z ∪ continuitySet g ∧
    differentiabilitySet (fun x ↦ h x ^ 2 * g x) = Z ∪ differentiabilitySet g := by
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_continuitySet_iff, Set.mem_union]
    by_cases hx : x ∈ Z
    · simp only [hx, true_or, iff_true]
      obtain ⟨M, hM, hgb⟩ := hbdd x
      rw [Metric.continuousAt_iff]; intro ε hε
      obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hh x).continuousAt
        (Real.sqrt (ε / M)) (Real.sqrt_pos.mpr (div_pos hε hM))
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hgb
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
      have hh0 : h x = 0 := (hZ x).mpr hx
      rw [Real.dist_eq, hh0, zero_pow two_ne_zero, zero_mul, sub_zero, abs_mul, abs_pow]
      have h1 : |h y| < Real.sqrt (ε / M) := by
        simpa [Real.dist_eq, hh0] using hb₁ (lt_of_lt_of_le hy (min_le_left _ _))
      have hsq : |h y| ^ 2 < ε / M := by
        calc |h y| ^ 2 < Real.sqrt (ε / M) ^ 2 := by nlinarith [abs_nonneg (h y)]
          _ = ε / M := Real.sq_sqrt (div_nonneg hε.le hM.le)
      calc |h y| ^ 2 * |g y| ≤ |h y| ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hb₂ (lt_of_lt_of_le hy (min_le_right _ _))) (sq_nonneg _)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hsq hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    · simp only [hx, false_or]
      have hne : h x ^ 2 ≠ 0 := pow_ne_zero 2 (mt (hZ x).mp hx)
      refine ⟨fun hmul ↦ ?_, fun hg ↦ ((hh x).continuousAt.pow 2).mul hg⟩
      have hev : (fun y ↦ (h y ^ 2 * g y) / h y ^ 2) =ᶠ[𝓝 x] g :=
        (((hh x).continuousAt.pow 2).eventually_ne hne).mono fun y hy ↦ mul_div_cancel_left₀ _ hy
      exact (hmul.div ((hh x).continuousAt.pow 2) hne).congr_of_eventuallyEq hev.symm
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_union]
    by_cases hx : x ∈ Z
    · simp only [hx, true_or, iff_true]
      have hh0 : h x = 0 := (hZ x).mpr hx
      have hder : HasDerivAt (fun y ↦ h y ^ 2) 0 x := by
        convert ((hh x).hasDerivAt).pow 2 using 1; simp [hh0]
      exact hasDerivAt_zero_mul_of_bdd hder (by simp [hh0]) (hbdd x)
    · simp only [hx, false_or]
      have hne : h x ^ 2 ≠ 0 := pow_ne_zero 2 (mt (hZ x).mp hx)
      refine ⟨fun hmul ↦ ?_, fun hg ↦ ((hh x).pow 2).mul hg⟩
      have hev : g =ᶠ[𝓝 x] fun y ↦ (h y ^ 2 * g y) / h y ^ 2 :=
        (((hh x).continuousAt.pow 2).eventually_ne hne).mono fun y hy ↦
          (mul_div_cancel_left₀ (g y) hy).symm
      exact hev.differentiableAt_iff.mpr (hmul.div ((hh x).pow 2) hne)

private lemma unitIndicatorMul_spec {g : ℝ → ℝ} (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0)
    (hdiff_empty : differentiabilitySet g ∩ Set.Ioo 0 1 = ∅) :
    continuitySet (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =
      ({(0 : ℝ), 1} ∪ ((continuitySet g)ᶜ ∩ Set.Ioo (0 : ℝ) 1))ᶜ ∧
    differentiabilitySet (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =
      (Set.Icc (0 : ℝ) 1)ᶜ := by
  have hnc0 : ¬ ContinuousAt (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) 0 := by
    intro hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (|g 0| / 2) (half_pos (abs_pos.mpr hg0))
    have hlt := hball (show dist (-δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]; linarith)
    have hnot : (-δ / 2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
    rw [Real.dist_eq, Set.indicator_of_notMem hnot,
      Set.indicator_of_mem (Set.left_mem_Icc.mpr zero_le_one), Pi.one_apply, mul_zero, mul_one,
      zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr hg0]
  have hnc1 : ¬ ContinuousAt (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) 1 := by
    intro hc
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (|g 1| / 2) (half_pos (abs_pos.mpr hg1))
    have hlt := hball (show dist (1 + δ / 2) 1 < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
    have hnot : (1 + δ / 2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.2]
    rw [Real.dist_eq, Set.indicator_of_notMem hnot,
      Set.indicator_of_mem (Set.right_mem_Icc.mpr zero_le_one), Pi.one_apply, mul_zero, mul_one,
      zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr hg1]
  refine ⟨?_, ?_⟩
  · ext x; simp only [mem_continuitySet_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioo]
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        simp [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.1)]
      exact ⟨fun _ h ↦ by rcases h with (rfl | rfl) | ⟨_, h0, _⟩ <;> linarith,
        fun _ ↦ continuousAt_const.congr_of_eventuallyEq hev⟩
    · exact ⟨fun hc ↦ absurd hc hnc0, fun h ↦ absurd (Or.inl (Or.inl rfl)) h⟩
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] g := by
          filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
          rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1.le, hy.2.le⟩), Pi.one_apply, mul_one]
        exact ⟨fun hcg h ↦ by rcases h with (rfl | rfl) | ⟨hnc, _, _⟩ <;>
            [linarith; linarith; exact hnc (hcg.congr_of_eventuallyEq hev.symm)],
          fun h ↦ by
            by_contra hnc
            exact h (Or.inr ⟨fun hcg ↦ hnc (hcg.congr_of_eventuallyEq hev), hx0, hx1⟩)⟩
      · exact ⟨fun hc ↦ absurd hc hnc1, fun h ↦ absurd (Or.inl (Or.inr rfl)) h⟩
      · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [Ioi_mem_nhds hx1] with y hy
          simp [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.2)]
        exact ⟨fun _ h ↦ by rcases h with (rfl | rfl) | ⟨_, _, h1⟩ <;> linarith,
          fun _ ↦ continuousAt_const.congr_of_eventuallyEq hev⟩
  · ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff, Set.mem_Icc]
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        simp [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.1)]
      rw [hev.differentiableAt_iff]
      exact ⟨fun _ h ↦ by linarith [h.1], fun _ ↦ differentiableAt_const 0⟩
    · exact ⟨fun hd ↦ absurd hd.continuousAt hnc0, fun h ↦ absurd ⟨le_rfl, zero_le_one⟩ h⟩
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] g := by
          filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
          rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1.le, hy.2.le⟩), Pi.one_apply, mul_one]
        rw [hev.differentiableAt_iff]
        exact ⟨fun hdx ↦ absurd (hdiff_empty ▸
            (⟨mem_differentiabilitySet_iff.mpr hdx, hx0, hx1⟩ :
              x ∈ differentiabilitySet g ∩ Set.Ioo 0 1)) (Set.notMem_empty x),
          fun h ↦ absurd ⟨hx0.le, hx1.le⟩ h⟩
      · exact ⟨fun hd ↦ absurd hd.continuousAt hnc1, fun h ↦ absurd ⟨zero_le_one, le_rfl⟩ h⟩
      · have hev : (fun y ↦ g y * Set.indicator (Set.Icc (0 : ℝ) 1) 1 y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [Ioi_mem_nhds hx1] with y hy
          simp [Set.indicator_of_notMem (fun h : y ∈ Set.Icc (0 : ℝ) 1 ↦ not_le_of_gt hy h.2)]
        rw [hev.differentiableAt_iff]
        exact ⟨fun _ h ↦ by linarith [h.2], fun _ ↦ differentiableAt_const 0⟩

private noncomputable def piInfSum (x : ℝ) : ℝ :=
  ∑' m : ℕ, (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 x

private lemma piPow_strictMono : StrictMono (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)) := fun a b hab ↦
  pow_lt_pow_right₀ (lt_trans (by norm_num) Real.pi_gt_three) (by omega)

private lemma piInfSum_eventuallyEq_zero {x : ℝ}
    (hx : x ∉ Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))) : piInfSum =ᶠ[𝓝 x] 0 := by
  have h1 : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  rcases le_or_gt x 1 with hx1 | hx1
  · filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hx1 h1)] with y hy
    have hz : ∀ m : ℕ, (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 y = 0 :=
      fun m ↦ by
        have hle : (Real.pi : ℝ) ≤ (Real.pi : ℝ) ^ (m + 1) := by
          simpa using pow_le_pow_right₀ h1.le (Nat.le_add_left 1 m)
        have hne : y ≠ (Real.pi : ℝ) ^ (m + 1) := by linarith [hy.out]
        simp [hne]
    dsimp only [piInfSum]; simp only [hz, tsum_zero, Pi.zero_apply]
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (x + 1) h1
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))
    have hxS : x ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_range]; rintro ⟨m, _, rfl⟩; exact hx ⟨m, rfl⟩
    filter_upwards [(S.finite_toSet.isClosed.isOpen_compl.inter isOpen_Iio).mem_nhds
      ⟨hxS, lt_add_one x⟩] with y ⟨hyS, hyx1⟩
    have hz : ∀ m : ℕ, (Real.pi : ℝ) ^ (m + 1) * Set.indicator {(Real.pi : ℝ) ^ (m + 1)} 1 y = 0 :=
      fun m ↦ by
        have hne : y ≠ (Real.pi : ℝ) ^ (m + 1) := by
          rintro rfl
          by_cases hm : m < N + 1
          · exact hyS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
          · have hle : (Real.pi : ℝ) ^ N ≤ (Real.pi : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ h1.le (by omega)
            linarith [hyx1.out]
        simp [hne]
    dsimp only [piInfSum]; simp only [hz, tsum_zero, Pi.zero_apply]

private lemma not_continuousAt_piInfSum {x : ℝ}
    (hx : x ∈ Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))) : ¬ ContinuousAt piInfSum x := by
  rcases hx with ⟨m₀, rfl⟩; intro hc
  have hval : piInfSum ((Real.pi : ℝ) ^ (m₀ + 1)) = (Real.pi : ℝ) ^ (m₀ + 1) := by
    dsimp only [piInfSum]; rw [tsum_eq_single m₀]; · simp
    · intro m hm
      have hne : (Real.pi : ℝ) ^ (m₀ + 1) ≠ (Real.pi : ℝ) ^ (m + 1) :=
        piPow_strictMono.injective.ne hm.symm
      simp [hne]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let y : ℝ := (Real.pi : ℝ) ^ (m₀ + 1) - min (δ / 2) 1
  have h1 : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hy_not : y ∉ Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)) := by
    rintro ⟨m, hm⟩
    have hpos_min : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) zero_lt_one
    rcases lt_trichotomy m m₀ with hlt | rfl | hgt
    · have hstep : (Real.pi : ℝ) ^ (m + 1) * 3 ≤ (Real.pi : ℝ) ^ (m₀ + 1) :=
        calc (Real.pi : ℝ) ^ (m + 1) * 3
          _ ≤ (Real.pi : ℝ) ^ (m + 1) * Real.pi :=
              mul_le_mul_of_nonneg_left Real.pi_gt_three.le (by positivity)
          _ = (Real.pi : ℝ) ^ (m + 2) := by ring
          _ ≤ (Real.pi : ℝ) ^ (m₀ + 1) := pow_le_pow_right₀ h1.le (by omega)
      have hge1 : (1 : ℝ) ≤ (Real.pi : ℝ) ^ (m + 1) := one_le_pow₀ h1.le
      linarith [min_le_right (δ / 2) 1]
    · linarith
    · linarith [piPow_strictMono hgt]
  have hy0 : piInfSum y = 0 := (piInfSum_eventuallyEq_zero hy_not).eq_of_nhds
  have hlt := hball (show dist y ((Real.pi : ℝ) ^ (m₀ + 1)) < δ by
    rw [Real.dist_eq, show y - (Real.pi : ℝ) ^ (m₀ + 1) = -min (δ / 2) 1 by simp [y],
      abs_neg, abs_of_pos (lt_min (half_pos hδ) zero_lt_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
  rw [Real.dist_eq, hy0, hval, zero_sub, abs_neg, abs_of_pos (pow_pos Real.pi_pos _)] at hlt
  have hge3 : (3 : ℝ) ≤ (Real.pi : ℝ) ^ (m₀ + 1) :=
    le_trans Real.pi_gt_three.le (by simpa using pow_le_pow_right₀ h1.le (Nat.le_add_left 1 m₀))
  linarith

private lemma weierstrassFun_one_sixth_pos : 0 < weierstrassFun (1 / 6) := by
  rw [weierstrassFun_apply, Real.weierstrassCosineSeries_def]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n * Real.cos (21 ^ n * Real.pi * (1 / 6))) :=
    hgeom.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  rw [hsum.tsum_eq_zero_add]; simp only [pow_zero, one_mul]
  have hcos0 : Real.cos (Real.pi * (1 / 6)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hsqrt : 1 < Real.sqrt 3 := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 3)
  have htail_summable : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1) *
      Real.cos (21 ^ (n + 1) * Real.pi * (1 / 6))) := (summable_nat_add_iff 1).mpr hsum
  have htail_ge : -(1 / 2 : ℝ) ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) *
      Real.cos (21 ^ (n + 1) * Real.pi * (1 / 6)) := by
    have hgeom1 : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hgeom
    have hle_norm : ‖∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) *
        Real.cos (21 ^ (n + 1) * Real.pi * (1 / 6))‖ ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) :=
      (norm_tsum_le_tsum_norm htail_summable.norm).trans
        (htail_summable.norm.tsum_le_tsum (fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) hgeom1)
    have htsum1 : (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) = 1 / 2 := by
      have h0 := hgeom.tsum_eq_zero_add
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h0; norm_num at h0; linarith
    rw [Real.norm_eq_abs, htsum1, abs_le] at hle_norm; exact hle_norm.1
  linarith

private lemma infinite_invNatGeTwo :
    (Set.range (fun n : ℕ ↦ ((1 / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ))).Infinite :=
  Set.infinite_range_of_injective fun a b h ↦ by
    have hq : (1 / ((a + 2 : ℕ) : ℚ)) = (1 / ((b + 2 : ℕ) : ℚ)) := Rat.cast_injective h
    have h1 := (div_eq_div_iff (by positivity) (by positivity)).mp hq
    simp only [one_mul] at h1
    exact Nat.add_right_cancel (Nat.cast_injective h1.symm)

private lemma card_funcBlock_of_ge_ten {i : Fin 28} (hi : 10 ≤ i.val) :
    #(funcBlock i) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · rw [← card_smallBlocksUnion]
    refine Cardinal.mk_le_mk_of_subset fun f hf ↦ ?_
    simp only [smallBlocksUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨i, hi, hf⟩
  · have hirr_eq : {x : ℝ | Irrational x} = (Set.range ((↑) : ℚ → ℝ))ᶜ := by
      ext x; simp [Irrational]
    have hIoi1 := cardClass_uncountable_of_Ioo (S := Set.Ioi (1 : ℝ)) (by norm_num : (1 : ℝ) < 2)
      (fun _ (hx : _ ∈ Set.Ioo (1 : ℝ) 2) ↦ hx.1)
    have hIcc01 := cardClass_uncountable_of_Ioo zero_lt_one Set.Ioo_subset_Icc_self
    have hpi_not_int : Real.pi ∉ Set.range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k, hk⟩; exact irrational_pi ⟨(k : ℚ), by simpa using hk⟩
    have hpi_ne1 : Real.pi ≠ 1 := by linarith [Real.pi_gt_three]
    have hth0 : thomaeFun 0 ≠ 0 := by
      rw [thomaeFun_apply, ← Int.cast_zero, Real.thomaeFunction_int]; norm_num
    have hth1 : thomaeFun 1 ≠ 0 := by
      rw [thomaeFun_apply, ← Int.cast_one, Real.thomaeFunction_int]; norm_num
    have hthomae_bdd : ∀ x₀ : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |thomaeFun y| ≤ M := fun _ ↦
      ⟨1, zero_lt_one, Eventually.of_forall fun y ↦ by
        rw [thomaeFun_apply, abs_of_nonneg (Real.thomaeFunction_nonneg y)]
        exact Real.thomaeFunction_le_one y⟩
    obtain ⟨hc_wpi, hd_wpi, hbdd_wpi_pt⟩ := weierstrassJump_spec Real.pi Real.pi_pos.ne'
    have hwpi_bdd : ∀ x₀ : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |weierstrassJump Real.pi y| ≤ M :=
      fun _ ↦ ⟨3 / 2 + |Real.pi|, by positivity, Eventually.of_forall hbdd_wpi_pt⟩
    have hwpi0 : weierstrassJump Real.pi 0 ≠ 0 := by
      simp only [weierstrassJump,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr Real.pi_pos.ne)]
      rw [weierstrassFun_zero_eq]; norm_num
    have hw_bdd : ∀ x₀ : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 x₀, |weierstrassFun y| ≤ M := fun _ ↦
      ⟨2, by norm_num, Eventually.of_forall fun y ↦
        le_trans (abs_weierstrassFun_le y) (by norm_num)⟩
    have hw0 : weierstrassFun 0 ≠ 0 := by rw [weierstrassFun_zero_eq]; norm_num
    rcases i with ⟨iv, hiv⟩; dsimp only at hi; interval_cases iv
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := thomaeFun) ?_ ⟨0, hth0⟩
      rw [mem_funcBlock_iff, continuitySet_thomaeFun, differentiabilitySet_thomaeFun,
        hirr_eq, compl_compl, Set.compl_empty]
      exact ⟨cardClass_range_rat_compl, cardClass_range_rat, cardClass_empty, cardClass_univ⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := fun x ↦ (x - 1) ^ 2 * thomaeFun x)
        ?_ ⟨0, by simpa using hth0⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y : ℝ ↦ y - 1) (Z := {(1 : ℝ)}) (by fun_prop)
        (fun x ↦ by simp [sub_eq_zero]) hthomae_bdd
      rw [mem_funcBlock_iff, hc, hd, continuitySet_thomaeFun, differentiabilitySet_thomaeFun,
        Set.union_empty, hirr_eq, Set.compl_union, compl_compl, Set.inter_comm, ← Set.sdiff_eq]
      refine ⟨cardClass_uncountable_of_superset Set.subset_union_right cardClass_range_rat_compl,
        ?_, cardClass_singleton 1, cardClass_singleton_compl 1⟩
      refine (cardClass_eq_denumerable_iff _).mpr ⟨(Set.countable_range _).mono Set.sdiff_subset,
        Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (((n + 2 : ℕ) : ℚ) : ℝ))
          (fun a b h ↦ by
            have hq : ((a + 2 : ℕ) : ℚ) = (b + 2 : ℕ) := Rat.cast_injective h
            exact Nat.add_right_cancel (Nat.cast_injective hq))
          (fun n ↦ ⟨⟨(n + 2 : ℕ), rfl⟩, fun h1 ↦ by
            have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
            linarith [show ((n + 2 : ℕ) : ℝ) = 1 from h1]⟩)⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ Real.sin (Real.pi * x) ^ 2 * thomaeFun x) ?_ ⟨1 / 2, by
          have hq : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
          refine mul_ne_zero (pow_ne_zero 2 ?_) ?_
          · rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
          · rw [thomaeFun_apply, ← hq, Real.thomaeFunction_rat]; positivity⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y ↦ Real.sin (Real.pi * y)) (by fun_prop)
        sin_pi_mul_eq_zero_iff hthomae_bdd
      rw [mem_funcBlock_iff, hc, hd, continuitySet_thomaeFun, differentiabilitySet_thomaeFun,
        Set.union_empty, hirr_eq, Set.compl_union, compl_compl, Set.inter_comm, ← Set.sdiff_eq]
      refine ⟨cardClass_uncountable_of_superset Set.subset_union_right cardClass_range_rat_compl,
        ?_, cardClass_range_int, cardClass_range_int_compl⟩
      refine (cardClass_eq_denumerable_iff _).mpr ⟨(Set.countable_range _).mono Set.sdiff_subset,
        infinite_invNatGeTwo.mono ?_⟩
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨1 / ((n + 2 : ℕ) : ℚ), rfl⟩, ?_⟩
      rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < ((1 / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) := by push_cast; positivity
      have hlt1 : ((1 / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) < 1 := by
        push_cast; rw [div_lt_one (by positivity)]
        have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
      have hm_gt : (0 : ℤ) < m := Int.cast_pos.mp (by rw [hm]; exact hpos)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
      linarith [show (m : ℝ) = ((1 / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) from hm]
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ thomaeFun x * Set.indicator (Set.Icc (0 : ℝ) 1) 1 x) ?_
        ⟨0, by simpa using hth0⟩
      obtain ⟨hc, hd⟩ := unitIndicatorMul_spec hth0 hth1 (by
        rw [differentiabilitySet_thomaeFun, Set.empty_inter])
      have hset_eq : {(0 : ℝ), 1} ∪ ((continuitySet thomaeFun)ᶜ ∩ Set.Ioo (0 : ℝ) 1) =
          Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1 := by
        rw [continuitySet_thomaeFun, hirr_eq, compl_compl]; ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_Ioo, Set.mem_Icc]
        refine ⟨?_, ?_⟩
        · rintro ((rfl | rfl) | ⟨hq, hx0, hx1⟩)
          · exact ⟨⟨(0 : ℚ), by simp⟩, le_rfl, zero_le_one⟩
          · exact ⟨⟨(1 : ℚ), by simp⟩, zero_le_one, le_rfl⟩
          · exact ⟨hq, hx0.le, hx1.le⟩
        · rintro ⟨hq, hx0, hx1⟩
          rcases eq_or_lt_of_le hx0 with rfl | hx0'; · exact Or.inl (Or.inl rfl)
          · rcases eq_or_lt_of_le hx1 with rfl | hx1'; · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hq, hx0', hx1'⟩
      have hIoi_sub : Set.Ioi (1 : ℝ) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ :=
        fun x (hx : 1 < x) (h : x ∈ Set.Icc (0 : ℝ) 1) ↦ not_le_of_gt hx h.2
      rw [mem_funcBlock_iff, hc, hset_eq, hd, compl_compl, compl_compl]
      refine ⟨cardClass_compl_of_countable ((Set.countable_range _).mono Set.inter_subset_left), ?_,
        cardClass_uncountable_of_superset hIoi_sub hIoi1, hIcc01⟩
      refine (cardClass_eq_denumerable_iff _).mpr
        ⟨(Set.countable_range _).mono Set.inter_subset_left, infinite_invNatGeTwo.mono ?_⟩
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨1 / ((n + 2 : ℕ) : ℚ), rfl⟩, ⟨by push_cast; positivity, ?_⟩⟩
      push_cast; rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.ofNat_le_cast.mpr (by omega); linarith
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := piInfSum) ?_ ⟨Real.pi, by
        dsimp only [piInfSum]; rw [tsum_eq_single 0]
        · simp [Real.pi_pos.ne']
        · intro m hm
          have hne : Real.pi ≠ (Real.pi : ℝ) ^ (m + 1) := by
            simpa using piPow_strictMono.injective.ne hm.symm
          simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]⟩
      have hc : continuitySet piInfSum =
          (Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)))ᶜ := by
        ext x; simp only [mem_continuitySet_iff, Set.mem_compl_iff]
        by_cases hx : x ∈ Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))
        · simp [hx, not_continuousAt_piInfSum hx]
        · simp [hx, continuousAt_const.congr_of_eventuallyEq (piInfSum_eventuallyEq_zero hx)]
      have hd : differentiabilitySet piInfSum =
          (Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1)))ᶜ := by
        ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
        by_cases hx : x ∈ Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))
        · exact ⟨fun hdx ↦ absurd hdx.continuousAt (not_continuousAt_piInfSum hx),
            fun h ↦ absurd hx h⟩
        · simp [hx, (piInfSum_eventuallyEq_zero hx).differentiableAt_iff.mpr
            (differentiableAt_const 0)]
      have hrange_den :
          cardClass (Set.range (fun m : ℕ ↦ (Real.pi : ℝ) ^ (m + 1))) = .denumerable :=
        (cardClass_eq_denumerable_iff _).mpr
          ⟨Set.countable_range _, Set.infinite_range_of_injective piPow_strictMono.injective⟩
      rw [mem_funcBlock_iff, hc, hd, compl_compl]
      exact ⟨cardClass_compl_of_countable (Set.countable_range _), hrange_den,
        cardClass_compl_of_countable (Set.countable_range _), hrange_den⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := weierstrassJump Real.pi)
        ?_ ⟨0, hwpi0⟩
      rw [mem_funcBlock_iff, hc_wpi, hd_wpi, compl_compl, Set.compl_empty]
      exact ⟨cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi,
        cardClass_empty, cardClass_univ⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ (x - 1) ^ 2 * weierstrassJump Real.pi x) ?_ ⟨0, by simp [hwpi0]⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y : ℝ ↦ y - 1) (Z := {(1 : ℝ)}) (by fun_prop)
        (fun x ↦ by simp [sub_eq_zero]) hwpi_bdd
      have hsub_wpi : ({(1 : ℝ)} : Set ℝ) ⊆ ({Real.pi} : Set ℝ)ᶜ :=
        fun x (hx : x = 1) (hpi : x = Real.pi) ↦ hpi_ne1 (hpi.symm.trans hx)
      rw [mem_funcBlock_iff, hc, hd, hc_wpi, hd_wpi, Set.union_empty,
        Set.union_eq_right.mpr hsub_wpi, compl_compl]
      exact ⟨cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi,
        cardClass_singleton 1, cardClass_singleton_compl 1⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ Real.sin (Real.pi * x) ^ 2 * weierstrassJump Real.pi x) ?_ ⟨Real.pi, by
          have hsin : Real.sin (Real.pi * Real.pi) ≠ 0 := by
            intro h; rcases (sin_pi_mul_eq_zero_iff Real.pi).mp h with ⟨k, hk⟩
            exact irrational_pi ⟨(k : ℚ), by simpa using hk⟩
          have hw : 0 < weierstrassJump Real.pi Real.pi := by
            dsimp only [weierstrassJump]
            rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
            linarith [(abs_le.mp (abs_weierstrassFun_le Real.pi)).1, Real.pi_gt_three]
          exact mul_ne_zero (pow_ne_zero 2 hsin) hw.ne'⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y ↦ Real.sin (Real.pi * y)) (by fun_prop)
        sin_pi_mul_eq_zero_iff hwpi_bdd
      have hsub_wpi : Set.range (Int.cast : ℤ → ℝ) ⊆ ({Real.pi} : Set ℝ)ᶜ :=
        fun x hx (hpi : x = Real.pi) ↦ hpi_not_int (hpi ▸ hx)
      rw [mem_funcBlock_iff, hc, hd, hc_wpi, hd_wpi, Set.union_empty,
        Set.union_eq_right.mpr hsub_wpi, compl_compl]
      exact ⟨cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi,
        cardClass_range_int, cardClass_range_int_compl⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ weierstrassJump Real.pi⁻¹ x * Set.indicator (Set.Icc (0 : ℝ) 1) 1 x) ?_
        ⟨0, by
          have hnot : (0 : ℝ) ∉ ({Real.pi⁻¹} : Set ℝ) :=
            Set.mem_singleton_iff.not.mpr (inv_ne_zero Real.pi_pos.ne').symm
          simp only [weierstrassJump, Set.indicator_of_notMem hnot,
            Set.indicator_of_mem (Set.left_mem_Icc.mpr zero_le_one), Pi.one_apply, mul_one]
          rw [weierstrassFun_zero_eq]; norm_num⟩
      have hpi_inv_Ioo : (Real.pi : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨inv_pos.mpr Real.pi_pos, inv_lt_one_of_one_lt₀ (lt_trans (by norm_num) Real.pi_gt_three)⟩
      obtain ⟨hc_wpinv, hd_wpinv, _⟩ := weierstrassJump_spec Real.pi⁻¹ (inv_ne_zero Real.pi_pos.ne')
      have h0 : weierstrassJump Real.pi⁻¹ 0 ≠ 0 := by
        dsimp only [weierstrassJump]
        rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hpi_inv_Ioo.1.ne),
          weierstrassFun_zero_eq]; norm_num
      have h1 : weierstrassJump Real.pi⁻¹ 1 ≠ 0 := by
        dsimp only [weierstrassJump]
        rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hpi_inv_Ioo.2.ne'),
          weierstrassFun_apply]
        have hw1 := Real.weierstrassCosineSeries_int (a := 1 / 3) (b := 21) (by norm_num)
          (by decide) 1
        norm_num at hw1; rw [hw1]; norm_num
      obtain ⟨hc, hd⟩ := unitIndicatorMul_spec h0 h1 (by rw [hd_wpinv, Set.empty_inter])
      have hset_eq : {(0 : ℝ), 1} ∪ ((continuitySet (weierstrassJump Real.pi⁻¹))ᶜ ∩
          Set.Ioo (0 : ℝ) 1) = {(0 : ℝ), 1, (Real.pi : ℝ)⁻¹} := by
        rw [hc_wpinv, compl_compl]; ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff]
        exact ⟨fun h ↦ by rcases h with (rfl | rfl) | ⟨rfl, _⟩ <;> simp,
          fun h ↦ by rcases h with rfl | rfl | rfl
                     · exact Or.inl (Or.inl rfl)
                     · exact Or.inl (Or.inr rfl)
                     · exact Or.inr ⟨rfl, hpi_inv_Ioo⟩⟩
      have h3_fin : cardClass ({(0 : ℝ), 1, (Real.pi : ℝ)⁻¹} : Set ℝ) = .nonemptyFinite :=
        (cardClass_eq_nonemptyFinite_iff _).mpr ⟨⟨0, Or.inl rfl⟩,
          Set.Finite.insert 0 (Set.Finite.insert 1 (Set.finite_singleton _))⟩
      have hIoi_sub : Set.Ioi (1 : ℝ) ⊆ (Set.Icc (0 : ℝ) 1)ᶜ :=
        fun x (hx : 1 < x) (h : x ∈ Set.Icc (0 : ℝ) 1) ↦ not_le_of_gt hx h.2
      rw [mem_funcBlock_iff, hc, hset_eq, hd, compl_compl, compl_compl]
      exact ⟨cardClass_compl_of_countable
          (Set.Finite.insert 0 (Set.Finite.insert 1 (Set.finite_singleton _))).countable, h3_fin,
        cardClass_uncountable_of_superset hIoi_sub hIoi1, hIcc01⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ |Real.sin (Real.pi * x)| + Real.pi * Set.indicator {(Real.pi : ℝ)} 1 x) ?_
        ⟨Real.pi, by
          simp only [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
          linarith [Real.pi_pos, abs_nonneg (Real.sin (Real.pi * Real.pi))]⟩
      obtain ⟨hc_j, _⟩ := pointJump_spec Real.pi Real.pi_pos.ne'
      have habs_cont : Continuous (fun y : ℝ ↦ |Real.sin (Real.pi * y)|) := by fun_prop
      have hc : continuitySet (fun x ↦ |Real.sin (Real.pi * x)| +
          Real.pi * Set.indicator {(Real.pi : ℝ)} 1 x) = ({(Real.pi : ℝ)} : Set ℝ)ᶜ :=
        (continuitySet_add_continuous habs_cont).trans hc_j
      have hd : differentiabilitySet
          (fun x ↦ |Real.sin (Real.pi * x)| + Real.pi * Set.indicator {(Real.pi : ℝ)} 1 x) =
          (Set.range (Int.cast : ℤ → ℝ) ∪ {(Real.pi : ℝ)})ᶜ := by
        ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff, Set.mem_union,
          Set.mem_singleton_iff]
        by_cases hxpi : x = Real.pi
        · subst x; simp only [or_true, not_true_eq_false, iff_false]; intro hdx
          have hcx : Real.pi ∈ continuitySet
              (fun y ↦ |Real.sin (Real.pi * y)| + Real.pi * Set.indicator {(Real.pi : ℝ)} 1 y) :=
            mem_continuitySet_iff.mpr hdx.continuousAt
          rw [hc] at hcx; exact hcx rfl
        · simp only [hxpi, or_false]
          have hev : (fun y ↦ |Real.sin (Real.pi * y)| +
              Real.pi * Set.indicator {(Real.pi : ℝ)} 1 y) =ᶠ[𝓝 x]
              fun y ↦ |Real.sin (Real.pi * y)| := by
            filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hxpi] with y hy
            simp [Set.indicator_of_notMem hy]
          rw [hev.differentiableAt_iff]
          by_cases hxint : x ∈ Set.range (Int.cast : ℤ → ℝ)
          · rcases hxint with ⟨k, rfl⟩; simp [not_differentiableAt_abs_sin_pi k]
          · simp only [hxint, not_false_eq_true, iff_true]
            exact ((Real.differentiable_sin.comp (differentiable_id.const_mul Real.pi)) x).abs
              (mt (sin_pi_mul_eq_zero_iff x).mp hxint)
      have hunion_den :
          cardClass (Set.range (Int.cast : ℤ → ℝ) ∪ {(Real.pi : ℝ)}) = .denumerable :=
        (cardClass_eq_denumerable_iff _).mpr
          ⟨(Set.countable_range _).union (Set.finite_singleton _).countable,
            (Set.infinite_range_of_injective Int.cast_injective).mono Set.subset_union_left⟩
      rw [mem_funcBlock_iff, hc, hd, compl_compl, compl_compl]
      exact ⟨cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi,
        cardClass_compl_of_countable
          ((Set.countable_range _).union (Set.finite_singleton _).countable), hunion_den⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ Real.pi * Set.indicator {(Real.pi : ℝ)} 1 x) ?_
        ⟨Real.pi, by simp [Real.pi_pos.ne']⟩
      obtain ⟨hc, hd⟩ := pointJump_spec Real.pi Real.pi_pos.ne'
      rw [mem_funcBlock_iff, hc, hd, compl_compl]
      exact ⟨cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi,
        cardClass_singleton_compl Real.pi, cardClass_singleton Real.pi⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := weierstrassFun) ?_ ⟨0, hw0⟩
      rw [mem_funcBlock_iff, continuitySet_weierstrassFun, differentiabilitySet_weierstrassFun,
        Set.compl_univ, Set.compl_empty]
      exact ⟨cardClass_univ, cardClass_empty, cardClass_empty, cardClass_univ⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ (x - 1) ^ 2 * weierstrassFun x) ?_ ⟨0, by simpa using hw0⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y : ℝ ↦ y - 1) (Z := {(1 : ℝ)}) (by fun_prop)
        (fun x ↦ by simp [sub_eq_zero]) hw_bdd
      rw [mem_funcBlock_iff, hc, hd, continuitySet_weierstrassFun,
        differentiabilitySet_weierstrassFun, Set.union_univ, Set.union_empty, Set.compl_univ]
      exact ⟨cardClass_univ, cardClass_empty, cardClass_singleton 1, cardClass_singleton_compl 1⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ Real.sin (Real.pi * x) ^ 2 * weierstrassFun x) ?_ ⟨1 / 6,
          mul_ne_zero (pow_ne_zero 2 (by
            rw [show Real.pi * (1 / 6) = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num))
            weierstrassFun_one_sixth_pos.ne'⟩
      obtain ⟨hc, hd⟩ := sqMul_spec (h := fun y ↦ Real.sin (Real.pi * y)) (by fun_prop)
        sin_pi_mul_eq_zero_iff hw_bdd
      rw [mem_funcBlock_iff, hc, hd, continuitySet_weierstrassFun,
        differentiabilitySet_weierstrassFun, Set.union_univ, Set.union_empty, Set.compl_univ]
      exact ⟨cardClass_univ, cardClass_empty, cardClass_range_int, cardClass_range_int_compl⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := cantorFun) ?_
        ⟨1, by simp [cantorFun_apply]⟩
      have hcantor_unc : cardClass cantorSet = .uncountable := by
        rw [cardClass_eq_uncountable_iff]; intro hcnt
        have hle : #cantorSet ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
        rw [card_cantorSet] at hle; exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
      have hcantor_compl_unc : cardClass cantorSetᶜ = .uncountable :=
        cardClass_uncountable_of_superset (A := Set.Ioi 1)
          (fun x (hx : 1 < x) (hc : x ∈ cantorSet) ↦
            not_le_of_gt hx (cantorSet_subset_unitInterval hc).2) hIoi1
      rw [mem_funcBlock_iff, continuitySet_cantorFun, differentiabilitySet_cantorFun,
        Set.compl_univ, compl_compl]
      exact ⟨cardClass_univ, cardClass_empty, hcantor_compl_unc, hcantor_unc⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero
        (f₀ := fun x ↦ |Real.sin (Real.pi * x)|) ?_
        ⟨1 / 2, by rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num⟩
      have habs_cont : Continuous (fun y : ℝ ↦ |Real.sin (Real.pi * y)|) := by fun_prop
      have hc : continuitySet (fun x ↦ |Real.sin (Real.pi * x)|) = Set.univ := by
        ext x; simp [mem_continuitySet_iff, habs_cont.continuousAt]
      have hd : differentiabilitySet (fun x ↦ |Real.sin (Real.pi * x)|) =
          (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff]
        by_cases hxint : x ∈ Set.range (Int.cast : ℤ → ℝ)
        · rcases hxint with ⟨k, rfl⟩; simp [not_differentiableAt_abs_sin_pi k]
        · simp only [hxint, not_false_eq_true, iff_true]
          exact ((Real.differentiable_sin.comp (differentiable_id.const_mul Real.pi)) x).abs
            (mt (sin_pi_mul_eq_zero_iff x).mp hxint)
      rw [mem_funcBlock_iff, hc, hd, Set.compl_univ, compl_compl]
      exact ⟨cardClass_univ, cardClass_empty, cardClass_range_int_compl, cardClass_range_int⟩
    · refine card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := fun x ↦ |x - 1|) ?_
        ⟨0, by norm_num⟩
      have habs_cont : Continuous (fun y : ℝ ↦ |y - 1|) := by fun_prop
      have hc : continuitySet (fun x ↦ |x - 1|) = Set.univ := by
        ext x; simp [mem_continuitySet_iff, habs_cont.continuousAt]
      have hd : differentiabilitySet (fun x ↦ |x - 1|) = ({(1 : ℝ)} : Set ℝ)ᶜ := by
        ext x; simp only [mem_differentiabilitySet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
        by_cases hx1 : x = 1
        · subst x; simp only [not_true_eq_false, iff_false]; intro hd1
          have hsl := hasDerivAt_iff_tendsto_slope.mp hd1.hasDerivAt
          have hR : Tendsto (slope (fun t : ℝ ↦ |t - 1|) 1) (𝓝[>] 1) (𝓝 1) :=
            tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y (hy : 1 < y) ↦ by
              rw [slope_def_field, sub_self, abs_zero, sub_zero, abs_of_pos (sub_pos.mpr hy),
                div_self (sub_ne_zero.mpr hy.ne')])
          have hL : Tendsto (slope (fun t : ℝ ↦ |t - 1|) 1) (𝓝[<] 1) (𝓝 (-1)) :=
            tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y (hy : y < 1) ↦ by
              rw [slope_def_field, sub_self, abs_zero, sub_zero, abs_of_neg (sub_neg.mpr hy),
                neg_div, div_self (sub_ne_zero.mpr hy.ne)])
          have heq_lim := (tendsto_nhds_unique (hsl.mono_left
            (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)) hL).symm.trans
            (tendsto_nhds_unique (hsl.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)) hR)
          linarith
        · simp only [hx1, not_false_eq_true, iff_true]
          exact (differentiableAt_id.sub_const (1 : ℝ)).abs (sub_ne_zero.mpr hx1)
      rw [mem_funcBlock_iff, hc, hd, Set.compl_univ, compl_compl]
      exact ⟨cardClass_univ, cardClass_empty, cardClass_singleton_compl 1, cardClass_singleton 1⟩
    · exact card_funcBlock_ge_continuum_of_exists_ne_zero (f₀ := id)
        (differentiable_mem_funcBlock_27 differentiable_id) ⟨1, one_ne_zero⟩


/-- Theorem 3.8: each of the first 10 partition blocks $[f_1], \dots,$
$[f_{10}]$ (`i.val < 10`) has cardinality $2^{\mathfrak{c}}$, while each of the remaining 18
blocks $[f_{11}], \dots, [f_{28}]$ (`10 ≤ i.val`) has cardinality $\mathfrak{c}$. -/
theorem card_funcBlock (i : Fin 28) :
    #(funcBlock i) = if i.val < 10 then (2 : Cardinal) ^ 𝔠 else 𝔠 := by
  split_ifs with h10
  · exact card_funcBlock_of_lt_ten h10
  · exact card_funcBlock_of_ge_ten (by omega)

end Papers.arxiv_2308_06297
