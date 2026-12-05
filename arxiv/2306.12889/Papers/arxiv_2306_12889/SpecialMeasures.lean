module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, Jaroslav Šupina, "Conditional aggregation-based Choquet integral on discrete
   space", arXiv:2306.12889, https://arxiv.org/abs/2306.12889. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12889.ComputationalFormulas

/-!
# Generalized Survival Function for Special Monotone Measures

This module formalizes closed-form computational formulas for the generalized survival function
`gsf` across five canonical families of monotone measures: the greatest monotone measure `μ̄`, the
weakest monotone measure `μ̲`, symmetric monotone measures, possibility measures (via
`ProbabilityTheory.possibilityMeasure`), and necessity measures.

## Main declarations

- `greatestMeasure`, `isMonotoneMeasure_greatestMeasure`, `gsf_greatestMeasure`: the greatest
  monotone measure and its closed form for `gsf`.
- `weakestMeasure`, `isMonotoneMeasure_weakestMeasure`, `gsf_weakestMeasure`: the weakest
  monotone measure and its closed form for `gsf`.
- `muCard`, `minCardAgg`, `gsf_symmetricMeasure`: cardinality-indexed measure and aggregation
  quantities and the symmetric-measure formula for `gsf`.
- `isMonotoneMeasure_possibilityMeasure`, `gsf_possibilityMeasure`: `gsf` for possibility
  measures built from `ProbabilityTheory.IsPossibilityContour`.
- `necessityMeasure`, `isMonotoneMeasure_necessityMeasure`, `gsf_necessityMeasure`: dual
  necessity measure and its closed form for `gsf`.

## Source correspondence

Formalizes Corollary 3.9, parts (i)–(v), of `arXiv:2306.12889`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Extremal Monotone Measures (`greatestMeasure` and `weakestMeasure`) -/

section ExtremalMeasures

private lemma isMonotoneMeasure_subset_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure Finset.univ μ) :
    IsMonotoneMeasure (complCollection ℰ) μ :=
  ⟨fun F _ ↦ hμ.nonneg (Finset.mem_univ F), hμ.map_empty,
    fun E _ F _ hEF ↦ hμ.mono (Finset.mem_univ E) (Finset.mem_univ F) hEF,
    fun _ ↦ hμ.univ_pos (Finset.mem_univ _)⟩

section GreatestBasic

variable {ι : Type*} [DecidableEq ι]

/-- The greatest monotone measure `μ̄`: `μ̄(∅) = 0` and `μ̄(F) = 1` for `F ≠ ∅`. -/
def greatestMeasure (F : Finset ι) : ℝ :=
  if F = ∅ then 0 else 1

/-- Definitional unfolding of `greatestMeasure`. -/
theorem greatestMeasure_def (F : Finset ι) :
    greatestMeasure F = if F = ∅ then 0 else 1 := rfl

/-- `greatestMeasure` vanishes on `∅`. -/
@[simp, grind =]
theorem greatestMeasure_empty : (greatestMeasure (ι := ι)) ∅ = 0 := by
  simp [greatestMeasure_def]

/-- `greatestMeasure` equals `1` on nonempty sets. -/
theorem greatestMeasure_of_nonempty {F : Finset ι} (hF : F.Nonempty) :
    greatestMeasure F = 1 := by
  simp [greatestMeasure_def, hF.ne_empty]

end GreatestBasic

section GreatestFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `greatestMeasure` is a monotone measure on `Finset.univ` whenever `ι` is nonempty. -/
theorem isMonotoneMeasure_greatestMeasure [Nonempty ι] :
    IsMonotoneMeasure Finset.univ (greatestMeasure (ι := ι)) := by
  refine ⟨fun F _ ↦ by rw [greatestMeasure_def]; split_ifs <;> norm_num, greatestMeasure_empty,
    fun E _ F _ hEF ↦ ?_, fun _ ↦ ?_⟩
  · by_cases hE : E = ∅ <;> by_cases hF : F = ∅
    · simp [greatestMeasure_def, hE, hF]
    · simp [greatestMeasure_def, hE, hF]
    · exact absurd (Finset.subset_empty.mp (hF ▸ hEF)) hE
    · simp [greatestMeasure_def, hE, hF]
  · rw [greatestMeasure_of_nonempty Finset.univ_nonempty]
    exact zero_lt_one

/-- On a nonempty finite index type, for `x ≥ 0` and `α ≥ 0`, `gsf ℰ A greatestMeasure x α` equals
the indicator of `[0, A Finset.univ x)` evaluated at `α`. -/
theorem gsf_greatestMeasure [Nonempty ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A greatestMeasure x α =
      (halfOpen 0 (A Finset.univ x : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
  by_cases hlt : α < A Finset.univ x
  · have hmem_iv : α ∈ halfOpen 0 (A Finset.univ x : WithTop ℝ) :=
      ⟨WithTop.coe_le_coe.mpr hα, WithTop.coe_lt_coe.mpr hlt⟩
    rw [Set.indicator_of_mem hmem_iv]
    refine le_antisymm ?_ ?_
    · simpa [greatestMeasure_of_nonempty Finset.univ_nonempty] using
        gsf_le_of_mem A greatestMeasure hℰ.empty_mem
          (show A ∅ x ≤ α by rw [hA.apply_empty hx]; exact hα)
    · rw [le_gsf_iff hℰ hA greatestMeasure hx hα]
      intro E _ hAE
      have hne : Eᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        have hEu : E = Finset.univ := by rw [← compl_compl E, hc, Finset.compl_empty]
        exact (not_le_of_gt hlt) (hEu ▸ hAE)
      rw [greatestMeasure_of_nonempty hne]
  · have hge : A Finset.univ x ≤ α := not_lt.mp hlt
    have hnot : α ∉ halfOpen 0 (A Finset.univ x : WithTop ℝ) := fun hm ↦
      (not_le_of_gt (WithTop.coe_lt_coe.mp hm.2)) hge
    rw [Set.indicator_of_notMem hnot]
    exact gsf_eq_zero_of_le hℰ hA
      (isMonotoneMeasure_subset_univ isMonotoneMeasure_greatestMeasure) hx hge

end GreatestFintype

section Weakest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weakest monotone measure `μ̲`: `μ̲([n]) = 1` and `μ̲(F) = 0` for `F ≠ [n]`. -/
def weakestMeasure (F : Finset ι) : ℝ :=
  if F = Finset.univ then 1 else 0

/-- Definitional unfolding of `weakestMeasure`. -/
theorem weakestMeasure_def (F : Finset ι) :
    weakestMeasure F = if F = Finset.univ then 1 else 0 := rfl

/-- `weakestMeasure` equals `1` on `Finset.univ`. -/
@[simp, grind =]
theorem weakestMeasure_univ : (weakestMeasure (ι := ι)) Finset.univ = 1 := by
  simp [weakestMeasure_def]

/-- `weakestMeasure` vanishes on any proper subset of `Finset.univ`. -/
theorem weakestMeasure_of_ne_univ {F : Finset ι} (hF : F ≠ Finset.univ) :
    weakestMeasure F = 0 := by
  simp [weakestMeasure_def, hF]

/-- `weakestMeasure` is a monotone measure on `Finset.univ` whenever `ι` is nonempty. -/
theorem isMonotoneMeasure_weakestMeasure [Nonempty ι] :
    IsMonotoneMeasure Finset.univ (weakestMeasure (ι := ι)) := by
  refine ⟨fun F _ ↦ by rw [weakestMeasure_def]; split_ifs <;> norm_num, ?_,
    fun E _ F _ hEF ↦ ?_, fun _ ↦ by simp⟩
  · exact weakestMeasure_of_ne_univ Finset.univ_nonempty.ne_empty.symm
  · rw [weakestMeasure_def, weakestMeasure_def]
    split_ifs with hE hF
    · rfl
    · exact absurd (Finset.eq_univ_of_forall fun x ↦ hEF (hE ▸ Finset.mem_univ x)) hF
    · exact zero_le_one
    · rfl

/-- On a nonempty finite index type, for `x ≥ 0` and `α ≥ 0`, `gsf ℰ A weakestMeasure x α` equals
the indicator of `[0, min_{E ∈ ℰ, E ≠ ∅} A E x)` evaluated at `α`. -/
theorem gsf_weakestMeasure [Nonempty ι] {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {α : ℝ} (hα : 0 ≤ α) :
    let m := (ℰ.filter Finset.Nonempty).inf'
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨hℰ.univ_mem, Finset.univ_nonempty⟩⟩
      fun E ↦ A E x
    gsf ℰ A weakestMeasure x α = (halfOpen 0 (m : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
  intro m
  by_cases hlt : α < m
  · have hmem_iv : α ∈ halfOpen 0 (m : WithTop ℝ) :=
      ⟨WithTop.coe_le_coe.mpr hα, WithTop.coe_lt_coe.mpr hlt⟩
    rw [Set.indicator_of_mem hmem_iv]
    refine le_antisymm ?_ ?_
    · simpa [weakestMeasure_univ] using gsf_le_of_mem A weakestMeasure hℰ.empty_mem
        (show A ∅ x ≤ α by rw [hA.apply_empty hx]; exact hα)
    · rw [le_gsf_iff hℰ hA weakestMeasure hx hα]
      intro E hE hAE
      have hEm : E = ∅ := by
        by_contra hne
        have hne' : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hm_le : m ≤ A E x := Finset.inf'_le (fun E ↦ A E x)
          (Finset.mem_filter.mpr ⟨hE, hne'⟩)
        exact (not_le_of_gt hlt) (hm_le.trans hAE)
      subst hEm
      simp [weakestMeasure_univ]
  · have hge : m ≤ α := not_lt.mp hlt
    have hnot : α ∉ halfOpen 0 (m : WithTop ℝ) := fun hm ↦
      (not_le_of_gt (WithTop.coe_lt_coe.mp hm.2)) hge
    rw [Set.indicator_of_notMem hnot]
    have hne : (ℰ.filter Finset.Nonempty).Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨hℰ.univ_mem, Finset.univ_nonempty⟩⟩
    obtain ⟨E₀, hE₀_mem, hE₀_eq⟩ := Finset.exists_mem_eq_inf' hne fun E ↦ A E x
    rw [Finset.mem_filter] at hE₀_mem
    have hA₀_le : A E₀ x ≤ α := by
      change m = A E₀ x at hE₀_eq
      exact hE₀_eq ▸ hge
    have hle := gsf_le_of_mem A weakestMeasure hE₀_mem.1 hA₀_le
    have hEc : E₀ᶜ ≠ Finset.univ := by
      intro hc
      have hE₀_empty : E₀ = ∅ := by rw [← compl_compl E₀, hc, Finset.compl_univ]
      exact hE₀_mem.2.ne_empty hE₀_empty
    rw [weakestMeasure_of_ne_univ hEc] at hle
    refine le_antisymm hle ?_
    exact (le_gsf_iff hℰ hA weakestMeasure hx hα).mpr fun E _ _ ↦
      isMonotoneMeasure_weakestMeasure.nonneg (Finset.mem_univ Eᶜ)

end Weakest

end ExtremalMeasures

/-! ### Symmetric Monotone Measures -/

section SymmetricMeasures

/-- Value `μ^i` of a symmetric measure on sets of cardinality `i`. -/
noncomputable def muCard {ι : Type*} (μ : Finset ι → ℝ) (i : ℕ) : ℝ :=
  sInf ((fun F : Finset ι ↦ μ F) '' {F : Finset ι | F.card = i})

/-- For a symmetric measure `μ`, `muCard μ F.card = μ F`. -/
theorem muCard_eq_apply {ι : Type*} {μ : Finset ι → ℝ} (hμ : IsSymmetricMeasure μ)
    (F : Finset ι) : muCard μ F.card = μ F := by
  have himg : ((fun G : Finset ι ↦ μ G) '' {G : Finset ι | G.card = F.card}) = {μ F} := by
    ext r
    simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨G, hG, hr⟩ ↦ hr.symm.trans (hμ G F hG), fun hr ↦ ⟨F, rfl, hr.symm⟩⟩
  rw [muCard, himg, csInf_singleton]

/-- Minimum value of `A(x | E)` over subsets `E` of cardinality `m` in `WithTop ℝ` (`⊤` when
`m > |ι|`). -/
noncomputable def minCardAgg {ι : Type*} [Fintype ι] (A : Finset ι → (ι → ℝ) → ℝ)
    (x : ι → ℝ) (m : ℕ) : WithTop ℝ :=
  ((Finset.univ.filter fun E : Finset ι ↦ E.card = m).image fun E ↦ A E x).min

/-- When `A` is set-monotone, `minCardAgg A x` is monotone in `m`. -/
theorem monotone_minCardAgg {ι : Type*} [Fintype ι] {A : Finset ι → (ι → ℝ) → ℝ}
    (hA : IsSetMonotoneFCA Finset.univ A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (minCardAgg A x) := by
  classical
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [minCardAgg, minCardAgg, Finset.le_min_iff]
  intro y hy
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_filter] at hF
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hFne
  let E := F.erase e
  have hE_card : E.card = m := by
    rw [Finset.card_erase_of_mem he, hF.2]
    omega
  have hle : minCardAgg A x m ≤ (A E x : WithTop ℝ) :=
    Finset.min_le (Finset.mem_image.mpr
      ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE_card⟩, rfl⟩)
  exact hle.trans (WithTop.coe_le_coe.mpr
    (hA.set_mono (Finset.mem_univ E) (Finset.mem_univ F) (Finset.erase_subset e F) hx))

/-- Closed-form step-function decomposition of `gsf Finset.univ A μ x α` for a set-monotone FCA
`A`, a symmetric monotone measure `μ` on `Finset.univ`, `x ≥ 0`, and `α ≥ 0`. -/
theorem gsf_symmetricMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsSetMonotoneFCA Finset.univ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure Finset.univ μ) (hμ_sym : IsSymmetricMeasure μ)
    {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e) {α : ℝ} (hα : 0 ≤ α) :
    let n := Fintype.card ι
    gsf Finset.univ A μ x α = ∑ i : Fin (n + 1), muCard μ i.1 *
      (halfOpen (minCardAgg A x (n - i.1)) (minCardAgg A x (n - i.1 + 1))).indicator
        (fun _ ↦ (1 : ℝ)) α := by
  intro n
  have hCollection : IsCollection (Finset.univ : Finset (Finset ι)) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  let b : ℕ → WithTop ℝ := fun t ↦ minCardAgg A x (n + 1 - t)
  have hb_anti : Antitone b := fun p q hpq ↦
    monotone_minCardAgg hA hx (Nat.sub_le_sub_left hpq (n + 1))
  have hb0 : b 0 = ⊤ := by
    simp only [b, Nat.sub_zero, minCardAgg]
    have hempty : (Finset.univ.filter fun E : Finset ι ↦ E.card = n + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro E _
      exact (Finset.card_le_univ E).trans_lt (Nat.lt_succ_self n) |>.ne
    simp [hempty]
  have hbm : b (n + 1) ≤ (α : WithTop ℝ) := by
    simp only [b, Nat.sub_self, minCardAgg]
    have hle : ((Finset.univ.filter fun E : Finset ι ↦ E.card = 0).image fun E ↦ A E x).min ≤
        (A ∅ x : WithTop ℝ) :=
      Finset.min_le (Finset.mem_image.mpr
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_empty⟩, rfl⟩)
    rw [hA.toIsFCA.apply_empty hx] at hle
    exact hle.trans (WithTop.coe_le_coe.mpr hα)
  have hu := existsUnique_mem_halfOpen_of_antitone hb_anti hb0 hbm
  have h_iv : ∀ i : Fin (n + 1),
      halfOpen (b (i.1 + 1)) (b i.1) =
        halfOpen (minCardAgg A x (n - i.1)) (minCardAgg A x (n - i.1 + 1)) := by
    intro i
    have h1 : n + 1 - (i.1 + 1) = n - i.1 := by omega
    have h2 : n + 1 - i.1 = n - i.1 + 1 := by omega
    simp only [b, h1, h2]
  simp only [h_iv] at hu
  refine eq_sum_indicator_of_existsUnique hu fun i hi ↦ ?_
  have hE_ne : (Finset.univ.filter fun E : Finset ι ↦ E.card = n - i.1).Nonempty := by
    have hle : n - i.1 ≤ (Finset.univ : Finset ι).card := by simp [n]
    obtain ⟨s, _, hs_card⟩ := Finset.exists_subset_card_eq hle
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_card⟩⟩
  let S := Finset.univ.filter fun E : Finset ι ↦ E.card = n - i.1
  have himg_ne : (S.image fun E ↦ A E x).Nonempty := hE_ne.image _
  obtain ⟨E₀, hE₀_mem, hE₀_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (S.image fun E ↦ A E x) himg_ne)
  rw [Finset.mem_filter] at hE₀_mem
  have hE₀_card : E₀ᶜ.card = i.1 := by
    rw [Finset.card_compl, hE₀_mem.2]
    have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
    change Fintype.card ι - (n - i.1) = i.1
    omega
  have hA₀_le : A E₀ x ≤ α := by
    have hmin_eq : minCardAgg A x (n - i.1) = (A E₀ x : WithTop ℝ) := by
      rw [minCardAgg, ← Finset.coe_min' himg_ne, hE₀_eq]
    exact WithTop.coe_le_coe.mp (hmin_eq ▸ hi.1)
  have hle_mu : gsf Finset.univ A μ x α ≤ muCard μ i.1 := by
    rw [← hE₀_card, muCard_eq_apply hμ_sym]
    exact gsf_le_of_mem A μ (Finset.mem_univ E₀) hA₀_le
  have hge_mu : muCard μ i.1 ≤ gsf Finset.univ A μ x α := by
    rw [le_gsf_iff hCollection hA.toIsFCA μ hx hα]
    intro E _ hAE
    have hcard_le : E.card ≤ n - i.1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hge_card : n - i.1 + 1 ≤ E.card := Nat.succ_le_of_lt hgt
      obtain ⟨E', hE'E, hE'_card⟩ := Finset.exists_subset_card_eq hge_card
      have hmin_le : minCardAgg A x (n - i.1 + 1) ≤ (A E' x : WithTop ℝ) :=
        Finset.min_le (Finset.mem_image.mpr
          ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'_card⟩, rfl⟩)
      have hE'le : A E' x ≤ A E x := hA.set_mono (Finset.mem_univ E') (Finset.mem_univ E) hE'E hx
      exact (lt_of_lt_of_le hi.2 (hmin_le.trans (WithTop.coe_le_coe.mpr (hE'le.trans hAE)))).false
    have hi_le_c : i.1 ≤ Eᶜ.card := by
      rw [Finset.card_compl]
      have : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
      change i.1 ≤ n - E.card
      omega
    rw [← hE₀_card, muCard_eq_apply hμ_sym]
    obtain ⟨F₀, hF₀E, hF₀_card⟩ := Finset.exists_subset_card_eq
      (show E₀ᶜ.card ≤ Eᶜ.card from hE₀_card.symm ▸ hi_le_c)
    rw [hμ_sym E₀ᶜ F₀ hF₀_card.symm]
    exact hμ.mono (Finset.mem_univ F₀) (Finset.mem_univ Eᶜ) hF₀E
  exact le_antisymm hle_mu hge_mu

end SymmetricMeasures

/-! ### Possibility and Necessity Measures -/

section PossibilityAndNecessity

/-- Possibility measure `ProbabilityTheory.possibilityMeasure π` evaluated on a `Finset ι` agrees
with the finite maximum `sup'`. -/
theorem possibilityMeasure_coe_finset {ι : Type*} {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) (F : Finset ι) :
    ProbabilityTheory.possibilityMeasure π (F : Set ι) =
      if h : F.Nonempty then F.sup' h π else 0 := by
  by_cases hF : F.Nonempty
  · simp only [hF, ↓reduceDIte, ProbabilityTheory.possibilityMeasure_def]
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le ?_ ((hπ.nonneg hF.choose).trans (Finset.le_sup' π hF.choose_spec))
      rintro _ ⟨e, he, rfl⟩
      exact Finset.le_sup' π he
    · obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' hF π
      rw [heq]
      exact le_csSup (hπ.bddAbove.mono (Set.image_subset_range π _)) (Set.mem_image_of_mem π he)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp

/-- Monotonicity of `ProbabilityTheory.possibilityMeasure π` as a monotone measure on
`Finset.univ`. -/
theorem isMonotoneMeasure_possibilityMeasure {ι : Type*} [Fintype ι] {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) :
    IsMonotoneMeasure Finset.univ
      (fun F : Finset ι ↦ ProbabilityTheory.possibilityMeasure π F) := by
  refine ⟨fun F _ ↦ ProbabilityTheory.possibilityMeasure_nonneg hπ.nonneg F, by simp,
    fun E _ F _ hEF ↦ ?_, fun _ ↦ ?_⟩
  · exact ProbabilityTheory.possibilityMeasure_mono hπ.nonneg (Finset.coe_subset.mpr hEF)
      (hπ.bddAbove.mono (Set.image_subset_range _ _))
  · dsimp only
    rw [Finset.coe_univ, ProbabilityTheory.possibilityMeasure_univ hπ]
    exact zero_lt_one

/-- Closed-form step-function decomposition of `gsf Finset.univ A μ x α` for a set-monotone FCA
`A`, the possibility measure of a contour `π` sorted by `σ`, `x ≥ 0`, and `α ≥ 0`. -/
theorem gsf_possibilityMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsSetMonotoneFCA Finset.univ A) {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) {α : ℝ} (hα : 0 ≤ α) :
    let n := Fintype.card ι
    let μ := fun F : Finset ι ↦ ProbabilityTheory.possibilityMeasure π F
    let πext : Fin (n + 1) → ℝ := fun i ↦ if h : 0 < i.1 then π (σ ⟨i.1 - 1, by omega⟩) else 0
    let aG : ℕ → WithTop ℝ := fun i ↦ if i = 0 then ⊤ else (A (tailSet σ (i - 1)) x : WithTop ℝ)
    gsf Finset.univ A μ x α = ∑ i : Fin (n + 1), πext i *
      (halfOpen (aG (i.1 + 1)) (aG i.1)).indicator (fun _ ↦ (1 : ℝ)) α := by
  intro n μ πext aG
  have hCollection : IsCollection (Finset.univ : Finset (Finset ι)) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have haG_anti : Antitone aG := by
    intro p q hpq
    by_cases hp0 : p = 0
    · subst hp0; simp [aG]
    · have hq0 : q ≠ 0 := by omega
      simp only [aG, hp0, hq0, ↓reduceIte, WithTop.coe_le_coe]
      exact hA.set_mono (Finset.mem_univ _) (Finset.mem_univ _) (antitone_tailSet σ (by omega)) hx
  have haG0 : aG 0 = ⊤ := by simp [aG]
  have haGm : aG (n + 1) ≤ (α : WithTop ℝ) := by
    simp only [aG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      WithTop.coe_le_coe]
    rw [tailSet_of_ge σ (le_refl n), hA.toIsFCA.apply_empty hx]
    exact hα
  have hu := existsUnique_mem_halfOpen_of_antitone haG_anti haG0 haGm
  refine eq_sum_indicator_of_existsUnique hu fun i hi ↦ ?_
  by_cases hi0 : i.1 = 0
  · have hpi0 : πext i = 0 := by
      have hnot : ¬ (0 < i.1) := by omega
      simp only [πext, hnot, ↓reduceDIte]
    rw [hpi0]
    have hAu_le : A Finset.univ x ≤ α := by
      have h1 := hi.1
      simp only [aG, hi0, zero_add, one_ne_zero, ↓reduceIte, Nat.sub_self, tailSet_zero,
        WithTop.coe_le_coe] at h1
      exact h1
    exact gsf_eq_zero_of_le hCollection hA.toIsFCA
      (isMonotoneMeasure_subset_univ (isMonotoneMeasure_possibilityMeasure hπ)) hx hAu_le
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    let k : Fin n := ⟨i.1 - 1, by omega⟩
    have hpi_eq : πext i = π (σ k) := by simp only [πext, hi_pos, ↓reduceDIte]; rfl
    rw [hpi_eq]
    have hG_mem : A (tailSet σ i.1) x ≤ α := by
      have h1 := hi.1
      simp only [aG, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, WithTop.coe_le_coe] at h1
      exact h1
    have hG_compl_val : μ (tailSet σ i.1)ᶜ = π (σ k) := by
      simp only [μ, possibilityMeasure_coe_finset hπ]
      have hne : (tailSet σ i.1)ᶜ.Nonempty := by
        refine ⟨σ k, ?_⟩
        simp only [Finset.mem_compl, mem_tailSet_iff, Equiv.symm_apply_apply, not_le, k]
        omega
      simp only [hne, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne π fun e he ↦ ?_
        simp only [Finset.mem_compl, mem_tailSet_iff, not_le] at he
        have hle_fin : σ.symm e ≤ k := Fin.le_iff_val_le_val.mpr (by dsimp [k]; omega)
        simpa using hσ hle_fin
      · refine Finset.le_sup' π ?_
        simp only [Finset.mem_compl, mem_tailSet_iff, Equiv.symm_apply_apply, not_le, k]
        omega
    have hle : gsf Finset.univ A μ x α ≤ π (σ k) := by
      simpa [hG_compl_val] using gsf_le_of_mem A μ (Finset.mem_univ (tailSet σ i.1)) hG_mem
    have hge : π (σ k) ≤ gsf Finset.univ A μ x α := by
      rw [le_gsf_iff hCollection hA.toIsFCA μ hx hα]
      intro E _ hAE
      have hnot_sub : ¬ (tailSet σ k.1 ⊆ E) := by
        intro hsub
        have hlt : (α : WithTop ℝ) < (A (tailSet σ k.1) x : WithTop ℝ) := by
          have h2 := hi.2
          simp only [aG, hi0, ↓reduceIte, show i.1 - 1 = k.1 from rfl] at h2
          exact h2
        have hle' := hA.set_mono (Finset.mem_univ (tailSet σ k.1)) (Finset.mem_univ E) hsub hx
        exact (not_le_of_gt (WithTop.coe_lt_coe.mp hlt)) (hle'.trans hAE)
      obtain ⟨e, heG, heE⟩ := Finset.not_subset.mp hnot_sub
      rw [mem_tailSet_iff] at heG
      have hpi_le : π (σ k) ≤ π e := by
        have hle_fin : k ≤ σ.symm e := Fin.le_iff_val_le_val.mpr heG
        simpa using hσ hle_fin
      have he_mem : e ∈ Eᶜ := Finset.mem_compl.mpr heE
      have hposs_le : π e ≤ μ Eᶜ := by
        simp only [μ, possibilityMeasure_coe_finset hπ]
        have he_ne : Eᶜ.Nonempty := ⟨e, he_mem⟩
        simp only [he_ne, ↓reduceDIte]
        exact Finset.le_sup' π he_mem
      exact hpi_le.trans hposs_le
    exact le_antisymm hle hge

section NecessityBasic

variable {ι : Type*}

/-- Necessity measure `N(F) = 1 - Π(Fᶜ)` dual to `ProbabilityTheory.possibilityMeasure`. -/
noncomputable def necessityMeasure (π : ι → ℝ) (F : Finset ι) : ℝ :=
  1 - ProbabilityTheory.possibilityMeasure π (Fᶜ : Set ι)

/-- Definitional unfolding of `necessityMeasure`. -/
theorem necessityMeasure_def (π : ι → ℝ) (F : Finset ι) :
    necessityMeasure π F = 1 - ProbabilityTheory.possibilityMeasure π (Fᶜ : Set ι) := rfl

/-- On finite `ι`, `necessityMeasure π F` evaluates to `1 - max_{i ∉ F} π i` (`max ∅ = 0`). -/
theorem necessityMeasure_apply [Fintype ι] [DecidableEq ι] {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) (F : Finset ι) :
    necessityMeasure π F = 1 - if h : Fᶜ.Nonempty then Fᶜ.sup' h π else 0 := by
  rw [necessityMeasure_def, ← Finset.coe_compl, possibilityMeasure_coe_finset hπ]

/-- `necessityMeasure` is a monotone measure on `Finset.univ`. -/
theorem isMonotoneMeasure_necessityMeasure [Fintype ι] {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) :
    IsMonotoneMeasure Finset.univ (necessityMeasure π) := by
  refine ⟨fun F _ ↦ ?_, ?_, fun E _ F _ hEF ↦ ?_, fun _ ↦ ?_⟩
  · rw [necessityMeasure_def, sub_nonneg]
    exact ProbabilityTheory.possibilityMeasure_le_one hπ.le_one _
  · rw [necessityMeasure_def, Finset.coe_empty, Set.compl_empty,
      ProbabilityTheory.possibilityMeasure_univ hπ, sub_self]
  · rw [necessityMeasure_def, necessityMeasure_def]
    refine sub_le_sub_left ?_ 1
    exact ProbabilityTheory.possibilityMeasure_mono hπ.nonneg
      (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr hEF))
      (hπ.bddAbove.mono (Set.image_subset_range _ _))
  · rw [necessityMeasure_def, Finset.coe_univ, Set.compl_univ,
      ProbabilityTheory.possibilityMeasure_empty, sub_zero]
    exact zero_lt_one

end NecessityBasic

/-- Closed-form step-function decomposition of `gsf Finset.univ A (necessityMeasure π) x α` for a
set-monotone FCA `A`, a possibility contour `π` sorted by `σ`, `x ≥ 0`, and `α ≥ 0`. -/
theorem gsf_necessityMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsSetMonotoneFCA Finset.univ A) {π : ι → ℝ}
    (hπ : ProbabilityTheory.IsPossibilityContour π) {x : ι → ℝ} (hx : ∀ e, 0 ≤ x e)
    {σ : Fin (Fintype.card ι) ≃ ι} (hσ : Monotone (π ∘ σ)) {α : ℝ} (hα : 0 ≤ α) :
    let n := Fintype.card ι
    let πext : Fin (n + 1) → ℝ := fun i ↦ if h : 0 < i.1 then π (σ ⟨i.1 - 1, by omega⟩) else 0
    let aS : ℕ → WithTop ℝ := fun i ↦ if i = 0 then 0 else
      ((Finset.univ.filter fun k : Fin n ↦ i - 1 ≤ k.1).image fun k ↦ A {σ k} x).min
    gsf Finset.univ A (necessityMeasure π) x α = ∑ i : Fin (n + 1), (1 - πext i) *
      (halfOpen (aS i.1) (aS (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  intro n πext aS
  have hCollection : IsCollection (Finset.univ : Finset (Finset ι)) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have haS_mono : Monotone aS := by
    intro p q hpq
    by_cases hp0 : p = 0
    · subst hp0
      by_cases hq0 : q = 0
      · subst hq0; exact le_rfl
      · simp only [aS, hq0, ↓reduceIte, Finset.le_min_iff, Finset.mem_image]
        rintro y ⟨k, _, rfl⟩
        exact WithTop.coe_le_coe.mpr (hA.toIsFCA.apply_nonneg (Finset.mem_univ {σ k}) hx)
    · have hq0 : q ≠ 0 := by omega
      simp only [aS, hp0, hq0, ↓reduceIte]
      refine Finset.min_mono (Finset.image_subset_image fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  have haS0 : aS 0 ≤ (α : WithTop ℝ) := by simp [aS, hα]
  have haSn : aS (n + 1) = ⊤ := by
    simp only [aS, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hempty : (Finset.univ.filter fun k : Fin n ↦ n ≤ k.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _
      exact not_le.mpr k.2
    simp [hempty]
  have hu := existsUnique_mem_halfOpen_of_monotone haS_mono haS0 haSn
  refine eq_sum_indicator_of_existsUnique hu fun i hi ↦ ?_
  by_cases hi0 : i.1 = 0
  · have hpi0 : πext i = 0 := by
      have hnot : ¬ (0 < i.1) := by omega
      simp only [πext, hnot, ↓reduceDIte]
    rw [hpi0, sub_zero]
    refine le_antisymm ?_ ?_
    · have hle := gsf_le_of_mem A (necessityMeasure π) (Finset.mem_univ ∅)
        (show A ∅ x ≤ α by rw [hA.toIsFCA.apply_empty hx]; exact hα)
      simpa [necessityMeasure_def, hπ.nonneg] using hle
    · rw [le_gsf_iff hCollection hA.toIsFCA (necessityMeasure π) hx hα]
      intro E _ hAE
      have hE_empty : E = ∅ := by
        by_contra hne
        obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        let k := σ.symm e
        have hsing : {σ k} ⊆ E := by simpa [k] using Finset.singleton_subset_iff.mpr he
        have ha1 : aS 1 ≤ (A {σ k} x : WithTop ℝ) :=
          Finset.min_le (Finset.mem_image.mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        have h1_lt : (α : WithTop ℝ) < aS 1 := by simpa [hi0] using hi.2
        have hle := hA.set_mono (Finset.mem_univ {σ k}) (Finset.mem_univ E) hsing hx
        exact (lt_of_lt_of_le h1_lt (ha1.trans (WithTop.coe_le_coe.mpr (hle.trans hAE)))).false
      subst hE_empty
      simp [necessityMeasure_def]
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    let k₀ : Fin n := ⟨i.1 - 1, by omega⟩
    have hpi_eq : πext i = π (σ k₀) := by simp only [πext, hi_pos, ↓reduceDIte]; rfl
    rw [hpi_eq]
    have hle_α : A {σ k₀} x ≤ α := by
      let S := Finset.univ.filter fun k : Fin n ↦ i.1 - 1 ≤ k.1
      have hSne : S.Nonempty :=
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [k₀]; omega⟩⟩
      have himg : (S.image fun k ↦ A {σ k} x).Nonempty := hSne.image _
      obtain ⟨k₁, hk₁_mem, hk₁_eq⟩ := Finset.mem_image.mp
        (Finset.min'_mem (S.image fun k ↦ A {σ k} x) himg)
      rw [Finset.mem_filter] at hk₁_mem
      have haS_eq : aS i.1 = (A {σ k₁} x : WithTop ℝ) := by
        simp only [aS, hi0, ↓reduceIte]
        change (S.image fun k ↦ A {σ k} x).min = _
        rw [← Finset.coe_min' himg, hk₁_eq]
      have hk₁_le_α : A {σ k₁} x ≤ α := WithTop.coe_le_coe.mp (haS_eq ▸ hi.1)
      have hk₁_eq_k₀ : k₁ = k₀ := by
        by_contra hne
        have hk₁_ge : i.1 ≤ k₁.1 := by
          have hk₁_ge' := hk₁_mem.2
          have hkne : k₁.1 ≠ i.1 - 1 := fun hc ↦ hne (Fin.ext (by dsimp [k₀]; exact hc))
          omega
        have ha_succ : aS (i.1 + 1) ≤ (A {σ k₁} x : WithTop ℝ) :=
          Finset.min_le (Finset.mem_image.mpr
            ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        exact (lt_of_lt_of_le hi.2 (ha_succ.trans (WithTop.coe_le_coe.mpr hk₁_le_α))).false
      exact hk₁_eq_k₀ ▸ hk₁_le_α
    have hN_le : necessityMeasure π {σ k₀}ᶜ ≤ 1 - π (σ k₀) := by
      rw [necessityMeasure_def]
      refine sub_le_sub_left ?_ 1
      rw [Finset.coe_compl, compl_compl, Finset.coe_singleton,
        ProbabilityTheory.possibilityMeasure_singleton]
    have hle : gsf Finset.univ A (necessityMeasure π) x α ≤ 1 - π (σ k₀) :=
      (gsf_le_of_mem A (necessityMeasure π) (Finset.mem_univ {σ k₀}) hle_α).trans hN_le
    have hge : 1 - π (σ k₀) ≤ gsf Finset.univ A (necessityMeasure π) x α := by
      rw [le_gsf_iff hCollection hA.toIsFCA (necessityMeasure π) hx hα]
      intro E _ hAE
      rw [necessityMeasure_apply hπ, compl_compl]
      refine sub_le_sub_left ?_ 1
      by_cases hEne : E.Nonempty
      · simp only [hEne, ↓reduceDIte]
        refine Finset.sup'_le hEne π fun e he ↦ ?_
        let ke := σ.symm e
        have hsing : {σ ke} ⊆ E := by simpa [ke] using Finset.singleton_subset_iff.mpr he
        have hke_le : A {σ ke} x ≤ α :=
          (hA.set_mono (Finset.mem_univ {σ ke}) (Finset.mem_univ E) hsing hx).trans hAE
        have hke_lt : ke.1 < i.1 := by
          by_contra hge_i
          rw [not_lt] at hge_i
          have ha_succ : aS (i.1 + 1) ≤ (A {σ ke} x : WithTop ℝ) :=
            Finset.min_le (Finset.mem_image.mpr
              ⟨ke, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
          exact (lt_of_lt_of_le hi.2 (ha_succ.trans (WithTop.coe_le_coe.mpr hke_le))).false
        have hke_le_k₀ : ke ≤ k₀ := Fin.le_iff_val_le_val.mpr (by dsimp [k₀]; omega)
        simpa [ke] using hσ hke_le_k₀
      · simp only [hEne, ↓reduceDIte]
        exact hπ.nonneg (σ k₀)
    exact le_antisymm hle hge

end PossibilityAndNecessity

end Papers.arxiv_2306_12889
