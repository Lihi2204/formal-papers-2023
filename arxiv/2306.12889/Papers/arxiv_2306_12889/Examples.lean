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

public import Papers.arxiv_2306_12889.PsiIntervals

/-!
# Algorithmic Implementations, Concrete Worked Examples, and the Knapsack Problem

This module formalizes the concrete sorting and index-lookup subroutines from the Appendix of
`arXiv:2306.12889` together with end-to-end generalized survival function computation theorems,
and verifies the worked examples and optimization applications across Sections 2, 3, 4, and 6.

## Main declarations

- `algMinExtract`, `algSetEnum`, `algMeasEnum`, `isNondecSetEnum_algSetEnum`,
  `isNondecMeasEnum_algMeasEnum`: recursive minimum-extraction (selection-sort) enumerations of
  `ℰ` and `complCollection ℰ` implementing Appendix Algorithm 3.
- `algPermLookup`, `algInvPermLookup`, `algPermLookup_eq_compPerm`,
  `algInvPermLookup_eq_compPerm_symm`: nested scan-loop tables computing `(·)` and `⟨·⟩` via
  complement tests `E_i = F_jᶜ`, implementing Appendix Algorithms 4 and 5.
- `gsf_eq_algFromIdxMap_full`, `gsf_eq_algFromInvIdxMap_full`: self-contained correctness of
  Algorithms 1 and 2 composed with
  Algorithms 3–5 directly from `(ℰ, A, μ, x)`.
- `mixedExCollection`, `mixedExFCA`, `isCollection_mixedExCollection`, `isFCA_mixedExFCA`:
  heterogeneous family combining `condMax` and `condMin` (`main.tex:159-161`).
- `runningExCollection`, `runningExVec`, `runningExMeas`, `runningExSetEnum`,
  `runningExMeasEnum`, `isCollection_runningExCollection`, `isMonotoneMeasure_runningExMeas`,
  `compPerm_runningEx`, `gsf_runningEx`: running 3-element example
  (`\label{graphical_representation}`, `main.tex:588-595`).
- `antitoneExCollection`, `antitoneExVec`, `antitoneExMeas`, `antitoneExSetEnum`,
  `antitoneExMeasEnum`, `antitone_compPerm_antitoneEx`, `gsf_antitoneEx`: decreasing-permutation
  example (`\label{example_bez_i_a_j}`, `main.tex:836-862`).
- `knapsackVec`, `knapsackMeas`, `isMonotoneMeasure_knapsackMeas`, `gsf_knapsack`,
  `gsf_knapsack_two_hundred`, `knapsack_optimal_subset`: 4-item liquid knapsack optimization
  problem (`main.tex:170-189, 869-936`).
- `intEquivEx1Collection`, `intEquivEx1Vec1`, `intEquivEx1Vec2`, `intEquivEx1Meas`,
  `gsf_intEquivEx1_condMax`, `gsf_intEquivEx1_condSum`, `isIntegralEquiv_intEquivEx1`,
  `intEquivEx2Collection`, `intEquivEx2Vec1`, `intEquivEx2Vec2`, `intEquivEx2Meas`,
  `gsf_intEquivEx2_first`, `gsf_intEquivEx2_second`, `isIntegralEquiv_intEquivEx2`: integral
  equivalence examples (`main.tex:1828-1848` and `main.tex:1853-1890`).

## Source correspondence

Formalizes Example 2.4 (`main.tex:159-161`), `main.tex:170-189`, Example 3.1
`\label{graphical_representation}` (`main.tex:328-356`), Example 3.5 `\label{priklad1}`
(`main.tex:423-439`), Example 3.8 `\label{priklad2}` (`main.tex:510-523`), Example 4.1
(`main.tex:588-595`), Example 4.8 `\label{example_bez_i_a_j}` (`main.tex:836-862`), the Knapsack
solution and Tables 3–4 `\label{batozina}`, `\label{tabulka_batozina}` (`main.tex:869-936`),
Algorithms 1–2 `\label{alg_GSF_from_i}`, `\label{alg_GSF_from_j}` (`main.tex:1099-1135`), Example
6.6 `\label{example_j}` (`main.tex:1585-1600`), Examples 6.17–6.18 (`main.tex:1828-1890`), and
Appendix Algorithms 3–5 `\label{alg_EF}`, `\label{alg_(j)^-1}`
(`main.tex:2221-2331`) of `arXiv:2306.12889`.

## Formalization Notes

In `arXiv:2306.12889`, Appendix Algorithm 3 (`\label{alg_EF}`, line 2225) initializes
`ℰ' := ℰ` rather than `complCollection ℰ`; `algMeasEnum` sorts `complCollection ℰ` so every
complement `E_iᶜ` is matched in `algPermLookup` and `algInvPermLookup`. In Example 6.18
(`main.tex:1884`), the display prints `A^max(x | F_kᶜ)` on the left-hand sides in place of
`A^sum(x | F_kᶜ)` from lines 1854 and 1877. See `README.md#formalization-notes` and `Errata.lean`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2306_12889

/-! ### Selection-Sort Enumerations and Complement-Scan Permutations -/

section AppendixAlgorithms

/-- Recursive minimum-extraction step map ordering a finite set `S` of cardinality `κ` by
repeatedly selecting a minimizer of `w` on the remaining pool `S` and recursing on `S.erase x₀`. -/
noncomputable def algMinExtract {α : Type*} [DecidableEq α] (w : α → ℝ) :
    (κ : ℕ) → (S : Finset α) → S.card = κ → Fin κ → {a : α // a ∈ S}
  | 0, _, _, i => i.elim0
  | m + 1, S, hS, i =>
    have hne : S.Nonempty := Finset.card_pos.mp (hS ▸ Nat.succ_pos m)
    let x₀ := (S.exists_min_image w hne).choose
    have hx₀ : x₀ ∈ S := (S.exists_min_image w hne).choose_spec.1
    Fin.cases ⟨x₀, hx₀⟩
      (fun k ↦
        let y := algMinExtract w m (S.erase x₀) (by rw [Finset.card_erase_of_mem hx₀, hS]; rfl) k
        ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
      i

private lemma algMinExtract_injective {α : Type*} [DecidableEq α] (w : α → ℝ) :
    ∀ (κ : ℕ) (S : Finset α) (hS : S.card = κ), Function.Injective (algMinExtract w κ S hS)
  | 0, _, _, i, _ => i.elim0
  | m + 1, S, hS, i, j => by
    have hne : S.Nonempty := Finset.card_pos.mp (hS ▸ Nat.succ_pos m)
    let x₀ := (S.exists_min_image w hne).choose
    have hx₀ : x₀ ∈ S := (S.exists_min_image w hne).choose_spec.1
    have hcard : (S.erase x₀).card = m := by rw [Finset.card_erase_of_mem hx₀, hS]; rfl
    refine Fin.cases ?_ (fun k₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) j
    · intro _; rfl
    · intro h
      have hval : x₀ = (algMinExtract w m (S.erase x₀) hcard k₂).1 := congrArg Subtype.val h
      exact absurd hval.symm (Finset.ne_of_mem_erase (algMinExtract w m (S.erase x₀) hcard k₂).2)
    · intro h
      have hval : (algMinExtract w m (S.erase x₀) hcard k₁).1 = x₀ := congrArg Subtype.val h
      exact absurd hval (Finset.ne_of_mem_erase (algMinExtract w m (S.erase x₀) hcard k₁).2)
    · intro h
      have hval := Subtype.ext_iff.mp h
      exact congrArg Fin.succ
        (algMinExtract_injective w m (S.erase x₀) hcard (Subtype.ext hval))

private lemma algMinExtract_monotone {α : Type*} [DecidableEq α] (w : α → ℝ) :
    ∀ (κ : ℕ) (S : Finset α) (hS : S.card = κ),
      Monotone (fun i : Fin κ ↦ w (algMinExtract w κ S hS i).1)
  | 0, _, _, i, _ => i.elim0
  | m + 1, S, hS, i, j => by
    have hne : S.Nonempty := Finset.card_pos.mp (hS ▸ Nat.succ_pos m)
    let x₀ := (S.exists_min_image w hne).choose
    have hmin : ∀ y ∈ S, w x₀ ≤ w y := (S.exists_min_image w hne).choose_spec.2
    have hx₀ : x₀ ∈ S := (S.exists_min_image w hne).choose_spec.1
    have hcard : (S.erase x₀).card = m := by rw [Finset.card_erase_of_mem hx₀, hS]; rfl
    refine Fin.cases ?_ (fun k₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) j
    · intro _; exact le_rfl
    · intro _
      exact hmin _ (Finset.mem_of_mem_erase (algMinExtract w m (S.erase x₀) hcard k₂).2)
    · intro hij
      exact absurd hij (not_le_of_gt (Fin.succ_pos k₁))
    · intro hij
      exact algMinExtract_monotone w m (S.erase x₀) hcard (Fin.succ_le_succ_iff.mp hij)

/-- `algMinExtract w κ S hS` is a bijection between `Fin κ` and `↥S`. -/
theorem algMinExtract_bijective {α : Type*} [DecidableEq α] (w : α → ℝ)
    {κ : ℕ} (S : Finset α) (hS : S.card = κ) :
    Function.Bijective (algMinExtract w κ S hS) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨algMinExtract_injective w κ S hS, by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩

/-- Recursive minimum-extraction enumeration `Fin ℰ.card ≃ ↥ℰ` ordering `E ∈ ℰ` in nondecreasing
order of `A E x` by repeatedly choosing a minimizer and removing it from the remaining pool. -/
noncomputable def algSetEnum {ι : Type*} [DecidableEq ι]
    (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Fin ℰ.card ≃ {E : Finset ι // E ∈ ℰ} :=
  Equiv.ofBijective (algMinExtract (fun E ↦ A E x) ℰ.card ℰ rfl)
    (algMinExtract_bijective (fun E ↦ A E x) ℰ rfl)

/-- `algSetEnum ℰ A x` is a nondecreasing enumeration of `ℰ` with respect to `E ↦ A E x`. -/
theorem isNondecSetEnum_algSetEnum {ι : Type*} [DecidableEq ι]
    (ℰ : Finset (Finset ι)) (A : Finset ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    IsNondecSetEnum ℰ A x (algSetEnum ℰ A x) :=
  algMinExtract_monotone (fun E ↦ A E x) ℰ.card ℰ rfl

section WithFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Recursive minimum-extraction enumeration `Fin ℰ.card ≃ ↥(complCollection ℰ)` ordering
`F ∈ complCollection ℰ` in nondecreasing order of `μ F` by repeatedly choosing a minimizer and
removing it from the remaining pool. -/
noncomputable def algMeasEnum (ℰ : Finset (Finset ι)) (μ : Finset ι → ℝ) :
    Fin ℰ.card ≃ {F : Finset ι // F ∈ complCollection ℰ} :=
  Equiv.ofBijective (algMinExtract μ ℰ.card (complCollection ℰ) (card_complCollection ℰ))
    (algMinExtract_bijective μ (complCollection ℰ) (card_complCollection ℰ))

/-- `algMeasEnum ℰ μ` is a nondecreasing enumeration of `complCollection ℰ` with respect to `μ`. -/
theorem isNondecMeasEnum_algMeasEnum (ℰ : Finset (Finset ι)) (μ : Finset ι → ℝ) :
    IsNondecMeasEnum ℰ μ (algMeasEnum ℰ μ) :=
  algMinExtract_monotone μ ℰ.card (complCollection ℰ) (card_complCollection ℰ)

/-- Nested scan over `i, j : Fin κ` updating entry `i` to `j` whenever `(E_ i).1 = (F_ j).1ᶜ`. -/
def algPermLookup {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) : Fin κ → Fin κ :=
  (List.finRange κ).foldl (fun tbl i ↦
    (List.finRange κ).foldl (fun tbl' j ↦
      if (E_ i).1 = (F_ j).1ᶜ then Function.update tbl' i j else tbl') tbl) id

/-- Nested scan over `i, j : Fin κ` updating entry `j` to `i` whenever `(E_ i).1 = (F_ j).1ᶜ`. -/
def algInvPermLookup {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) : Fin κ → Fin κ :=
  (List.finRange κ).foldl (fun tbl i ↦
    (List.finRange κ).foldl (fun tbl' j ↦
      if (E_ i).1 = (F_ j).1ᶜ then Function.update tbl' j i else tbl') tbl) id

private lemma foldl_preserves {α : Type*} {κ : ℕ} (step : (Fin κ → Fin κ) → α → (Fin κ → Fin κ))
    (k₀ v₀ : Fin κ) (hpres : ∀ tbl a, tbl k₀ = v₀ → step tbl a k₀ = v₀) :
    ∀ (l : List α) (tbl : Fin κ → Fin κ), tbl k₀ = v₀ → (l.foldl step tbl) k₀ = v₀
  | [], _, h => h
  | a :: as, tbl, h => foldl_preserves step k₀ v₀ hpres as (step tbl a) (hpres tbl a h)

private lemma foldl_achieves {α : Type*} {κ : ℕ}
    (step : (Fin κ → Fin κ) → α → (Fin κ → Fin κ)) (k₀ v₀ : Fin κ)
    (hpres : ∀ tbl a, tbl k₀ = v₀ → step tbl a k₀ = v₀)
    {a₀ : α} (hhit : ∀ tbl, step tbl a₀ k₀ = v₀) :
    ∀ {l : List α}, a₀ ∈ l → ∀ tbl : Fin κ → Fin κ, (l.foldl step tbl) k₀ = v₀
  | [], hmem, _ => absurd hmem List.not_mem_nil
  | a :: as, hmem, tbl => by
    classical
    by_cases ha : a₀ = a
    · subst ha
      exact foldl_preserves step k₀ v₀ hpres as (step tbl a₀) (hhit tbl)
    · have hmem' : a₀ ∈ as := (List.mem_cons.mp hmem).resolve_left ha
      exact foldl_achieves step k₀ v₀ hpres hhit hmem' (step tbl a)

private lemma val_E_eq_compl_val_F_iff {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (i j : Fin κ) :
    (E_ i).1 = (F_ j).1ᶜ ↔ j = compPerm E_ F_ i := by
  constructor
  · intro h
    have hF : (F_ j).1 = (F_ (compPerm E_ F_ i)).1 := by
      rw [val_F_compPerm, h, compl_compl]
    exact F_.injective (Subtype.ext hF)
  · rintro rfl
    rw [val_F_compPerm, compl_compl]

/-- The nested scan `algPermLookup E_ F_` agrees pointwise with the complement-index permutation
`compPerm E_ F_`. -/
@[simp]
theorem algPermLookup_eq_compPerm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (i : Fin κ) :
    algPermLookup E_ F_ i = compPerm E_ F_ i := by
  let inner : Fin κ → (Fin κ → Fin κ) → (Fin κ → Fin κ) := fun i' tbl ↦
    (List.finRange κ).foldl (fun tbl' j ↦
      if (E_ i').1 = (F_ j).1ᶜ then Function.update tbl' i' j else tbl') tbl
  have hinner_eq : ∀ tbl, inner i tbl i = compPerm E_ F_ i := by
    refine foldl_achieves _ i (compPerm E_ F_ i)
      (fun tbl' j hj ↦ ?_) (fun tbl' ↦ ?_) (List.mem_finRange (compPerm E_ F_ i))
    · split_ifs with hc
      · rw [(val_E_eq_compl_val_F_iff E_ F_ i j).mp hc, Function.update_self]
      · exact hj
    · have hc : (E_ i).1 = (F_ (compPerm E_ F_ i)).1ᶜ :=
        (val_E_eq_compl_val_F_iff E_ F_ i _).mpr rfl
      split_ifs
      exact Function.update_self i (compPerm E_ F_ i) tbl'
  have hinner_ne : ∀ {i' : Fin κ}, i' ≠ i → ∀ tbl, inner i' tbl i = tbl i := by
    intro i' hne tbl
    have hconst : ∀ (l : List (Fin κ)) (t : Fin κ → Fin κ),
        (l.foldl (fun tbl' j ↦
          if (E_ i').1 = (F_ j).1ᶜ then Function.update tbl' i' j else tbl') t) i = t i := by
      intro l
      induction l with
      | nil => intro t; rfl
      | cons j js ih =>
        intro t
        rw [List.foldl_cons, ih]
        split_ifs
        · exact Function.update_of_ne (Ne.symm hne) j t
        · rfl
    exact hconst (List.finRange κ) tbl
  exact foldl_achieves (fun tbl i' ↦ inner i' tbl) i (compPerm E_ F_ i)
    (fun tbl i' h ↦ by
      by_cases hi : i' = i
      · subst hi; exact hinner_eq tbl
      · rw [hinner_ne hi, h])
    hinner_eq (List.mem_finRange i) id

/-- The nested scan `algInvPermLookup E_ F_` agrees pointwise with the inverse complement-index
permutation `(compPerm E_ F_).symm`. -/
@[simp]
theorem algInvPermLookup_eq_compPerm_symm {ℰ : Finset (Finset ι)} {κ : ℕ}
    (E_ : Fin κ ≃ {E : Finset ι // E ∈ ℰ})
    (F_ : Fin κ ≃ {F : Finset ι // F ∈ complCollection ℰ}) (j : Fin κ) :
    algInvPermLookup E_ F_ j = (compPerm E_ F_).symm j := by
  let i₀ := (compPerm E_ F_).symm j
  let inner : Fin κ → (Fin κ → Fin κ) → (Fin κ → Fin κ) := fun i tbl ↦
    (List.finRange κ).foldl (fun tbl' j' ↦
      if (E_ i).1 = (F_ j').1ᶜ then Function.update tbl' j' i else tbl') tbl
  have hiff : ∀ i j' : Fin κ, (E_ i).1 = (F_ j').1ᶜ ↔ i = (compPerm E_ F_).symm j' := fun i j' ↦ by
    rw [val_E_eq_compl_val_F_iff, eq_comm, Equiv.eq_symm_apply]
  have hinner_eq : ∀ tbl, inner i₀ tbl j = i₀ := by
    refine foldl_achieves _ j i₀
      (fun tbl' j' hj ↦ ?_) (fun tbl' ↦ ?_) (List.mem_finRange j)
    · split_ifs with hc
      · by_cases hjj : j' = j
        · subst hjj; exact Function.update_self j' i₀ tbl'
        · rw [Function.update_of_ne (Ne.symm hjj), hj]
      · exact hj
    · have hc : (E_ i₀).1 = (F_ j).1ᶜ := (hiff i₀ j).mpr rfl
      split_ifs
      exact Function.update_self j i₀ tbl'
  have hinner_ne : ∀ {i : Fin κ}, i ≠ i₀ → ∀ tbl, inner i tbl j = tbl j := by
    intro i hne tbl
    have hconst : ∀ (l : List (Fin κ)) (t : Fin κ → Fin κ),
        (l.foldl (fun tbl' j' ↦
          if (E_ i).1 = (F_ j').1ᶜ then Function.update tbl' j' i else tbl') t) j = t j := by
      intro l
      induction l with
      | nil => intro t; rfl
      | cons j' js ih =>
        intro t
        rw [List.foldl_cons, ih]
        split_ifs with hc
        · have hne_j : j' ≠ j := fun hjj ↦ hne (by subst hjj; exact (hiff i j').mp hc)
          exact Function.update_of_ne (Ne.symm hne_j) i t
        · rfl
    exact hconst (List.finRange κ) tbl
  exact foldl_achieves (fun tbl i ↦ inner i tbl) j i₀
    (fun tbl i h ↦ by
      by_cases hi : i = i₀
      · subst hi; exact hinner_eq tbl
      · rw [hinner_ne hi, h])
    hinner_eq (List.mem_finRange i₀) id

/-- End-to-end generalized survival function computation via selection-sort enumerations
`algSetEnum` and `algMeasEnum`, forward complement-scan lookup `algPermLookup`, and the prefix
minimization recurrence `runMinLoop`. -/
theorem gsf_eq_algFromIdxMap_full {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    let E_ := algSetEnum ℰ A x
    let F_ := algMeasEnum ℰ μ
    have : NeZero ℰ.card := ⟨(Finset.card_pos.mpr ⟨∅, hℰ.empty_mem⟩).ne'⟩
    gsf ℰ A μ x α = ∑ i : Fin (ℰ.card - 1),
      μ (F_ (runMinLoop (algPermLookup E_ F_) i.1)).1 *
        (halfOpen (seqWithTop (fun k ↦ A (E_ k).1 x) i.1)
          (seqWithTop (fun k ↦ A (E_ k).1 x) (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
  intro E_ F_
  have : NeZero ℰ.card := ⟨(Finset.card_pos.mpr ⟨∅, hℰ.empty_mem⟩).ne'⟩
  have hperm : algPermLookup E_ F_ = compPerm E_ F_ := funext (algPermLookup_eq_compPerm E_ F_)
  rw [hperm]
  exact gsf_eq_algFromIdxMap hℰ hA hμ hx (isNondecSetEnum_algSetEnum ℰ A x)
    (isNondecMeasEnum_algMeasEnum ℰ μ) hα

/-- End-to-end generalized survival function computation via selection-sort enumerations
`algSetEnum` and `algMeasEnum`, inverse complement-scan lookup `algInvPermLookup`, and the prefix
minimization recurrence `runMinLoop`. -/
theorem gsf_eq_algFromInvIdxMap_full {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α : ℝ} (hα : 0 ≤ α) :
    let E_ := algSetEnum ℰ A x
    let F_ := algMeasEnum ℰ μ
    have : NeZero ℰ.card := ⟨(Finset.card_pos.mpr ⟨∅, hℰ.empty_mem⟩).ne'⟩
    gsf ℰ A μ x α = ∑ j : Fin (ℰ.card - 1),
      μ (F_ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩).1 *
        (halfOpen
          (A (E_ (runMinLoop (algInvPermLookup E_ F_) (j.1 + 1))).1 x : WithTop ℝ)
          (A (E_ (runMinLoop (algInvPermLookup E_ F_) j.1)).1 x : WithTop ℝ)).indicator
            (fun _ ↦ (1 : ℝ)) α := by
  intro E_ F_
  have : NeZero ℰ.card := ⟨(Finset.card_pos.mpr ⟨∅, hℰ.empty_mem⟩).ne'⟩
  have hperm : algInvPermLookup E_ F_ = (compPerm E_ F_).symm :=
    funext (algInvPermLookup_eq_compPerm_symm E_ F_)
  rw [hperm]
  exact gsf_eq_algFromInvIdxMap hℰ hA hμ hx (isNondecSetEnum_algSetEnum ℰ A x)
    (isNondecMeasEnum_algMeasEnum ℰ μ) hα

end WithFintype

end AppendixAlgorithms

/-! ### Shared Evaluation Helpers for Finite Worked Examples -/

section ExampleHelpers

private lemma gsf_eq_of_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A) (μ : Finset ι → ℝ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {α c : ℝ} (hα : 0 ≤ α)
    {E₀ : Finset ι} (hE₀ : E₀ ∈ ℰ) (hAE₀ : A E₀ x ≤ α) (hμE₀ : μ E₀ᶜ ≤ c)
    (hlow : ∀ E ∈ ℰ, c ≤ μ Eᶜ ∨ α < A E x) :
    gsf ℰ A μ x α = c := by
  refine le_antisymm ((gsf_le_of_mem A μ hE₀ hAE₀).trans hμE₀) ?_
  rw [le_gsf_iff hℰ hA μ hx hα]
  intro E hE hAE
  rcases hlow E hE with hc | hgt
  · exact hc
  · exact absurd hAE (not_le_of_gt hgt)

private lemma indicator_halfOpen_real {a b : WithTop ℝ} {ar br : ℝ}
    (ha : (ar : WithTop ℝ) = a) (hb : (br : WithTop ℝ) = b) (α : ℝ) :
    (halfOpen a b).indicator (fun _ ↦ (1 : ℝ)) α =
      if ar ≤ α ∧ α < br then 1 else 0 := by
  rw [← ha, ← hb, halfOpen_coe_coe]
  by_cases h : α ∈ Set.Ico ar br
  · rw [Set.indicator_of_mem h]
    rw [Set.mem_Ico] at h
    split_ifs with hc
    · rfl
    · exact absurd h hc
  · rw [Set.indicator_of_notMem h]
    rw [Set.mem_Ico] at h
    split_ifs with hc
    · exact absurd hc h
    · rfl

private lemma compl_ne_empty_of_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Finset ι} (hEu : E ≠ Finset.univ) : Eᶜ ≠ ∅ :=
  fun hEc ↦ hEu (compl_injective (by rw [hEc, Finset.compl_univ]))

private lemma gsf_eq_two_steps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : Finset (Finset ι)} (hℰ : IsCollection ℰ)
    {A : Finset ι → (ι → ℝ) → ℝ} (hA : IsFCA ℰ A)
    {μ : Finset ι → ℝ} (hμ : IsMonotoneMeasure (complCollection ℰ) μ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b : WithTop ℝ} {ar br c : ℝ}
    (ha : (ar : WithTop ℝ) = a) (hb : (br : WithTop ℝ) = b)
    (huniv_val : A Finset.univ x = br) (hmu_univ : μ Finset.univ = 1)
    (hstep1 : ∀ E ∈ ℰ, E ≠ ∅ → ar ≤ A E x)
    {E₁ : Finset ι} (hE₁ : E₁ ∈ ℰ) (hAE₁ : A E₁ x ≤ ar) (hμE₁ : μ E₁ᶜ ≤ c)
    (hstep2 : ∀ E ∈ ℰ, E ≠ Finset.univ → c ≤ μ Eᶜ)
    {α : ℝ} (hα : 0 ≤ α) :
    gsf ℰ A μ x α =
      (halfOpen 0 a).indicator (fun _ ↦ (1 : ℝ)) α +
        c * (halfOpen a b).indicator (fun _ ↦ (1 : ℝ)) α := by
  rw [indicator_halfOpen_real (ar := 0) (br := ar) (by norm_cast) ha,
    indicator_halfOpen_real (ar := ar) (br := br) ha hb]
  rcases lt_or_ge α ar with h1 | h1
  · have hrhs : (if 0 ≤ α ∧ α < ar then (1 : ℝ) else 0) +
        c * (if ar ≤ α ∧ α < br then (1 : ℝ) else 0) = 1 := by
      split_ifs with ha1 ha2 ha2
      · linarith [ha2.1]
      · ring
      · exact absurd ⟨hα, h1⟩ ha1
      · exact absurd ⟨hα, h1⟩ ha1
    rw [hrhs]
    refine gsf_eq_of_bounds hℰ hA μ hx hα hℰ.empty_mem
      (by rw [hA.apply_empty hx]; exact hα)
      (by rw [Finset.compl_empty, hmu_univ]) fun E hE ↦ ?_
    by_cases hE0 : E = ∅
    · left; rw [hE0, Finset.compl_empty, hmu_univ]
    · right; exact h1.trans_le (hstep1 E hE hE0)
  · rcases lt_or_ge α br with h2 | h2
    · have hrhs : (if 0 ≤ α ∧ α < ar then (1 : ℝ) else 0) +
          c * (if ar ≤ α ∧ α < br then (1 : ℝ) else 0) = c := by
        split_ifs with ha1 ha2 ha2
        · linarith [ha1.2]
        · linarith [ha1.2]
        · ring
        · exact absurd ⟨h1, h2⟩ ha2
      rw [hrhs]
      refine gsf_eq_of_bounds hℰ hA μ hx hα hE₁ (hAE₁.trans h1) hμE₁ fun E hE ↦ ?_
      by_cases hEu : E = Finset.univ
      · right; rw [hEu, huniv_val]; exact h2
      · left; exact hstep2 E hE hEu
    · have hrhs : (if 0 ≤ α ∧ α < ar then (1 : ℝ) else 0) +
          c * (if ar ≤ α ∧ α < br then (1 : ℝ) else 0) = 0 := by
        split_ifs with ha1 ha2 ha2
        · linarith [ha1.2]
        · linarith [ha1.2]
        · linarith [ha2.2]
        · ring
      rw [hrhs]
      exact gsf_eq_zero_of_le hℰ hA hμ hx (huniv_val ▸ h2)

private lemma monotone_of_erase_le {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (h : ∀ a : α, ∀ S : Finset α, a ∈ S → f (S.erase a) ≤ f S) :
    Monotone f := by
  intro E F hEF
  have hcard : ∀ n : ℕ, ∀ E F : Finset α, E ⊆ F → (F \ E).card = n → f E ≤ f F := by
    intro n
    induction n with
    | zero =>
      intro E F hEF h0
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      rw [le_antisymm hEF h0]
    | succ k ih =>
      intro E F hEF hsucc
      have hne : (F \ E).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      rw [Finset.mem_sdiff] at ha
      have hsub : E ⊆ F.erase a := Finset.subset_erase.mpr ⟨hEF, ha.2⟩
      have hsdiff : ((F.erase a) \ E).card = k := by
        rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
        omega
      exact (ih E (F.erase a) hsub hsdiff).trans (h a F ha.1)
  exact hcard _ E F hEF rfl

end ExampleHelpers

/-! ### Mixed Family of Conditional Aggregation Operators -/

section MixedFCAExample

/-- Three-element collection `{∅, {0}, {1}, {2}, {0, 1, 2}}` on `Fin 3`. -/
def mixedExCollection : Finset (Finset (Fin 3)) :=
  {∅, {0}, {1}, {2}, {0, 1, 2}}

/-- Heterogeneous conditional aggregation family using `0` on `∅`, `condMin` on `{2}`, and
`condMax` on all remaining subsets (in particular `{0}`, `{1}`, and `{0, 1, 2}`). -/
noncomputable def mixedExFCA (E : Finset (Fin 3)) (x : Fin 3 → ℝ) : ℝ :=
  if E = ∅ then 0
  else if E = {2} then condMin E x
  else condMax E x

/-- `mixedExCollection` contains `∅` and `Finset.univ`. -/
theorem isCollection_mixedExCollection : IsCollection mixedExCollection := by
  rw [isCollection_iff]
  decide

/-- The heterogeneous family `mixedExFCA` satisfies all FCA axioms on `mixedExCollection`. -/
theorem isFCA_mixedExFCA : IsFCA mixedExCollection mixedExFCA := by
  have hmax := isFCA_condMax mixedExCollection
  have hmin := isFCA_condMin mixedExCollection
  refine ⟨fun E hE x hx ↦ ?_, fun E hE hne x y hx hy hxy ↦ ?_, fun E hE hne ↦ ?_,
    fun x _ ↦ by simp [mixedExFCA]⟩
  · dsimp only [mixedExFCA]
    split_ifs
    · exact le_rfl
    · exact hmin.apply_nonneg hE hx
    · exact hmax.apply_nonneg hE hx
  · simp only [mixedExFCA, hne.ne_empty, ↓reduceIte]
    split_ifs
    · exact hmin.mono_on hE hne hx hy hxy
    · exact hmax.mono_on hE hne hx hy hxy
  · simp only [mixedExFCA, hne.ne_empty, ↓reduceIte]
    split_ifs
    · exact hmin.apply_indicator_compl hE hne
    · exact hmax.apply_indicator_compl hE hne

end MixedFCAExample

/-! ### Running Three-Element Example -/

section RunningExample

/-- Collection `{∅, {0}, {1}, {2}, {0, 2}, {0, 1, 2}}` on `Fin 3`. -/
def runningExCollection : Finset (Finset (Fin 3)) :=
  {∅, {0}, {1}, {2}, {0, 2}, {0, 1, 2}}

/-- Input score vector `![2, 3, 1]` on `Fin 3`. -/
def runningExVec : Fin 3 → ℝ :=
  ![2, 3, 1]

/-- Monotone measure on `Finset (Fin 3)` taking `0` at `∅`, `1 / 2` on `{1}`, `{0, 1}`, and
`{0, 2}`, `7 / 10` on `{1, 2}`, and `1` on `{0, 1, 2}`. -/
noncomputable def runningExMeas (F : Finset (Fin 3)) : ℝ :=
  if F = ∅ then 0
  else if F = {0, 1, 2} then 1
  else if F = {1, 2} then 7 / 10
  else 1 / 2

private lemma runningExMeas_vals :
    runningExMeas ∅ = 0 ∧
    runningExMeas {1} = 1 / 2 ∧
    runningExMeas {0, 1} = 1 / 2 ∧
    runningExMeas {0, 2} = 1 / 2 ∧
    runningExMeas {1, 2} = 7 / 10 ∧
    runningExMeas {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold runningExMeas; split_ifs with h1 h2 h3 <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
            | exact absurd h3 (by decide))

/-- `runningExCollection` is a valid collection on `Fin 3`. -/
theorem isCollection_runningExCollection : IsCollection runningExCollection := by
  rw [isCollection_iff]
  decide

/-- `runningExMeas` is a monotone measure on `complCollection runningExCollection`. -/
theorem isMonotoneMeasure_runningExMeas :
    IsMonotoneMeasure (complCollection runningExCollection) runningExMeas := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨fun F _ ↦ ?_, runningExMeas_vals.1, fun E _ F _ hEF ↦ ?_,
    fun _ ↦ by rw [huniv, runningExMeas_vals.2.2.2.2.2]; exact zero_lt_one⟩
  · dsimp only [runningExMeas]; split_ifs <;> norm_num
  · dsimp only [runningExMeas]
    by_cases hE0 : E = ∅
    · subst hE0; simp only [↓reduceIte]; split_ifs <;> norm_num
    · have hF0 : F ≠ ∅ := fun hF ↦ hE0 (Finset.subset_empty.mp (hF ▸ hEF))
      simp only [hE0, hF0, ↓reduceIte]
      by_cases hEu : E = {0, 1, 2}
      · have hFu : F = {0, 1, 2} := le_antisymm (huniv ▸ Finset.subset_univ F) (hEu ▸ hEF)
        simp [hEu, hFu]
      · simp only [hEu, ↓reduceIte]
        by_cases hFu : F = {0, 1, 2}
        · simp only [hFu, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hFu, ↓reduceIte]
          by_cases hE12 : E = {1, 2}
          · have hF12 : F = {1, 2} := by
              have hsub : ({1, 2} : Finset (Fin 3)) ⊆ F := hE12 ▸ hEF
              have hall : ∀ S : Finset (Fin 3),
                  ({1, 2} : Finset (Fin 3)) ⊆ S → S = {1, 2} ∨ S = {0, 1, 2} := by decide
              exact (hall F hsub).resolve_right hFu
            simp [hE12, hF12]
          · simp only [hE12, ↓reduceIte]; split_ifs <;> norm_num

/-- Nondecreasing enumeration `![∅, {2}, {0}, {0, 2}, {1}, {0, 1, 2}]` of `runningExCollection`
sorted by `condSum · runningExVec` (`0, 1, 2, 3, 3, 6`). -/
def runningExSetEnum : Fin 6 ≃ {E : Finset (Fin 3) // E ∈ runningExCollection} where
  toFun k := ⟨![∅, {2}, {0}, {0, 2}, {1}, {0, 1, 2}] k, by revert k; decide⟩
  invFun S :=
    ((List.finRange 6).find? fun k ↦
      decide (![∅, {2}, {0}, {0, 2}, {1}, {0, 1, 2}] k = S.1)).getD 0
  left_inv := by decide
  right_inv := by decide

/-- Nondecreasing enumeration `![∅, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]` of
`complCollection runningExCollection` sorted by `runningExMeas` (`0, 1/2, 1/2, 1/2, 7/10, 1`). -/
def runningExMeasEnum :
    Fin 6 ≃ {F : Finset (Fin 3) // F ∈ complCollection runningExCollection} where
  toFun k := ⟨![∅, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] k, by revert k; decide⟩
  invFun S :=
    ((List.finRange 6).find? fun k ↦
      decide (![∅, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] k = S.1)).getD 0
  left_inv := by decide
  right_inv := by decide

/-- `runningExSetEnum` orders `runningExCollection` nondecreasingly by `condSum · runningExVec`. -/
theorem isNondecSetEnum_runningEx :
    IsNondecSetEnum runningExCollection condSum runningExVec runningExSetEnum := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  fin_cases k <;> simp [runningExSetEnum, condSum_def, runningExVec] <;> norm_num

/-- `runningExMeasEnum` orders `complCollection runningExCollection` nondecreasingly by
`runningExMeas`. -/
theorem isNondecMeasEnum_runningEx :
    IsNondecMeasEnum runningExCollection runningExMeas runningExMeasEnum := by
  have hv := runningExMeas_vals
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  fin_cases k <;> dsimp [runningExMeasEnum]
  · rw [hv.1, hv.2.1]; norm_num
  · rw [hv.2.1, hv.2.2.1]
  · rw [hv.2.2.1, hv.2.2.2.1]
  · rw [hv.2.2.2.1, hv.2.2.2.2.1]; norm_num
  · rw [hv.2.2.2.2.1, hv.2.2.2.2.2]; norm_num

/-- Values `(0) = 5, (1) = 2, (2) = 4, (3) = 1, (4) = 3, (5) = 0` of `compPerm` for
`runningExSetEnum` and `runningExMeasEnum`. -/
theorem compPerm_runningEx :
    let π := compPerm runningExSetEnum runningExMeasEnum
    π 0 = 5 ∧ π 1 = 2 ∧ π 2 = 4 ∧ π 3 = 1 ∧ π 4 = 3 ∧ π 5 = 0 := by
  decide

/-- Generalized survival function step-function identity `1_[0, 1) + (1/2) * 1_[1, 6)` on `[0, +∞)`
for `runningExCollection`, `condSum`, `runningExMeas`, and `runningExVec`. -/
theorem gsf_runningEx {α : ℝ} (hα : 0 ≤ α) :
    gsf runningExCollection condSum runningExMeas runningExVec α =
      (halfOpen 0 1).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 1 6).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hx : ∀ i : Fin 3, 0 ≤ runningExVec i := fun i ↦ by fin_cases i <;> norm_num [runningExVec]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE_mem : ∀ E ∈ runningExCollection,
      E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = {2} ∨ E = {0, 2} ∨ E = {0, 1, 2} := by decide
  have h2c : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  refine gsf_eq_two_steps isCollection_runningExCollection (isFCA_condSum _)
    isMonotoneMeasure_runningExMeas hx (ar := 1) (br := 6)
    (by norm_cast) (by norm_cast)
    (by simp [condSum_def, Fin.sum_univ_three, runningExVec]; norm_num)
    (by rw [huniv, runningExMeas_vals.2.2.2.2.2])
    (fun E hE hne ↦ ?_) (E₁ := {2}) (by decide)
    (by simp [condSum_def, runningExVec])
    (by rw [h2c, runningExMeas_vals.2.2.1])
    (fun E _ hEu ↦ ?_) hα
  · rcases hE_mem E hE with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [condSum_def, runningExVec]
    · simp [condSum_def, runningExVec]
    · simp [condSum_def, runningExVec]
    · simp [condSum_def, runningExVec]
    · simp [condSum_def, runningExVec]; norm_num
  · have hEc_ne : Eᶜ ≠ ∅ := compl_ne_empty_of_ne_univ hEu
    dsimp only [runningExMeas]
    simp only [hEc_ne, ↓reduceIte]
    split_ifs <;> norm_num

end RunningExample

/-! ### Antitone Complement-Permutation Example -/

section AntitonePermutationExample

/-- Collection `{∅, {0}, {2}, {0, 1}, {0, 1, 2}}` on `Fin 3`. -/
def antitoneExCollection : Finset (Finset (Fin 3)) :=
  {∅, {0}, {2}, {0, 1}, {0, 1, 2}}

/-- Input score vector `![2, 3, 4]` on `Fin 3`. -/
def antitoneExVec : Fin 3 → ℝ :=
  ![2, 3, 4]

/-- Monotone measure on `Finset (Fin 3)` taking values `0, 3/10, 1/2, 4/5, 1` on the complement
sets `∅, {2}, {0, 1}, {1, 2}, {0, 1, 2}` of `antitoneExCollection`. -/
noncomputable def antitoneExMeas (F : Finset (Fin 3)) : ℝ :=
  if F = ∅ then 0
  else if F = {2} then 3 / 10
  else if F = {0, 1} then 1 / 2
  else if F = {1, 2} then 4 / 5
  else 1

private lemma antitoneExMeas_vals :
    antitoneExMeas ∅ = 0 ∧
    antitoneExMeas {2} = 3 / 10 ∧
    antitoneExMeas {0, 1} = 1 / 2 ∧
    antitoneExMeas {1, 2} = 4 / 5 ∧
    antitoneExMeas {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold antitoneExMeas; split_ifs with h1 h2 h3 h4 <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
            | exact absurd h3 (by decide) | exact absurd h4 (by decide))

/-- `antitoneExCollection` is a valid collection on `Fin 3`. -/
theorem isCollection_antitoneExCollection : IsCollection antitoneExCollection := by
  rw [isCollection_iff]
  decide

/-- `antitoneExMeas` is a monotone measure on `complCollection antitoneExCollection`. -/
theorem isMonotoneMeasure_antitoneExMeas :
    IsMonotoneMeasure (complCollection antitoneExCollection) antitoneExMeas := by
  have hv := antitoneExMeas_vals
  have hmem : ∀ F ∈ complCollection antitoneExCollection,
      F = ∅ ∨ F = {2} ∨ F = {0, 1} ∨ F = {1, 2} ∨ F = {0, 1, 2} := by decide
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨fun F _ ↦ ?_, hv.1, fun E hE F hF hEF ↦ ?_,
    fun _ ↦ by rw [huniv, hv.2.2.2.2]; exact zero_lt_one⟩
  · dsimp only [antitoneExMeas]; split_ifs <;> norm_num
  · rcases hmem E hE with rfl | rfl | rfl | rfl | rfl <;>
      rcases hmem F hF with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hEF (by decide)
      | (simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num)

/-- Nondecreasing enumeration `![∅, {0}, {2}, {0, 1}, {0, 1, 2}]` of `antitoneExCollection` sorted
by `condSum · antitoneExVec` (`0, 2, 4, 5, 9`). -/
def antitoneExSetEnum : Fin 5 ≃ {E : Finset (Fin 3) // E ∈ antitoneExCollection} where
  toFun k := ⟨![∅, {0}, {2}, {0, 1}, {0, 1, 2}] k, by revert k; decide⟩
  invFun S :=
    ((List.finRange 5).find? fun k ↦
      decide (![∅, {0}, {2}, {0, 1}, {0, 1, 2}] k = S.1)).getD 0
  left_inv := by decide
  right_inv := by decide

/-- Nondecreasing enumeration `![∅, {2}, {0, 1}, {1, 2}, {0, 1, 2}]` of
`complCollection antitoneExCollection` sorted by `antitoneExMeas` (`0, 3/10, 1/2, 4/5, 1`). -/
def antitoneExMeasEnum :
    Fin 5 ≃ {F : Finset (Fin 3) // F ∈ complCollection antitoneExCollection} where
  toFun k := ⟨![∅, {2}, {0, 1}, {1, 2}, {0, 1, 2}] k, by revert k; decide⟩
  invFun S :=
    ((List.finRange 5).find? fun k ↦
      decide (![∅, {2}, {0, 1}, {1, 2}, {0, 1, 2}] k = S.1)).getD 0
  left_inv := by decide
  right_inv := by decide

/-- `antitoneExSetEnum` orders `antitoneExCollection` nondecreasingly by
`condSum · antitoneExVec`. -/
theorem isNondecSetEnum_antitoneEx :
    IsNondecSetEnum antitoneExCollection condSum antitoneExVec antitoneExSetEnum := by
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  fin_cases k <;> simp [antitoneExSetEnum, condSum_def, antitoneExVec] <;> norm_num

/-- `antitoneExMeasEnum` orders `complCollection antitoneExCollection` nondecreasingly by
`antitoneExMeas`. -/
theorem isNondecMeasEnum_antitoneEx :
    IsNondecMeasEnum antitoneExCollection antitoneExMeas antitoneExMeasEnum := by
  have hv := antitoneExMeas_vals
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  fin_cases k <;> dsimp [antitoneExMeasEnum]
  · rw [hv.1, hv.2.1]; norm_num
  · rw [hv.2.1, hv.2.2.1]; norm_num
  · rw [hv.2.2.1, hv.2.2.2.1]; norm_num
  · rw [hv.2.2.2.1, hv.2.2.2.2]; norm_num

/-- The complement-index permutation `compPerm antitoneExSetEnum antitoneExMeasEnum` is antitone
(`i ↦ 4 - i`). -/
theorem antitone_compPerm_antitoneEx :
    Antitone (compPerm antitoneExSetEnum antitoneExMeasEnum) := by
  intro a b hab
  revert a b hab
  decide

/-- Generalized survival function formula
`1_[0, 2) + (4/5) * 1_[2, 4) + (1/2) * 1_[4, 5) + (3/10) * 1_[5, 9)` on `[0, +∞)` derived via the
antitone-permutation simplification `gsf_eq_sum_rev_E`. -/
theorem gsf_antitoneEx {α : ℝ} (hα : 0 ≤ α) :
    gsf antitoneExCollection condSum antitoneExMeas antitoneExVec α =
      (halfOpen 0 2).indicator (fun _ ↦ (1 : ℝ)) α +
        (4 / 5 : ℝ) * (halfOpen 2 4).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 4 5).indicator (fun _ ↦ (1 : ℝ)) α +
        (3 / 10 : ℝ) * (halfOpen 5 9).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hv := antitoneExMeas_vals
  have hx : ∀ i : Fin 3, 0 ≤ antitoneExVec i := fun i ↦ by fin_cases i <;> norm_num [antitoneExVec]
  rw [gsf_eq_sum_rev_E isCollection_antitoneExCollection (isFCA_condSum _) hx
    isNondecSetEnum_antitoneEx isNondecMeasEnum_antitoneEx antitone_compPerm_antitoneEx hα,
    Fin.sum_univ_five]
  let gA : Fin 5 → ℝ := fun k ↦ condSum (antitoneExSetEnum k).1 antitoneExVec
  have hgA0 : seqWithTop gA 0 = 0 := by
    simpa [gA, antitoneExSetEnum, condSum_def] using seqWithTop_fin gA 0
  have hgA1 : seqWithTop gA 1 = 2 := by
    have hval : gA 1 = 2 := by simp [gA, antitoneExSetEnum, condSum_def, antitoneExVec]
    simpa [hval] using seqWithTop_fin gA 1
  have hgA2 : seqWithTop gA 2 = 4 := by
    have hval : gA 2 = 4 := by simp [gA, antitoneExSetEnum, condSum_def, antitoneExVec]
    simpa [hval] using seqWithTop_fin gA 2
  have hgA3 : seqWithTop gA 3 = 5 := by
    have hval : gA 3 = 5 := by simp [gA, antitoneExSetEnum, condSum_def, antitoneExVec]; norm_num
    simpa [hval] using seqWithTop_fin gA 3
  have hgA4 : seqWithTop gA 4 = 9 := by
    have hval : gA (4 : Fin 5) = 9 := by
      simp [gA, antitoneExSetEnum, condSum_def, antitoneExVec]; norm_num
    simpa [hval] using seqWithTop_fin gA 4
  have hm4 : antitoneExMeas (antitoneExMeasEnum 4).1 = 1 := hv.2.2.2.2
  have hm3 : antitoneExMeas (antitoneExMeasEnum 3).1 = 4 / 5 := hv.2.2.2.1
  have hm2 : antitoneExMeas (antitoneExMeasEnum 2).1 = 1 / 2 := hv.2.2.1
  have hm1 : antitoneExMeas (antitoneExMeasEnum 1).1 = 3 / 10 := hv.2.1
  have hm0 : antitoneExMeas (antitoneExMeasEnum 0).1 = 0 := hv.1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5).1 : ℕ) = 3 from rfl, show ((4 : Fin 5).1 : ℕ) = 4 from rfl]
  change antitoneExMeas (antitoneExMeasEnum 4).1 *
      (halfOpen (seqWithTop gA 0) (seqWithTop gA 1)).indicator (fun _ ↦ (1 : ℝ)) α +
    antitoneExMeas (antitoneExMeasEnum 3).1 *
      (halfOpen (seqWithTop gA 1) (seqWithTop gA 2)).indicator (fun _ ↦ (1 : ℝ)) α +
    antitoneExMeas (antitoneExMeasEnum 2).1 *
      (halfOpen (seqWithTop gA 2) (seqWithTop gA 3)).indicator (fun _ ↦ (1 : ℝ)) α +
    antitoneExMeas (antitoneExMeasEnum 1).1 *
      (halfOpen (seqWithTop gA 3) (seqWithTop gA 4)).indicator (fun _ ↦ (1 : ℝ)) α +
    antitoneExMeas (antitoneExMeasEnum 0).1 *
      (halfOpen (seqWithTop gA 4) (seqWithTop gA 5)).indicator (fun _ ↦ (1 : ℝ)) α = _
  rw [hm4, hm3, hm2, hm1, hm0, one_mul, zero_mul, add_zero, hgA0, hgA1, hgA2, hgA3, hgA4]

end AntitonePermutationExample

/-! ### Four-Item Liquid Knapsack Optimization Problem -/

section KnapsackProblem

/-- Container volumes `![80, 75, 55, 65]` (in milliliters) for the four liquid products `0, 1, 2, 3`
(`a, b, c, d`). -/
def knapsackVec : Fin 4 → ℝ :=
  ![80, 75, 55, 65]

private def knapsackMeasNat10 (F : Finset (Fin 4)) : ℕ :=
  match decide ((0 : Fin 4) ∈ F), decide ((1 : Fin 4) ∈ F),
      decide ((2 : Fin 4) ∈ F), decide ((3 : Fin 4) ∈ F) with
  | false, false, false, false => 0
  | false, false, false, true  => 8
  | false, false, true,  false => 6
  | false, false, true,  true  => 14
  | false, true,  false, false => 10
  | false, true,  false, true  => 18
  | false, true,  true,  false => 14
  | false, true,  true,  true  => 24
  | true,  false, false, false => 12
  | true,  false, false, true  => 18
  | true,  false, true,  false => 18
  | true,  false, true,  true  => 25
  | true,  true,  false, false => 22
  | true,  true,  false, true  => 30
  | true,  true,  true,  false => 25
  | true,  true,  true,  true  => 36

/-- Nonadditive bundle-price monotone measure on `Finset (Fin 4)` assigning each subset of items
`{0, 1, 2, 3}` (`{a, b, c, d}`) its package cost at the destination (`0` on `∅`, `6/5, 1, 3/5, 4/5`
on `{0}, {1}, {2}, {3}`, `11/5, 9/5, 9/5, 7/5, 9/5, 7/5` on `{0,1}, {0,2}, {0,3}, {1,2}, {1,3},
{2,3}`, `5/2, 3, 5/2, 12/5` on `{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}`, and `18/5` on `{0,1,2,3}`). -/
noncomputable def knapsackMeas (F : Finset (Fin 4)) : ℝ :=
  match decide ((0 : Fin 4) ∈ F), decide ((1 : Fin 4) ∈ F),
      decide ((2 : Fin 4) ∈ F), decide ((3 : Fin 4) ∈ F) with
  | false, false, false, false => 0
  | false, false, false, true  => 4 / 5
  | false, false, true,  false => 3 / 5
  | false, false, true,  true  => 7 / 5
  | false, true,  false, false => 1
  | false, true,  false, true  => 9 / 5
  | false, true,  true,  false => 7 / 5
  | false, true,  true,  true  => 12 / 5
  | true,  false, false, false => 6 / 5
  | true,  false, false, true  => 9 / 5
  | true,  false, true,  false => 9 / 5
  | true,  false, true,  true  => 5 / 2
  | true,  true,  false, false => 11 / 5
  | true,  true,  false, true  => 3
  | true,  true,  true,  false => 5 / 2
  | true,  true,  true,  true  => 18 / 5

private lemma knapsackMeas_eq_nat10 (F : Finset (Fin 4)) :
    knapsackMeas F = (knapsackMeasNat10 F : ℝ) / 10 := by
  dsimp only [knapsackMeas, knapsackMeasNat10]
  cases decide ((0 : Fin 4) ∈ F) <;> cases decide ((1 : Fin 4) ∈ F) <;>
    cases decide ((2 : Fin 4) ∈ F) <;> cases decide ((3 : Fin 4) ∈ F) <;> norm_num

private def knapsackSumNat (E : Finset (Fin 4)) : ℕ :=
  (if (0 : Fin 4) ∈ E then 80 else 0) +
  (if (1 : Fin 4) ∈ E then 75 else 0) +
  (if (2 : Fin 4) ∈ E then 55 else 0) +
  (if (3 : Fin 4) ∈ E then 65 else 0)

private lemma condSum_knapsackVec_eq_nat (E : Finset (Fin 4)) :
    condSum E knapsackVec = (knapsackSumNat E : ℝ) := by
  have hsub : E = (Finset.univ : Finset (Fin 4)).filter (· ∈ E) := by ext i; simp
  conv_lhs => rw [condSum_def, hsub, Finset.sum_filter, Fin.sum_univ_four]
  dsimp only [knapsackSumNat, knapsackVec]
  push_cast
  by_cases h0 : (0 : Fin 4) ∈ E <;> by_cases h1 : (1 : Fin 4) ∈ E <;>
    by_cases h2 : (2 : Fin 4) ∈ E <;> by_cases h3 : (3 : Fin 4) ∈ E <;>
    simp [h0, h1, h2, h3]

/-- `knapsackMeas` is a monotone measure on the full powerset `Finset.univ` of `Fin 4`. -/
theorem isMonotoneMeasure_knapsackMeas : IsMonotoneMeasure Finset.univ knapsackMeas := by
  have herase : ∀ a : Fin 4, ∀ S : Finset (Fin 4),
      a ∈ S → knapsackMeasNat10 (S.erase a) ≤ knapsackMeasNat10 S := by decide
  have hmono : Monotone knapsackMeas := monotone_of_erase_le fun a S ha ↦ by
    rw [knapsackMeas_eq_nat10, knapsackMeas_eq_nat10]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (herase a S ha)) (by norm_num)
  have huniv : knapsackMeasNat10 Finset.univ = 36 := by decide
  refine ⟨fun F _ ↦ by rw [knapsackMeas_eq_nat10]; positivity,
    by simp [knapsackMeas], fun E _ F _ hEF ↦ hmono hEF,
    fun _ ↦ by rw [knapsackMeas_eq_nat10, huniv]; norm_num⟩

private def knapsackBreakpoints : Fin 12 → ℕ :=
  ![0, 55, 65, 80, 120, 130, 145, 195, 200, 210, 220, 275]

private def knapsackStepMeas10 : Fin 11 → ℕ :=
  ![36, 30, 25, 24, 22, 18, 14, 12, 10, 8, 6]

private def knapsackWitnessSet : Fin 11 → Finset (Fin 4) :=
  ![∅, {2}, {3}, {0}, {2, 3}, {1, 2}, {0, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 2}, {0, 1, 3}]

private lemma knapsack_step_upper (k : Fin 11) :
    knapsackSumNat (knapsackWitnessSet k) ≤ knapsackBreakpoints k.castSucc ∧
      knapsackMeasNat10 (knapsackWitnessSet k)ᶜ = knapsackStepMeas10 k := by
  revert k; decide

private lemma knapsack_step_lower (k : Fin 11) (E : Finset (Fin 4)) :
    knapsackStepMeas10 k ≤ knapsackMeasNat10 Eᶜ ∨
      knapsackBreakpoints k.succ ≤ knapsackSumNat E := by
  revert k E; decide

/-- Complete 11-step decomposition of the generalized survival function
`gsf Finset.univ condSum knapsackMeas knapsackVec α` on `[0, +∞)` for the 4-item liquid knapsack
problem. -/
theorem gsf_knapsack {α : ℝ} (hα : 0 ≤ α) :
    gsf Finset.univ condSum knapsackMeas knapsackVec α =
      (18 / 5 : ℝ) * (halfOpen 0 55).indicator (fun _ ↦ (1 : ℝ)) α +
        (3 : ℝ) * (halfOpen 55 65).indicator (fun _ ↦ (1 : ℝ)) α +
        (5 / 2 : ℝ) * (halfOpen 65 80).indicator (fun _ ↦ (1 : ℝ)) α +
        (12 / 5 : ℝ) * (halfOpen 80 120).indicator (fun _ ↦ (1 : ℝ)) α +
        (11 / 5 : ℝ) * (halfOpen 120 130).indicator (fun _ ↦ (1 : ℝ)) α +
        (9 / 5 : ℝ) * (halfOpen 130 145).indicator (fun _ ↦ (1 : ℝ)) α +
        (7 / 5 : ℝ) * (halfOpen 145 195).indicator (fun _ ↦ (1 : ℝ)) α +
        (6 / 5 : ℝ) * (halfOpen 195 200).indicator (fun _ ↦ (1 : ℝ)) α +
        (halfOpen 200 210).indicator (fun _ ↦ (1 : ℝ)) α +
        (4 / 5 : ℝ) * (halfOpen 210 220).indicator (fun _ ↦ (1 : ℝ)) α +
        (3 / 5 : ℝ) * (halfOpen 220 275).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hℰ : IsCollection (Finset.univ : Finset (Finset (Fin 4))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hx : ∀ i : Fin 4, 0 ≤ knapsackVec i := fun i ↦ by fin_cases i <;> norm_num [knapsackVec]
  let bpR : Fin 12 → ℝ := fun k ↦ (knapsackBreakpoints k : ℝ)
  let a : ℕ → WithTop ℝ := seqWithTop bpR
  have hbp_mono : Monotone bpR := fun p q hpq ↦
    Nat.cast_le.mpr (by revert p q hpq; decide)
  have ha_mono : Monotone a := monotone_seqWithTop hbp_mono
  have ha0 : a 0 ≤ (α : WithTop ℝ) := by
    have h0 : a 0 = 0 := by simpa [a, bpR, knapsackBreakpoints] using seqWithTop_fin bpR 0
    simpa [h0] using WithTop.coe_le_coe.mpr hα
  have ha12 : a 12 = ⊤ := seqWithTop_of_le bpR (le_refl 12)
  let c' : Fin 12 → ℝ := fun i ↦
    if h : i.1 < 11 then (knapsackStepMeas10 ⟨i.1, h⟩ : ℝ) / 10 else 0
  have hsum : gsf Finset.univ condSum knapsackMeas knapsackVec α =
      ∑ i : Fin 12, c' i * (halfOpen (a i.1) (a (i.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α := by
    refine eq_sum_indicator_of_existsUnique
      (existsUnique_mem_halfOpen_of_monotone ha_mono ha0 ha12) fun i hi ↦ ?_
    by_cases hin : i.1 < 11
    · let k : Fin 11 := ⟨i.1, hin⟩
      simp only [c', hin, ↓reduceDIte]
      have hlo : (knapsackBreakpoints k.castSucc : ℝ) ≤ α := by
        have hak : a i.1 = ((knapsackBreakpoints k.castSucc : ℝ) : WithTop ℝ) :=
          seqWithTop_fin bpR k.castSucc
        exact WithTop.coe_le_coe.mp (hak ▸ hi.1)
      have hhi : α < (knapsackBreakpoints k.succ : ℝ) := by
        have hak1 : a (i.1 + 1) = ((knapsackBreakpoints k.succ : ℝ) : WithTop ℝ) :=
          seqWithTop_fin bpR k.succ
        exact WithTop.coe_lt_coe.mp (hak1 ▸ hi.2)
      obtain ⟨hup_sum, hup_mu⟩ := knapsack_step_upper k
      refine gsf_eq_of_bounds hℰ (isFCA_condSum _) knapsackMeas hx hα
        (E₀ := knapsackWitnessSet k) (Finset.mem_univ _)
        (by
          rw [condSum_knapsackVec_eq_nat]
          exact (Nat.cast_le.mpr hup_sum).trans hlo)
        (by rw [knapsackMeas_eq_nat10, hup_mu]) fun E _ ↦ ?_
      rcases knapsack_step_lower k E with hc | hgt
      · left
        rw [knapsackMeas_eq_nat10]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
      · right
        rw [condSum_knapsackVec_eq_nat]
        exact hhi.trans_le (Nat.cast_le.mpr hgt)
    · have hi11 : i.1 = 11 := by omega
      simp only [c', hin, ↓reduceDIte]
      have ha11 : a 11 = ((275 : ℝ) : WithTop ℝ) := by
        have hfin := seqWithTop_fin bpR (11 : Fin 12)
        have hbp11 : bpR 11 = 275 := by simp [bpR, knapsackBreakpoints]
        simpa [a, hbp11] using hfin
      have h275 : (275 : ℝ) ≤ α := by
        have h1 := hi.1
        rw [hi11, ha11] at h1
        exact WithTop.coe_le_coe.mp h1
      have huniv_sum : condSum (Finset.univ : Finset (Fin 4)) knapsackVec = 275 := by
        have hs : knapsackSumNat Finset.univ = 275 := by decide
        rw [condSum_knapsackVec_eq_nat, hs]; norm_num
      have hμ_compl : IsMonotoneMeasure (complCollection Finset.univ) knapsackMeas :=
        ⟨fun F _ ↦ isMonotoneMeasure_knapsackMeas.nonneg (Finset.mem_univ F),
          isMonotoneMeasure_knapsackMeas.map_empty,
          fun E _ F _ hEF ↦ isMonotoneMeasure_knapsackMeas.mono (Finset.mem_univ E)
            (Finset.mem_univ F) hEF,
          fun _ ↦ isMonotoneMeasure_knapsackMeas.univ_pos (Finset.mem_univ _)⟩
      exact gsf_eq_zero_of_le hℰ (isFCA_condSum _) hμ_compl hx (huniv_sum ▸ h275)
  rw [hsum, Fin.sum_univ_castSucc]
  have hlast : c' (Fin.last 11) = 0 := by simp [c']
  rw [hlast, zero_mul, add_zero]
  have hterm : ∀ k : Fin 11,
      c' k.castSucc *
          (halfOpen (a k.castSucc.1) (a (k.castSucc.1 + 1))).indicator (fun _ ↦ (1 : ℝ)) α =
        ((knapsackStepMeas10 k : ℝ) / 10) *
          (halfOpen ((knapsackBreakpoints k.castSucc : ℝ) : WithTop ℝ)
            ((knapsackBreakpoints k.succ : ℝ) : WithTop ℝ)).indicator (fun _ ↦ (1 : ℝ)) α := by
    intro k
    have hc : c' k.castSucc = (knapsackStepMeas10 k : ℝ) / 10 := by simp [c', k.2]
    have haL : a k.castSucc.1 = ((knapsackBreakpoints k.castSucc : ℝ) : WithTop ℝ) :=
      seqWithTop_fin bpR k.castSucc
    have haR : a (k.castSucc.1 + 1) = ((knapsackBreakpoints k.succ : ℝ) : WithTop ℝ) :=
      seqWithTop_fin bpR k.succ
    rw [hc, haL, haR]
  simp_rw [hterm]
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  dsimp only [knapsackStepMeas10, knapsackBreakpoints]
  norm_num

/-- At the `200`-milliliter volume cap, the minimum destination purchase cost
`gsf Finset.univ condSum knapsackMeas knapsackVec 200` equals `1`. -/
theorem gsf_knapsack_two_hundred :
    gsf Finset.univ condSum knapsackMeas knapsackVec 200 = 1 := by
  have hℰ : IsCollection (Finset.univ : Finset (Finset (Fin 4))) :=
    ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hx : ∀ i : Fin 4, 0 ≤ knapsackVec i := fun i ↦ by fin_cases i <;> norm_num [knapsackVec]
  have hE0_sum : knapsackSumNat {0, 2, 3} = 200 := by decide
  have hE0_mu : knapsackMeasNat10 ({0, 2, 3} : Finset (Fin 4))ᶜ = 10 := by decide
  have hlow_nat : ∀ E : Finset (Fin 4),
      10 ≤ knapsackMeasNat10 Eᶜ ∨ 200 < knapsackSumNat E := by decide
  refine gsf_eq_of_bounds hℰ (isFCA_condSum _) knapsackMeas hx (by norm_num)
    (E₀ := {0, 2, 3}) (Finset.mem_univ _)
    (by rw [condSum_knapsackVec_eq_nat, hE0_sum]; norm_num)
    (by rw [knapsackMeas_eq_nat10, hE0_mu]; norm_num) fun E _ ↦ ?_
  rcases hlow_nat E with hc | hgt
  · left
    rw [knapsackMeas_eq_nat10]
    have h10 : (10 : ℝ) ≤ (knapsackMeasNat10 Eᶜ : ℝ) := by exact_mod_cast hc
    linarith
  · right
    rw [condSum_knapsackVec_eq_nat]
    exact_mod_cast hgt

/-- Packing subset `{0, 2, 3}` (`{a, c, d}`) is feasible for the `200`-milliliter limit and
achieves the optimal destination cost `1 = gsf Finset.univ condSum knapsackMeas knapsackVec 200`
(leaving only item `1` (`b`) to purchase at the destination). -/
theorem knapsack_optimal_subset :
    condSum ({0, 2, 3} : Finset (Fin 4)) knapsackVec ≤ 200 ∧
      knapsackMeas ({0, 2, 3} : Finset (Fin 4))ᶜ = 1 ∧
      knapsackMeas ({0, 2, 3} : Finset (Fin 4))ᶜ =
        gsf Finset.univ condSum knapsackMeas knapsackVec 200 := by
  have hsum : knapsackSumNat {0, 2, 3} = 200 := by decide
  have hmu : knapsackMeasNat10 ({0, 2, 3} : Finset (Fin 4))ᶜ = 10 := by decide
  refine ⟨by rw [condSum_knapsackVec_eq_nat, hsum]; norm_num, ?_, ?_⟩
  · rw [knapsackMeas_eq_nat10, hmu]; norm_num
  · rw [knapsackMeas_eq_nat10, hmu, gsf_knapsack_two_hundred]; norm_num

end KnapsackProblem

/-! ### Integral Equivalence Examples -/

section IntegralEquivalenceExamples

/-- Three-set collection `{∅, {0}, {0, 1, 2}}` on `Fin 3` comparing `condMax` with `condSum`. -/
def intEquivEx1Collection : Finset (Finset (Fin 3)) :=
  {∅, {0}, {0, 1, 2}}

/-- First score vector `![2, 5, 9]` on `Fin 3` paired with `condMax`. -/
def intEquivEx1Vec1 : Fin 3 → ℝ :=
  ![2, 5, 9]

/-- Second score vector `![2, 3, 4]` on `Fin 3` paired with `condSum`. -/
def intEquivEx1Vec2 : Fin 3 → ℝ :=
  ![2, 3, 4]

/-- Monotone measure on `Finset (Fin 3)` taking `0` at `∅`, `1` at `{0, 1, 2}`, and `1 / 2` on all
proper nonempty subsets (including `{1, 2}`). -/
noncomputable def intEquivEx1Meas (F : Finset (Fin 3)) : ℝ :=
  if F = ∅ then 0 else if F = {0, 1, 2} then 1 else 1 / 2

private lemma intEquivEx1Meas_vals :
    intEquivEx1Meas ∅ = 0 ∧
    intEquivEx1Meas {1, 2} = 1 / 2 ∧
    intEquivEx1Meas {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold intEquivEx1Meas; split_ifs with h1 h2 <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide))

/-- `intEquivEx1Collection` is a valid collection on `Fin 3`. -/
theorem isCollection_intEquivEx1Collection : IsCollection intEquivEx1Collection := by
  rw [isCollection_iff]
  decide

private lemma isMonotoneMeasure_univ_halfCap :
    IsMonotoneMeasure (Finset.univ : Finset (Finset (Fin 3))) intEquivEx1Meas := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨fun F _ ↦ ?_, intEquivEx1Meas_vals.1, fun E _ F _ hEF ↦ ?_,
    fun _ ↦ by rw [huniv, intEquivEx1Meas_vals.2.2]; exact zero_lt_one⟩
  · dsimp only [intEquivEx1Meas]; split_ifs <;> norm_num
  · dsimp only [intEquivEx1Meas]
    by_cases hE0 : E = ∅
    · subst hE0; simp only [↓reduceIte]; split_ifs <;> norm_num
    · have hF0 : F ≠ ∅ := fun hF ↦ hE0 (Finset.subset_empty.mp (hF ▸ hEF))
      simp only [hE0, hF0, ↓reduceIte]
      by_cases hEu : E = {0, 1, 2}
      · have hFu : F = {0, 1, 2} := le_antisymm (huniv ▸ Finset.subset_univ F) (hEu ▸ hEF)
        simp [hEu, hFu]
      · simp only [hEu, ↓reduceIte]; split_ifs <;> norm_num

/-- `intEquivEx1Meas` is a monotone measure on `complCollection intEquivEx1Collection`. -/
theorem isMonotoneMeasure_intEquivEx1Meas :
    IsMonotoneMeasure (complCollection intEquivEx1Collection) intEquivEx1Meas := by
  have hm := isMonotoneMeasure_univ_halfCap
  exact ⟨fun F _ ↦ hm.nonneg (Finset.mem_univ F), hm.map_empty,
    fun E _ F _ hEF ↦ hm.mono (Finset.mem_univ E) (Finset.mem_univ F) hEF,
    fun _ ↦ hm.univ_pos (Finset.mem_univ _)⟩

/-- Under `condMax` and `intEquivEx1Vec1 = ![2, 5, 9]`, the generalized survival function equals
`1_[0, 2) + (1/2) * 1_[2, 9)` on `[0, +∞)`. -/
theorem gsf_intEquivEx1_condMax {α : ℝ} (hα : 0 ≤ α) :
    gsf intEquivEx1Collection condMax intEquivEx1Meas intEquivEx1Vec1 α =
      (halfOpen 0 2).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 2 9).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hx : ∀ i : Fin 3, 0 ≤ intEquivEx1Vec1 i := fun i ↦ by
    fin_cases i <;> norm_num [intEquivEx1Vec1]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE_mem : ∀ E ∈ intEquivEx1Collection, E = ∅ ∨ E = {0} ∨ E = {0, 1, 2} := by decide
  have hmax_univ : condMax ({0, 1, 2} : Finset (Fin 3)) intEquivEx1Vec1 = 9 := by
    rw [condMax_of_nonempty (by decide)]
    simp [Finset.sup'_insert, Finset.sup'_singleton, intEquivEx1Vec1]; norm_num
  have hmax_0 : condMax ({0} : Finset (Fin 3)) intEquivEx1Vec1 = 2 := by
    rw [condMax_of_nonempty (by decide), Finset.sup'_singleton]; rfl
  have hc1 : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  refine gsf_eq_two_steps isCollection_intEquivEx1Collection (isFCA_condMax _)
    isMonotoneMeasure_intEquivEx1Meas hx (ar := 2) (br := 9)
    (by norm_cast) (by norm_cast) (huniv ▸ hmax_univ)
    (huniv ▸ intEquivEx1Meas_vals.2.2) (fun E hE hne ↦ ?_) (E₁ := {0}) (by decide)
    hmax_0.le (by rw [hc1, intEquivEx1Meas_vals.2.1]) (fun E _ hEu ↦ ?_) hα
  · rcases hE_mem E hE with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hmax_0.ge
    · linarith [hmax_univ]
  · have hEc_ne : Eᶜ ≠ ∅ := compl_ne_empty_of_ne_univ hEu
    dsimp only [intEquivEx1Meas]
    simp only [hEc_ne, ↓reduceIte]; split_ifs <;> norm_num

/-- Under `condSum` and `intEquivEx1Vec2 = ![2, 3, 4]`, the generalized survival function also
equals `1_[0, 2) + (1/2) * 1_[2, 9)` on `[0, +∞)`. -/
theorem gsf_intEquivEx1_condSum {α : ℝ} (hα : 0 ≤ α) :
    gsf intEquivEx1Collection condSum intEquivEx1Meas intEquivEx1Vec2 α =
      (halfOpen 0 2).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 2 9).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hx : ∀ i : Fin 3, 0 ≤ intEquivEx1Vec2 i := fun i ↦ by
    fin_cases i <;> norm_num [intEquivEx1Vec2]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE_mem : ∀ E ∈ intEquivEx1Collection, E = ∅ ∨ E = {0} ∨ E = {0, 1, 2} := by decide
  have hc1 : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  refine gsf_eq_two_steps isCollection_intEquivEx1Collection (isFCA_condSum _)
    isMonotoneMeasure_intEquivEx1Meas hx (ar := 2) (br := 9)
    (by norm_cast) (by norm_cast)
    (by simp [condSum_def, Fin.sum_univ_three, intEquivEx1Vec2]; norm_num)
    (huniv ▸ intEquivEx1Meas_vals.2.2) (fun E hE hne ↦ ?_) (E₁ := {0}) (by decide)
    (by simp [condSum_def, intEquivEx1Vec2])
    (by rw [hc1, intEquivEx1Meas_vals.2.1]) (fun E _ hEu ↦ ?_) hα
  · rcases hE_mem E hE with rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [condSum_def, intEquivEx1Vec2]
    · simp [condSum_def, intEquivEx1Vec2]; norm_num
  · have hEc_ne : Eᶜ ≠ ∅ := compl_ne_empty_of_ne_univ hEu
    dsimp only [intEquivEx1Meas]
    simp only [hEc_ne, ↓reduceIte]; split_ifs <;> norm_num

/-- Integral equivalence between `(intEquivEx1Collection, condMax, intEquivEx1Meas, ![2, 5, 9])`
and `(intEquivEx1Collection, condSum, intEquivEx1Meas, ![2, 3, 4])`. -/
theorem isIntegralEquiv_intEquivEx1 :
    IsIntegralEquiv intEquivEx1Collection condMax intEquivEx1Meas intEquivEx1Vec1
      intEquivEx1Collection condSum intEquivEx1Meas intEquivEx1Vec2 :=
  fun _ hα ↦ (gsf_intEquivEx1_condMax hα).trans (gsf_intEquivEx1_condSum hα).symm

/-- Six-set collection `{∅, {1}, {2}, {0, 1}, {0, 2}, {0, 1, 2}}` on `Fin 3`. -/
def intEquivEx2Collection : Finset (Finset (Fin 3)) :=
  {∅, {1}, {2}, {0, 1}, {0, 2}, {0, 1, 2}}

/-- First alternative score vector `![1, 3, 5]` on `Fin 3` under `condSum`. -/
def intEquivEx2Vec1 : Fin 3 → ℝ :=
  ![1, 3, 5]

/-- Second alternative score vector `![2, 4, 3]` on `Fin 3` under `condSum`. -/
def intEquivEx2Vec2 : Fin 3 → ℝ :=
  ![2, 4, 3]

/-- Monotone measure on `Finset (Fin 3)` taking `0` at `∅`, `1 / 2` on `{0, 2}`, `{0, 1}`, `{2}`,
and `{1}`, and `1` at `{0, 1, 2}`. -/
noncomputable def intEquivEx2Meas (F : Finset (Fin 3)) : ℝ :=
  if F = ∅ then 0 else if F = {0, 1, 2} then 1 else 1 / 2

private lemma intEquivEx2Meas_vals :
    intEquivEx2Meas {0, 1} = 1 / 2 ∧
    intEquivEx2Meas {0, 2} = 1 / 2 ∧
    intEquivEx2Meas {0, 1, 2} = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (unfold intEquivEx2Meas; split_ifs with h1 h2 <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide))

/-- `intEquivEx2Collection` is a valid collection on `Fin 3`. -/
theorem isCollection_intEquivEx2Collection : IsCollection intEquivEx2Collection := by
  rw [isCollection_iff]
  decide

/-- `intEquivEx2Meas` is a monotone measure on `complCollection intEquivEx2Collection`. -/
theorem isMonotoneMeasure_intEquivEx2Meas :
    IsMonotoneMeasure (complCollection intEquivEx2Collection) intEquivEx2Meas := by
  have hm : IsMonotoneMeasure (Finset.univ : Finset (Finset (Fin 3))) intEquivEx2Meas :=
    isMonotoneMeasure_univ_halfCap
  exact ⟨fun F _ ↦ hm.nonneg (Finset.mem_univ F), hm.map_empty,
    fun E _ F _ hEF ↦ hm.mono (Finset.mem_univ E) (Finset.mem_univ F) hEF,
    fun _ ↦ hm.univ_pos (Finset.mem_univ _)⟩

/-- Under `condSum` and `intEquivEx2Vec1 = ![1, 3, 5]`, the generalized survival function equals
`1_[0, 3) + (1/2) * 1_[3, 9)` on `[0, +∞)`. -/
theorem gsf_intEquivEx2_first {α : ℝ} (hα : 0 ≤ α) :
    gsf intEquivEx2Collection condSum intEquivEx2Meas intEquivEx2Vec1 α =
      (halfOpen 0 3).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 3 9).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hx : ∀ i : Fin 3, 0 ≤ intEquivEx2Vec1 i := fun i ↦ by
    fin_cases i <;> norm_num [intEquivEx2Vec1]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE_mem : ∀ E ∈ intEquivEx2Collection,
      E = ∅ ∨ E = {1} ∨ E = {2} ∨ E = {0, 1} ∨ E = {0, 2} ∨ E = {0, 1, 2} := by decide
  have hc1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  refine gsf_eq_two_steps isCollection_intEquivEx2Collection (isFCA_condSum _)
    isMonotoneMeasure_intEquivEx2Meas hx (ar := 3) (br := 9)
    (by norm_cast) (by norm_cast)
    (by simp [condSum_def, Fin.sum_univ_three, intEquivEx2Vec1]; norm_num)
    (huniv ▸ intEquivEx2Meas_vals.2.2) (fun E hE hne ↦ ?_) (E₁ := {1}) (by decide)
    (by simp [condSum_def, intEquivEx2Vec1])
    (by rw [hc1, intEquivEx2Meas_vals.2.1]) (fun E _ hEu ↦ ?_) hα
  · rcases hE_mem E hE with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [condSum_def, intEquivEx2Vec1]
    · simp [condSum_def, intEquivEx2Vec1]; norm_num
    · simp [condSum_def, intEquivEx2Vec1]
    · simp [condSum_def, intEquivEx2Vec1]; norm_num
    · simp [condSum_def, intEquivEx2Vec1]; norm_num
  · have hEc_ne : Eᶜ ≠ ∅ := compl_ne_empty_of_ne_univ hEu
    dsimp only [intEquivEx2Meas]
    simp only [hEc_ne, ↓reduceIte]; split_ifs <;> norm_num

/-- Under `condSum` and `intEquivEx2Vec2 = ![2, 4, 3]`, the generalized survival function also
equals `1_[0, 3) + (1/2) * 1_[3, 9)` on `[0, +∞)`. -/
theorem gsf_intEquivEx2_second {α : ℝ} (hα : 0 ≤ α) :
    gsf intEquivEx2Collection condSum intEquivEx2Meas intEquivEx2Vec2 α =
      (halfOpen 0 3).indicator (fun _ ↦ (1 : ℝ)) α +
        (1 / 2 : ℝ) * (halfOpen 3 9).indicator (fun _ ↦ (1 : ℝ)) α := by
  have hx : ∀ i : Fin 3, 0 ≤ intEquivEx2Vec2 i := fun i ↦ by
    fin_cases i <;> norm_num [intEquivEx2Vec2]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have hE_mem : ∀ E ∈ intEquivEx2Collection,
      E = ∅ ∨ E = {1} ∨ E = {2} ∨ E = {0, 1} ∨ E = {0, 2} ∨ E = {0, 1, 2} := by decide
  have hc2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  refine gsf_eq_two_steps isCollection_intEquivEx2Collection (isFCA_condSum _)
    isMonotoneMeasure_intEquivEx2Meas hx (ar := 3) (br := 9)
    (by norm_cast) (by norm_cast)
    (by simp [condSum_def, Fin.sum_univ_three, intEquivEx2Vec2]; norm_num)
    (huniv ▸ intEquivEx2Meas_vals.2.2) (fun E hE hne ↦ ?_) (E₁ := {2}) (by decide)
    (by simp [condSum_def, intEquivEx2Vec2])
    (by rw [hc2, intEquivEx2Meas_vals.1]) (fun E _ hEu ↦ ?_) hα
  · rcases hE_mem E hE with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp [condSum_def, intEquivEx2Vec2]; norm_num
    · simp [condSum_def, intEquivEx2Vec2]
    · simp [condSum_def, intEquivEx2Vec2]; norm_num
    · simp [condSum_def, intEquivEx2Vec2]
    · simp [condSum_def, intEquivEx2Vec2]; norm_num
  · have hEc_ne : Eᶜ ≠ ∅ := compl_ne_empty_of_ne_univ hEu
    dsimp only [intEquivEx2Meas]
    simp only [hEc_ne, ↓reduceIte]; split_ifs <;> norm_num

/-- Integral equivalence between `![1, 3, 5]` and `![2, 4, 3]` on `intEquivEx2Collection` under
`condSum` and `intEquivEx2Meas`. -/
theorem isIntegralEquiv_intEquivEx2 :
    IsIntegralEquiv intEquivEx2Collection condSum intEquivEx2Meas intEquivEx2Vec1
      intEquivEx2Collection condSum intEquivEx2Meas intEquivEx2Vec2 :=
  fun _ hα ↦ (gsf_intEquivEx2_first hα).trans (gsf_intEquivEx2_second hα).symm

end IntegralEquivalenceExamples

end Papers.arxiv_2306_12889
